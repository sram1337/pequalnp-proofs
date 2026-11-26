// Enumerate minimum tree costs for grid truth tables modulo row/column permutations.
// With a fixed gate prefix, minimize tree cost treating its wires as additional leaves.
// Input lines: ID rows columns mask budget. Arguments: rows columns depth shared.
use std::{
    collections::HashMap,
    env,
    io::{self, Read},
};
type M = u32;
#[derive(Clone)]
struct Perm {
    row: Vec<usize>,
    col: Vec<usize>,
    tab: Vec<M>,
}
fn perms(n: usize) -> Vec<Vec<usize>> {
    fn rec(a: &mut [usize], i: usize, o: &mut Vec<Vec<usize>>) {
        if i == a.len() {
            o.push(a.to_vec())
        } else {
            for j in i..a.len() {
                a.swap(i, j);
                rec(a, i + 1, o);
                a.swap(i, j)
            }
        }
    }
    let mut o = vec![];
    rec(&mut (0..n).collect::<Vec<_>>(), 0, &mut o);
    o
}
fn apply(p: &Perm, x: M, c: usize) -> M {
    let mut t = 0;
    for (i, &j) in p.row.iter().enumerate() {
        t |= p.tab[((x >> (i * c)) & ((1 << c) - 1)) as usize] << (j * c)
    }
    t
}
struct DP {
    cost: Vec<u8>,
    a: Vec<M>,
    b: Vec<M>,
    levels: Vec<Vec<M>>,
    reps: Vec<Vec<M>>,
    group: Vec<Perm>,
    c: usize,
}
impl DP {
    fn add(&mut self, x: M, a: M, b: M, k: usize) {
        if self.cost[x as usize] != 255 {
            return;
        }
        self.reps[k].push(x);
        for p in &self.group {
            let i = apply(p, x, self.c) as usize;
            if self.cost[i] == 255 {
                self.cost[i] = k as u8;
                self.levels[k].push(i as M);
                if k > 0 {
                    self.a[i] = apply(p, a, self.c);
                    self.b[i] = apply(p, b, self.c)
                }
            }
        }
    }
    fn trace(
        &self,
        x: M,
        w: &mut HashMap<M, usize>,
        g: &mut Vec<(char, usize, usize)>,
        n: usize,
    ) -> usize {
        if let Some(&i) = w.get(&x) {
            return i;
        }
        let a = self.a[x as usize];
        let b = self.b[x as usize];
        assert!(self.cost[a as usize] < self.cost[x as usize]);
        let l = self.trace(a, w, g, n);
        let r = self.trace(b, w, g, n);
        let i = n + g.len();
        let op = if a | b == x {
            '|'
        } else {
            assert_eq!(a & b, x);
            '&'
        };
        g.push((op, l, r));
        w.insert(x, i);
        i
    }
}
fn main() {
    let args: Vec<_> = env::args().collect();
    let r = args[1].parse::<usize>().unwrap();
    let c = args[2].parse::<usize>().unwrap();
    let depth = args[3].parse::<usize>().unwrap();
    assert!(
        r > 0 && c > 0 && r * c <= 24,
        "expected 1..24 promise cells"
    );
    let kind = &args[4];
    let mut inp = String::new();
    io::stdin().read_to_string(&mut inp).unwrap();
    let goals: Vec<_> = inp
        .lines()
        .filter_map(|ln| {
            let v: Vec<_> = ln.split_whitespace().collect();
            if v[1].parse::<usize>().unwrap() != r || v[2].parse::<usize>().unwrap() != c {
                return None;
            }
            Some((
                v[0],
                v[3].parse::<M>().unwrap(),
                v[4].parse::<usize>().unwrap(),
            ))
        })
        .collect();
    let lines: Vec<M> = (0..r)
        .map(|i| ((1 << c) - 1) << (c * i))
        .chain((0..c).map(|j| (0..r).map(|i| 1 << (c * i + j)).sum()))
        .collect();
    let mut seeds: Vec<(char, usize, usize)> = vec![];
    match kind.as_str() {
        "none" => (),
        "rr" => seeds.push(('|', 0, 1)),
        "cc" => seeds.push(('|', r, r + 1)),
        "rc" => seeds.push(('|', 0, r)),
        "cell" => seeds.push(('&', 0, r)),
        _ => {
            for e in kind.split(';') {
                let v = e.split(',').collect::<Vec<_>>();
                seeds.push((
                    v[0].chars().next().unwrap(),
                    v[1].parse().unwrap(),
                    v[2].parse().unwrap(),
                ));
            }
        }
    };
    let mut leaves = lines.clone();
    for &(op, l, h) in &seeds {
        assert!(matches!(op, '|' | '&') && l < leaves.len() && h < leaves.len());
        leaves.push(if op == '|' {
            leaves[l] | leaves[h]
        } else {
            leaves[l] & leaves[h]
        })
    }
    let mut full = vec![];
    for col in perms(c) {
        let tab = (0..1 << c)
            .map(|x: u32| (0..c).map(|j| ((x >> j) & 1) << col[j]).sum())
            .collect::<Vec<_>>();
        for row in perms(r) {
            full.push(Perm {
                row,
                col: col.clone(),
                tab: tab.clone(),
            })
        }
    }
    let size = 1usize << (r * c);
    let group = full
        .iter()
        .filter(|p| leaves[r + c..].iter().all(|&m| apply(p, m, c) == m))
        .cloned()
        .collect();
    let mut d = DP {
        a: vec![0; size],
        b: vec![0; size],
        cost: vec![255; size],
        levels: vec![vec![]; depth + 1],
        reps: vec![vec![]; depth + 1],
        group,
        c,
    };
    for &x in &leaves {
        d.add(x, 0, 0, 0)
    }
    let mut solved = vec![false; goals.len()];
    // One check per distinct seed placement: every other permutation differs by a stabilizer.
    let mut distinct = HashMap::new();
    for (pidx, p) in full.iter().enumerate() {
        let mut inv = vec![0; r + c];
        for (i, &j) in p.row.iter().enumerate() {
            inv[j] = i
        }
        for (i, &j) in p.col.iter().enumerate() {
            inv[r + j] = r + i
        }
        let v: Vec<M> = leaves[r + c..]
            .iter()
            .map(|&mask| {
                let mut z = 0;
                for i in 0..r {
                    for j in 0..c {
                        if mask & (1 << (i * c + j)) != 0 {
                            z |= 1 << (inv[i] * c + inv[r + j] - r)
                        }
                    }
                }
                z
            })
            .collect();
        distinct.entry(v).or_insert((pidx, inv));
    }
    for k in 0..=depth {
        for i in 0..(k + 1) / 2 {
            let j = k - 1 - i;
            let (s, t) =
                if d.reps[i].len() * d.levels[j].len() < d.reps[j].len() * d.levels[i].len() {
                    (i, j)
                } else {
                    (j, i)
                };
            let reps = d.reps[s].clone();
            let other = d.levels[t].clone();
            for x in reps {
                for &y in &other {
                    d.add(x | y, x, y, k);
                    d.add(x & y, x, y, k)
                }
            }
        }
        eprintln!(
            "{r}x{c} {kind} depth {k} new {} orbits {}",
            d.levels[k].len(),
            d.reps[k].len()
        );
        if k > 0 && env::var_os("SEEDGEN").is_some() {
            for &x in &d.reps[k] {
                let mut w = leaves.iter().enumerate().map(|(i, &v)| (v, i)).collect();
                let mut g = vec![];
                d.trace(x, &mut w, &mut g, r + c);
                println!(
                    "{}",
                    g.iter()
                        .map(|(o, l, h)| format!("{o},{l},{h}"))
                        .collect::<Vec<_>>()
                        .join(";")
                )
            }
        }
        for (i, &(id, m, budget)) in goals.iter().enumerate() {
            if solved[i] {
                continue;
            }
            for (pidx, inv) in distinct.values() {
                let t = apply(&full[*pidx], m, c);
                if d.cost[t as usize] as usize != k {
                    continue;
                }
                let mut w = leaves.iter().enumerate().map(|(i, &v)| (v, i)).collect();
                let mut g = seeds.clone();
                let out = d.trace(t, &mut w, &mut g, r + c);
                let map = |i: usize| if i < r + c { inv[i] } else { i };
                for e in &mut g {
                    e.1 = map(e.1);
                    e.2 = map(e.2)
                }
                let mut wires = lines.clone();
                for &(op, l, h) in &g {
                    wires.push(if op == '|' {
                        wires[l] | wires[h]
                    } else {
                        wires[l] & wires[h]
                    })
                }
                assert_eq!(wires[map(out)], m);
                // Remove unused prefix gates; they may be useful leaves but not all need be read.
                let n = r + c;
                let mut use_wire = vec![false; n + g.len()];
                use_wire[map(out)] = true;
                for (j, &(_, a, b)) in g.iter().enumerate().rev() {
                    if use_wire[n + j] {
                        use_wire[a] = true;
                        use_wire[b] = true;
                    }
                }
                let mut reorder: Vec<_> = (0..n + g.len()).collect();
                let mut live = vec![];
                for (j, &(op, a, b)) in g.iter().enumerate() {
                    if use_wire[n + j] {
                        reorder[n + j] = n + live.len();
                        live.push((op, reorder[a], reorder[b]))
                    }
                }
                let out = reorder[map(out)];
                let g = live;
                let mut verify = lines.clone();
                for &(op, a, b) in &g {
                    verify.push(if op == '|' {
                        verify[a] | verify[b]
                    } else {
                        verify[a] & verify[b]
                    })
                }
                assert_eq!(verify[out], m);
                if g.len() <= budget {
                    println!("FOUND {id} {r} {c} {m} {budget} {out} {g:?}");
                    solved[i] = true;
                    break;
                }
            }
        }
    }
}
