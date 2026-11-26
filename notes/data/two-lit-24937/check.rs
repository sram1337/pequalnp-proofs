//! Exhaustive search on the 15 promised five-point rows. No SAT solver or dependencies.
//! Run with `rustc -O check.rs && ./check`. See the accompanying note for completeness.
const N: usize = 5;
const MASK: u16 = (1 << 15) - 1;

struct Search {
    wires: [u16; N + 9],
    target: u16,
    nodes: u64,
}

impl Search {
    // need: wires that must still be read by the output cone. lo: previous
    // fan-in pair (largest index first). left: gates still to append.
    fn visit(&mut self, len: usize, need: u32, lo: (usize, usize), left: usize) -> bool {
        self.nodes += 1;
        for b in lo.0..len {
            for a in (if b == lo.0 { lo.1 } else { 0 })..=b {
                let roots = need & !(1 << a | 1 << b);
                // After this gate, roots plus the new wire must be combined by
                // left-1 fan-in-two gates into a single output.
                if roots.count_ones() as usize + 1 > left {
                    continue;
                }
                let (x, y) = (self.wires[a], self.wires[b]);
                let values = [if a == b { MASK ^ x } else { x & y }, x | y];
                for &v in &values[..if a == b { 1 } else { 2 }] {
                    if left == 1 {
                        if v == self.target {
                            return true;
                        }
                        continue;
                    }
                    if v == 0 || v == MASK || self.wires[..len].contains(&v) {
                        continue;
                    }
                    self.wires[len] = v;
                    if self.visit(len + 1, roots | 1 << len, (b, a), left - 1) {
                        return true;
                    }
                }
            }
        }
        false
    }
}

fn main() {
    let mut s = Search {
        wires: [0; N + 9],
        target: 0,
        nodes: 0,
    };
    let mut row = 0;
    for i in 0..N {
        for j in i..N {
            s.wires[i] |= 1 << row;
            s.wires[j] |= 1 << row;
            s.target |= (((8668u32 >> (N * i + j)) & 1) as u16) << row;
            row += 1;
        }
    }
    // Every input is essential on the promise: certify this before treating
    // it as a required read. Also exclude constant and zero-gate outputs.
    assert!(s.target != 0 && s.target != MASK && !s.wires[..N].contains(&s.target));
    for i in 0..N {
        assert!((0..row).any(|a| (0..row).any(|b| {
            let differs = |t: u16| ((t >> a) ^ (t >> b)) & 1 != 0;
            differs(s.target) && (0..N).all(|j| differs(s.wires[j]) == (j == i))
        })));
    }
    for budget in 1..=8 {
        s.nodes = 0;
        let sat = s.visit(N, (1 << N) - 1, (0, 0), budget);
        println!(
            "{budget} gates: {} ({} visited prefixes)",
            if sat { "SAT" } else { "UNSAT" },
            s.nodes
        );
        assert!(!sat);
    }
    // Positive control with all three operations and all five input wires.
    let w = &s.wires;
    s.target = MASK ^ (w[0] | w[1] | w[2] | (w[3] & w[4]));
    assert!(s.visit(N, (1 << N) - 1, (0, 0), 5));
}
