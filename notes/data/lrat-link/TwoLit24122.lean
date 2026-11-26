import PEqualNP.Library.LRAT.PromiseN

namespace TwoLit24122
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT

/-- The five singleton and ten unordered distinct-pair rows, in `(i,j)` order. -/
def rows : List Nat := [1,3,5,9,17,2,6,10,18,4,12,20,8,24,16]

def input (i j : Fin 5) := List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)
def label (m : Nat) (i j : Fin 5) := m.testBit (5 * min i.val j.val + max i.val j.val)
def value (m r : Nat) : Bool := (List.finRange 5).any fun i => (List.finRange 5).any fun j =>
  r == (2 ^ i.val ||| 2 ^ j.val) && label m i j

def formula (s m : Nat) := LinkN.enc2 5 s (value m) rows

theorem lower_of_unsat {s : Nat} (hu : ¬ FormulaSat (formula s 266833))
    (C : Circuit) (hc : FanInTwo C) (h : ∀ i j, C.eval (input i j) = label 266833 i j) :
    s + 1 ≤ C.size := by
  apply PromiseN.promiseN_lower 5 s (value 266833) rows (by decide) hu C hc
  have covers : ∀ r ∈ rows, ∃ i j, (List.ofFn fun k : Fin 5 => r.testBit k) = input i j ∧
      value 266833 r = label 266833 i j := by decide +kernel
  intro r hr
  obtain ⟨i,j,hi,hv⟩ := covers r hr
  rw [hi, hv]; exact h i j

/-- The desk's upper bound, checked on all 25 ordered pairs, including the diagonal. -/
theorem upper : ∃ C : Circuit, FanInTwo C ∧ C.size = 11 ∧
    ∀ i j, C.eval (input i j) = label 266833 i j := by
  refine ⟨⟨[⟨.or, [0,1]⟩, ⟨.not, [5]⟩, ⟨.and, [4,6]⟩, ⟨.or, [5,3]⟩, ⟨.and, [2,8]⟩,
    ⟨.and, [3,5]⟩, ⟨.and, [0,1]⟩, ⟨.or, [7,9]⟩, ⟨.or, [12,10]⟩, ⟨.or, [13,11]⟩,
    ⟨.not, [14]⟩], 15⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]

end TwoLit24122

/-- `lean --run TwoLit24122.lean gates mask file.cnf`: export the Lean formula, in order. -/
def main (args : List String) : IO Unit := do
  let [ss, ms, path] := args | throw (IO.userError "expected: gates mask file.cnf")
  let some s := ss.toNat? | throw (IO.userError "bad gate bound")
  let some m := ms.toNat? | throw (IO.userError "bad mask")
  let f := TwoLit24122.formula s m
  let maxVar := f.foldl (fun v c => c.foldl (fun w l => max w (l / 2)) v) 0
  IO.FS.withFile path .write fun out => do
    out.putStrLn s!"p cnf {maxVar} {f.length}"
    for c in f do
      let lits := c.map fun l => (if l % 2 == 0 then "" else "-") ++ toString (l / 2)
      out.putStrLn (String.intercalate " " (lits ++ ["0"]))
