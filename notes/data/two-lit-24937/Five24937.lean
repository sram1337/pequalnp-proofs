import PEqualNP.Library.LRAT.LinkN2

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace Five24937

def rows : List Nat := [1,2,3,4,5,6,8,9,10,12,16,17,18,20,24]
-- True rows in binary-input (DIMACS row) order, not triangular mask order.
def target (r : Nat) : Bool := [2,5,6,9,10,12,17].contains r

-- Conversely, every promised singleton/pair occurs, including the diagonal.
example : ∀ i j : Fin 5, (2^i.val ||| 2^j.val) ∈ rows := by decide

def formula := enc2 5 8 target rows

theorem of_unsat (hu : ¬ FormulaSat formula) (C : Circuit) (hc : FanInTwo C)
    (h : ∀ i j : Fin 5, C.eval (List.ofFn fun k => decide (k = i ∨ k = j)) =
      (8668 : Nat).testBit (5 * min i.val j.val + max i.val j.val)) : 9 ≤ C.size := by
  by_contra! hs
  have hr : ∀ r ∈ rows, ∃ i j : Fin 5, xr 5 r = List.ofFn (fun k => decide (k = i ∨ k = j)) ∧
      target r = (8668 : Nat).testBit (5 * min i.val j.val + max i.val j.val) := by decide
  have hv := valid_ofCirc 5 8 target (· ∈ rows) C hc (show C.size ≤ 8 by omega) (by
    intro r hr'
    obtain ⟨i,j,hx,ht⟩ := hr r hr'
    exact (congrArg C.eval hx).trans ((h i j).trans ht.symm))
  obtain ⟨M,hv,nf,lex⟩ := exists_nf2 ⟨_,hv⟩
  exact hu ⟨_, enc2_sat (by decide : ∀ r ∈ rows, r < 2^5) hv nf lex⟩

end Five24937

def main : IO Unit := do
  let f := Five24937.formula
  let maxVar := f.foldl (fun n c => c.foldl (fun v l => max v (l / 2)) n) 0
  IO.println s!"p cnf {maxVar} {f.length}"
  for c in f do
    IO.println <| String.intercalate " " (c.map (fun l =>
      (if l % 2 = 0 then "" else "-") ++ toString (l / 2))) ++ " 0"
