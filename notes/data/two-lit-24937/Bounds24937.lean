import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.Bounds24937

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- Pin the first input of a signed circuit to `false`. One separating pair differing only
at that input and two different values on the pinned slice suffice, even for a promise. -/
theorem pinHead {n s : ℕ} (f : (Fin (n+1) → Bool) → Bool)
    (hc : HasCircuitSize (n+1) f (s+1))
    (hd : ∃ z, f (Fin.cons true z) ≠ f (Fin.cons false z))
    (hn : ∃ x y, f (Fin.cons false x) ≠ f (Fin.cons false y)) :
    HasCircuitSize n (fun x => f (Fin.cons false x)) s := by
  let π : Fin (n+1) → Fin (n+1) := Fin.cases (Fin.last n) Fin.castSucc
  let g := fun x => f (x ∘ π)
  have hg : HasCircuitSize (n+1) g (s+1) := Helpers.PermInputs.relabel_size π f _ hc
  have hrot (x : Fin n → Bool) (b : Bool) : g (Fin.snoc x b) = f (Fin.cons b x) := by
    apply congrArg f
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [π]
  have hd' : ∃ z, g (Function.update z (Fin.last n) (!z (Fin.last n))) ≠ g z := by
    obtain ⟨z, hz⟩ := hd
    refine ⟨Fin.snoc z false, ?_⟩
    have hu : Function.update (Fin.snoc z false : Fin (n+1) → Bool) (Fin.last n) true = Fin.snoc z true := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    simpa only [Fin.snoc_last, Bool.not_false, hu, hrot] using hz
  have hn' : ∃ x y, g (Fin.snoc x false) ≠ g (Fin.snoc y false) := by simpa only [hrot] using hn
  simpa only [hrot] using Helpers.gate_elim n g false s hd' hn' hg

def pair {n : ℕ} (i j k : Fin n) : Bool := decide (k = i ∨ k = j)
def label {n : ℕ} (mask : ℕ) (i j : Fin n) : Bool :=
  mask.testBit (n * min i.val j.val + max i.val j.val)
def Fits {n : ℕ} (C : Circuit) (mask : ℕ) :=
  ∀ i j : Fin n, C.eval (List.ofFn (pair i j)) = label mask i j

/-- The desk sketch is a valid upper bound of ten, not nine. -/
theorem upper : ∃ C : Circuit, FanInTwo C ∧ C.size = 10 ∧ Fits (n := 6) C 4312639 := by
  refine ⟨⟨[⟨.or, [1,5]⟩, ⟨.not, [6]⟩, ⟨.and, [2,7]⟩, ⟨.or, [3,4]⟩, ⟨.or, [5,9]⟩,
    ⟨.and, [1,10]⟩, ⟨.and, [3,4]⟩, ⟨.or, [0,8]⟩, ⟨.or, [11,13]⟩, ⟨.or, [12,14]⟩], 15⟩,
    ?_, by decide, ?_⟩
  · simp [FanInTwo]
  · unfold Fits; decide +kernel

/-- From *any* extension of the six-point promise computed in `s+1` gates, extract a
five-point circuit of at most `s` gates. No values outside the promise are specified. -/
theorem quotient {C : Circuit} {s : ℕ} (hc : FanInTwo C) (hs : C.size ≤ s+1)
    (h : Fits (n := 6) C 4312639) :
    ∃ D : Circuit, FanInTwo D ∧ D.size ≤ s ∧ Fits (n := 5) D 8668 := by
  let f := fun x : Fin 6 → Bool => C.eval (List.ofFn x)
  have hd : ∃ z, f (Fin.cons true z) ≠ f (Fin.cons false z) := by
    refine ⟨pair (0 : Fin 5) 0, ?_⟩
    change C.eval _ ≠ C.eval _
    rw [show Fin.cons true (pair (0 : Fin 5) 0) = pair (0 : Fin 6) 1 by decide,
      show Fin.cons false (pair (0 : Fin 5) 0) = pair (1 : Fin 6) 1 by decide, h, h]
    decide
  have lift : ∀ i j : Fin 5, Fin.cons false (pair i j) = pair i.succ j.succ := by decide
  have hlab : ∀ i j : Fin 5, label 4312639 i.succ j.succ = label 8668 i j := by decide
  have he (i j : Fin 5) : f (Fin.cons false (pair i j)) = label 8668 i j := by
    change C.eval (List.ofFn _) = _; rw [lift, h, hlab]
  have hn : ∃ x y, f (Fin.cons false x) ≠ f (Fin.cons false y) := by
    refine ⟨pair (0 : Fin 5) 0, pair (1 : Fin 5) 1, ?_⟩
    rw [he, he]; decide
  obtain ⟨D, ok, sz, ev⟩ := pinHead f ⟨C, hc, hs, fun _ => rfl⟩ hd hn
  exact ⟨D, ok, sz, fun i j => (ev (pair i j)).trans (he i j)⟩

/-- A second strict restriction: the last five-point input matters, and setting it
low leaves the nonconstant four-point mask 2284. -/
theorem quotientFour {C : Circuit} {s : ℕ} (hc : FanInTwo C) (hs : C.size ≤ s+1)
    (h : Fits (n := 5) C 8668) :
    ∃ D : Circuit, FanInTwo D ∧ D.size ≤ s ∧ Fits (n := 4) D 2284 := by
  let f := fun x : Fin 5 → Bool => C.eval (List.ofFn x)
  have hd : ∃ z, f (Function.update z (Fin.last 4) (!z (Fin.last 4))) ≠ f z := by
    refine ⟨pair 0 0, ?_⟩
    rw [show Function.update (pair 0 0) (Fin.last 4) (!(pair 0 0 (Fin.last 4))) = pair 0 4 by decide]
    exact (show label 8668 (0 : Fin 5) 4 ≠ label 8668 (0 : Fin 5) 0 by decide) ∘
      (fun e => (h 0 4).symm.trans (e.trans (h 0 0)))
  have lift : ∀ i j : Fin 4, Fin.snoc (pair i j) false = pair i.castSucc j.castSucc := by decide
  have hlab : ∀ i j : Fin 4, label 8668 i.castSucc j.castSucc = label 2284 i j := by decide
  have he (i j : Fin 4) : f (Fin.snoc (pair i j) false) = label 2284 i j := by
    change C.eval (List.ofFn _) = _; rw [lift, h, hlab]
  have hn : ∃ x y, f (Fin.snoc x false) ≠ f (Fin.snoc y false) := by
    refine ⟨pair (0 : Fin 4) 0, pair (1 : Fin 4) 1, ?_⟩
    rw [he, he]; decide
  obtain ⟨D, ok, sz, ev⟩ := Helpers.gate_elim 4 f false s hd hn ⟨C, hc, hs, fun _ => rfl⟩
  exact ⟨D, ok, sz, fun i j => (ev (pair i j)).trans (he i j)⟩

end PEqualNP.Outside.Bounds24937
