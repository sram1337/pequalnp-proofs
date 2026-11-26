import PEqualNP.Defs

namespace PEqualNP.Outside.Refute23423

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive E where
  | var (i : Nat)
  | lit (b : Bool)
  | conj (x y : E)
  | disj (x y : E)

def E.eval (e : E) (x : List Bool) : Bool :=
  match e with
  | .var i => x.getD i false
  | .lit b => b
  | .conj a b => a.eval x && b.eval x
  | .disj a b => a.eval x || b.eval x

def E.vars : E → List Nat
  | .var i => [i]
  | .lit _ => []
  | .conj a b | .disj a b => a.vars ++ b.vars

private def wire (n i : Nat) : E := if i < n then .var i else .lit false

private theorem wire_length (n i : Nat) : (wire n i).vars.length ≤ 1 := by
  simp only [wire]; split <;> simp [E.vars]

private theorem wire_bounded (n i : Nat) : ∀ j ∈ (wire n i).vars, j < n := by
  simp only [wire]; split <;> simp_all [E.vars]

private theorem wire_eval {n : Nat} (x : List Bool) (hn : x.length = n) (i : Nat) :
    (wire n i).eval x = x.getD i false := by
  simp only [wire]; split
  · rfl
  · exact (List.getD_eq_default _ _ (by omega)).symm

private def sub (k : Nat) (r : E) : E → E
  | .var i => if i = k then r else .var i
  | .lit b => .lit b
  | .conj a b => .conj (sub k r a) (sub k r b)
  | .disj a b => .disj (sub k r a) (sub k r b)

private def expand (k : Nat) (ys xs : List Nat) :=
  xs.flatMap fun i => if i = k then ys else [i]

private theorem sub_vars (k : Nat) (r e : E) : (sub k r e).vars = expand k r.vars e.vars := by
  induction e with
  | var i => by_cases hi : i = k <;> simp [sub, E.vars, expand, hi]
  | lit b => rfl
  | conj a b ha hb | disj a b ha hb => simp [sub, E.vars, ha, hb, expand]

private theorem expand_absent {k : Nat} (ys xs : List Nat) (hk : k ∉ xs) :
    expand k ys xs = xs := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    have ha : k ≠ a := fun h => hk (h ▸ List.mem_cons_self)
    have hl : k ∉ l := fun h => hk (List.mem_cons_of_mem a h)
    simpa [expand, Ne.symm ha] using congrArg (a :: ·) (ih hl)

private theorem expand_mem {k j : Nat} {ys xs : List Nat} (hj : j ∈ expand k ys xs) :
    (j ≠ k ∧ j ∈ xs) ∨ j ∈ ys := by
  rcases List.mem_flatMap.mp hj with ⟨i, hi, hij⟩
  by_cases h : i = k
  · exact Or.inr (by simpa [h] using hij)
  · have he : j = i := by simpa [h] using hij
    exact Or.inl (he ▸ ⟨h, hi⟩)

/-- Eliminating one used wire removes it from the pending support before at most two
    operands are inserted. This bound does not require the removed wire to occur once. -/
private theorem expand_card (k : Nat) (ys xs : List Nat) (hy : ys.length ≤ 2) :
    (expand k ys xs).toFinset.card ≤ xs.toFinset.card + 1 := by
  by_cases hk : k ∈ xs
  · have hs : (expand k ys xs).toFinset ⊆ xs.toFinset.erase k ∪ ys.toFinset := by
      intro j hj
      simpa using expand_mem (List.mem_toFinset.mp hj)
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_union_le (xs.toFinset.erase k) ys.toFinset
    have h3 := Finset.card_erase_add_one (List.mem_toFinset.mpr hk)
    have h4 := List.toFinset_card_le ys
    omega
  · rw [expand_absent _ _ hk]; omega

/-- When the pending wires are distinct, the same growth bound holds even counting
    occurrences (irrespective of collisions among the newly inserted operands). -/
private theorem expand_length (k : Nat) (ys xs : List Nat) (hy : ys.length ≤ 2)
    (hx : xs.Nodup) : (expand k ys xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [expand]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hx
    change ((if a = k then ys else [a]) ++ expand k ys l).length ≤ (a :: l).length + 1
    by_cases h : a = k
    · subst a; simp [expand_absent _ _ ha]; omega
    · have := ih hl; simp [h]; omega

private theorem nodup_of_card {xs : List Nat} (h : xs.toFinset.card = xs.length) : xs.Nodup :=
  (Multiset.toFinset_card_eq_card_iff_nodup (m := (xs : Multiset Nat))).mp h

private theorem expand_budget (k : Nat) (ys xs : List Nat) (hy : ys.length ≤ 2) (b : Nat)
    (hx : xs.toFinset.card < b ∨ xs.length ≤ b) :
    (expand k ys xs).toFinset.card < b+1 ∨ (expand k ys xs).length ≤ b+1 := by
  by_cases h : xs.toFinset.card < b
  · left; have := expand_card k ys xs hy; omega
  · have hl := hx.resolve_left h
    have := List.toFinset_card_le xs
    have hd := nodup_of_card (xs := xs) (by omega)
    right; have := expand_length k ys xs hy hd; omega

private theorem sub_eval (n : Nat) (r e : E) (x : List Bool) (b : Bool) (hn : x.length = n)
    (hr : r.eval x = b) (he : ∀ i ∈ e.vars, i < n+1) :
    (sub n r e).eval x = e.eval (x ++ [b]) := by
  induction e with
  | var i =>
    have hi := he i (by simp [E.vars])
    by_cases h : i = n
    · subst i; simp [sub, E.eval, hr, ← hn]
    · simp only [sub, ite_eq_right h, E.eval, List.getD_append _ _ _ _ (show i < x.length by omega)]
  | lit b => rfl
  | conj a b ha hb | disj a b ha hb =>
    simp only [E.vars, List.mem_append] at he
    simp [sub, E.eval, ha (fun i hi => he i (Or.inl hi)), hb (fun i hi => he i (Or.inr hi))]

private theorem gateExpr (n : Nat) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ r : E, r.vars.length ≤ 2 ∧ (∀ i ∈ r.vars, i < n) ∧
      ∀ x : List Bool, x.length = n → r.eval x = g.op.eval (g.inputs.map (x.getD · false)) := by
  obtain ⟨op, l⟩ := g
  obtain ⟨hop, hl⟩ := hg
  change op = .and ∨ op = .or at hop
  change l.length ≤ 2 at hl
  cases l with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨.lit true, by decide, by simp [E.vars], by intros; rfl⟩
    · exact ⟨.lit false, by decide, by simp [E.vars], by intros; rfl⟩
  | cons a l =>
    cases l with
    | nil =>
      refine ⟨wire n a, by have := wire_length n a; omega, wire_bounded n a, ?_⟩
      intro x hx; rcases hop with rfl | rfl <;> simp [wire_eval x hx, GateOp.eval]
    | cons b l =>
      cases l with
      | nil =>
        have hlen : ((wire n a).vars ++ (wire n b).vars).length ≤ 2 := by
          rw [List.length_append]; have := wire_length n a; have := wire_length n b; omega
        have hbd : ∀ i ∈ (wire n a).vars ++ (wire n b).vars, i < n := by
          intro i hi
          exact (List.mem_append.mp hi).elim (wire_bounded n a i) (wire_bounded n b i)
        rcases hop with rfl | rfl
        · refine ⟨.conj (wire n a) (wire n b), hlen, hbd, ?_⟩
          intro x hx; simp [E.eval, wire_eval x hx, GateOp.eval]
        · refine ⟨.disj (wire n a) (wire n b), hlen, hbd, ?_⟩
          intro x hx; simp [E.eval, wire_eval x hx, GateOp.eval]
      | cons c l => simp at hl

/-- Convert the output cone to an expression. The budget has two cases: slack
    on distinct variables, or an occurrence bound (which gives read-once at equality). -/
private theorem foldCone (gs : List Gate) (o n : Nat) (hg : Monotone2 ⟨gs, o⟩) :
    ∃ e : E, (∀ x : List Bool, x.length = n → e.eval x = (Circuit.mk gs o).eval x) ∧
      (∀ i ∈ e.vars, i < n) ∧ (e.vars.toFinset.card < gs.length+1 ∨ e.vars.length ≤ gs.length+1) := by
  induction gs generalizing n with
  | nil =>
    exact ⟨wire n o, fun x hx => wire_eval x hx o, wire_bounded n o, Or.inr (wire_length n o)⟩
  | cons g gs ih =>
    obtain ⟨e, he, hb, hc⟩ := ih (n+1) (fun a ha => hg a (List.mem_cons_of_mem g ha))
    obtain ⟨r, hrl, hrb, hr⟩ := gateExpr n g (hg g List.mem_cons_self)
    refine ⟨sub n r e, ?_, ?_, ?_⟩
    · intro x hx
      let b := g.op.eval (g.inputs.map (x.getD · false))
      rw [sub_eval n r e x b hx (hr x hx) hb, he (x ++ [b]) (by simp [hx])]
      rfl
    · intro i hi; rw [sub_vars] at hi
      rcases expand_mem hi with ⟨hne, hm⟩ | hm
      · have := hb i hm; omega
      · exact hrb i hm
    · rw [sub_vars]; exact expand_budget n r.vars e.vars hrl (gs.length+1) hc

/-- A monotone binary circuit with `s` gates reads at most `s+1` distinct inputs.
    If it reads all `s+1` in the extracted expression, each occurs exactly once. -/
theorem circuitCone (C : Circuit) (n : Nat) (h : Monotone2 C) :
    ∃ e : E, (∀ x : List Bool, x.length = n → e.eval x = C.eval x) ∧
      (∀ i ∈ e.vars, i < n) ∧ e.vars.toFinset.card ≤ C.size+1 ∧
      (e.vars.toFinset.card ≤ C.size ∨ e.vars.Nodup) := by
  obtain ⟨e, he, hb, hc⟩ := foldCone C.gates C.output n h
  change e.vars.toFinset.card < C.size+1 ∨ e.vars.length ≤ C.size+1 at hc
  have := List.toFinset_card_le e.vars
  refine ⟨e, he, hb, by omega, ?_⟩
  by_cases hh : e.vars.toFinset.card ≤ C.size
  · exact Or.inl hh
  · exact Or.inr (nodup_of_card (by omega))

theorem circuitCone8 (C : Circuit) (h : Monotone2 C) (hs : C.size ≤ 8) :
    ∃ e : E, (∀ x : List Bool, x.length = 10 → e.eval x = C.eval x) ∧
      (∀ i ∈ e.vars, i < 10) ∧ e.vars.toFinset.card ≤ 9 ∧
      (e.vars.toFinset.card ≤ 8 ∨ e.vars.Nodup) := by
  obtain ⟨e, he, hb, hcard, hnd⟩ := circuitCone C 10 h
  exact ⟨e, he, hb, by omega, hnd.imp (fun h => h.trans hs) id⟩

open PEqualNP.Represents (oneEach)

/-- Ordering just the inputs actually read suffices for monotonicity. -/
theorem E.eval_mono_on_vars (e : E) {x y : List Bool}
    (h : ∀ i ∈ e.vars, x.getD i false ≤ y.getD i false) : e.eval x ≤ e.eval y := by
  induction e with
  | var i => exact h i (by simp [vars])
  | lit b => exact le_rfl
  | conj a b ha hb | disj a b ha hb =>
    have h₁ := ha fun i hi => h i (List.mem_append_left _ hi)
    have h₂ := hb fun i hi => h i (List.mem_append_right _ hi)
    first
    | exact (show ∀ a b c d : Bool, a ≤ c → b ≤ d → (a && b) ≤ (c && d) by decide) _ _ _ _ h₁ h₂
    | exact (show ∀ a b c d : Bool, a ≤ c → b ≤ d → (a || b) ≤ (c || d) by decide) _ _ _ _ h₁ h₂

def Agrees23423 (e : E) : Prop := ∀ (r : Fin 4) (c : Fin 6),
  e.eval (oneEach r c) = (851455 : Nat).testBit (6 * r.val + c.val)

/-- If the output drops while only input `k` may drop, `k` must be read. -/
private theorem drop_requires_var {e : E} (he : Agrees23423 e) (k : Nat)
    (r : Fin 4) (c : Fin 6) (s : Fin 4) (d : Fin 6)
    (src : (851455 : Nat).testBit (6 * r.val + c.val) = true)
    (dst : (851455 : Nat).testBit (6 * s.val + d.val) = false)
    (ordered : ∀ i : Fin 10, i.val ≠ k →
      (oneEach r c).getD i.val false ≤ (oneEach s d).getD i.val false) : k ∈ e.vars := by
  by_contra hk
  have h := e.eval_mono_on_vars (x := oneEach r c) (y := oneEach s d) (by
    intro i hi
    by_cases hlt : i < 10
    · exact ordered ⟨i, hlt⟩ (fun eq => hk (eq ▸ hi))
    · rw [List.getD_eq_default _ _ (by simp [oneEach]; omega),
          List.getD_eq_default _ _ (by simp [oneEach]; omega)])
  rw [he r c, he s d, src, dst] at h
  exact (by decide : ¬ (true ≤ false)) h

/-- The three row wires and six column wires certified by output drops. -/
def mandatoryInputs : Finset Nat := {0, 1, 2, 4, 5, 6, 7, 8, 9}

theorem mandatory_mem_vars {e : E} (he : Agrees23423 e) {k : Nat}
    (hk : k ∈ mandatoryInputs) : k ∈ e.vars := by
  simp only [mandatoryInputs, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply drop_requires_var he 0 0 2 3 2 <;> decide +kernel
  · apply drop_requires_var he 1 1 2 3 2 <;> decide +kernel
  · apply drop_requires_var he 2 2 2 3 2 <;> decide +kernel
  · apply drop_requires_var he 4 1 0 1 3 <;> decide +kernel
  · apply drop_requires_var he 5 1 1 1 3 <;> decide +kernel
  · apply drop_requires_var he 6 1 2 1 3 <;> decide +kernel
  · apply drop_requires_var he 7 2 3 2 4 <;> decide +kernel
  · apply drop_requires_var he 8 1 4 1 3 <;> decide +kernel
  · apply drop_requires_var he 9 1 5 1 3 <;> decide +kernel

private theorem mandatory_subset {e : E} (he : Agrees23423 e) :
    mandatoryInputs ⊆ e.vars.toFinset :=
  fun _ hk => List.mem_toFinset.mpr (mandatory_mem_vars he hk)

theorem nine_le_vars_card {e : E} (he : Agrees23423 e) : 9 ≤ e.vars.toFinset.card := by
  calc 9 = mandatoryInputs.card := by decide
       _ ≤ _ := Finset.card_le_card (mandatory_subset he)

theorem three_not_mem_of_card_le_nine {e : E} (he : Agrees23423 e)
    (hcard : e.vars.toFinset.card ≤ 9) : 3 ∉ e.vars := by
  have h := Finset.eq_of_subset_of_card_le (mandatory_subset he)
    (show e.vars.toFinset.card ≤ mandatoryInputs.card from hcard)
  intro hmem
  exact (by decide : 3 ∉ mandatoryInputs) (h ▸ List.mem_toFinset.mpr hmem)

namespace Table

-- The nine selected points in row-major order: rows 1–3, columns 2–4.
private def row (i : Fin 9) : Fin 4 := ⟨1 + i.val / 3, by omega⟩
private def col (i : Fin 9) : Fin 6 := ⟨2 + i.val % 3, by omega⟩
private def wire (k : Fin 5) : Nat := [1,2,6,7,8][k.val]!

-- A finite certificate indexed by a mask of available nonconstant wires.
-- Its construction need not be trusted: closure and the base cases are proved below.
private def tables (m : BitVec 5) : List (BitVec 9) :=
  match m.toNat with
  | 0 => [0, 511]
  | 1 => [0, 7, 511]
  | 2 => [0, 56, 511]
  | 3 => [0, 7, 56, 63, 511]
  | 4 => [0, 73, 511]
  | 5 => [0, 1, 7, 73, 79, 511]
  | 6 => [0, 8, 56, 73, 121, 511]
  | 7 => [0, 1, 7, 8, 9, 15, 56, 57, 63, 73, 79, 121, 127, 511]
  | 8 => [0, 146, 511]
  | 9 => [0, 2, 7, 146, 151, 511]
  | 10 => [0, 16, 56, 146, 186, 511]
  | 11 => [0, 2, 7, 16, 18, 23, 56, 58, 63, 146, 151, 186, 191, 511]
  | 12 => [0, 73, 146, 219, 511]
  | 13 => [0, 1, 2, 3, 7, 73, 75, 79, 146, 147, 151, 219, 223, 511]
  | 14 => [0, 8, 16, 24, 56, 73, 89, 121, 146, 154, 186, 219, 251, 511]
  | 15 => [0, 1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 18, 23, 24, 27, 31, 56, 57, 58, 59, 63, 73, 75, 79, 89, 91, 95, 121, 123, 127, 146, 147, 151, 154, 155, 159, 186, 187, 191, 219, 223, 251, 255, 511]
  | 16 => [0, 292, 511]
  | 17 => [0, 4, 7, 292, 295, 511]
  | 18 => [0, 32, 56, 292, 316, 511]
  | 19 => [0, 4, 7, 32, 36, 39, 56, 60, 63, 292, 295, 316, 319, 511]
  | 20 => [0, 73, 292, 365, 511]
  | 21 => [0, 1, 4, 5, 7, 73, 77, 79, 292, 293, 295, 365, 367, 511]
  | 22 => [0, 8, 32, 40, 56, 73, 105, 121, 292, 300, 316, 365, 381, 511]
  | 23 => [0, 1, 4, 5, 7, 8, 9, 12, 15, 32, 33, 36, 39, 40, 45, 47, 56, 57, 60, 61, 63, 73, 77, 79, 105, 109, 111, 121, 125, 127, 292, 293, 295, 300, 301, 303, 316, 317, 319, 365, 367, 381, 383, 511]
  | 24 => [0, 146, 292, 438, 511]
  | 25 => [0, 2, 4, 6, 7, 146, 150, 151, 292, 294, 295, 438, 439, 511]
  | 26 => [0, 16, 32, 48, 56, 146, 178, 186, 292, 308, 316, 438, 446, 511]
  | 27 => [0, 2, 4, 6, 7, 16, 18, 20, 23, 32, 34, 36, 39, 48, 54, 55, 56, 58, 60, 62, 63, 146, 150, 151, 178, 182, 183, 186, 190, 191, 292, 294, 295, 308, 310, 311, 316, 318, 319, 438, 439, 446, 447, 511]
  | 28 => [0, 73, 146, 219, 292, 365, 438, 511]
  | 29 => [0, 1, 2, 3, 4, 5, 6, 7, 73, 75, 77, 79, 146, 147, 150, 151, 219, 223, 292, 293, 294, 295, 365, 367, 438, 439, 511]
  | 30 => [0, 8, 16, 24, 32, 40, 48, 56, 73, 89, 105, 121, 146, 154, 178, 186, 219, 251, 292, 300, 308, 316, 365, 381, 438, 446, 511]
  | 31 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 39, 40, 42, 45, 47, 48, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 73, 75, 77, 79, 89, 91, 93, 95, 105, 107, 109, 111, 121, 123, 125, 127, 146, 147, 150, 151, 154, 155, 158, 159, 178, 179, 182, 183, 186, 187, 190, 191, 219, 223, 251, 255, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 316, 317, 318, 319, 365, 367, 381, 383, 438, 439, 446, 447, 511]
  | _ => []

private theorem closureCheck : ∀ m n : BitVec 5, m &&& n = 0 →
    (tables m).all (fun a => (tables n).all fun b =>
      (tables (m ||| n)).contains (a &&& b) && (tables (m ||| n)).contains (a ||| b)) = true := by
  decide +kernel

private theorem closed : ∀ (m n : BitVec 5), m &&& n = 0 →
    ∀ a ∈ tables m, ∀ b ∈ tables n,
      (a &&& b) ∈ tables (m ||| n) ∧ (a ||| b) ∈ tables (m ||| n) := by
  simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] using closureCheck

private theorem absent : ∀ m : BitVec 5, (29 : BitVec 9) ∉ tables m := by decide +kernel

private def leaf (i : Fin 10) : BitVec 5 × BitVec 9 :=
  match i.val with
  | 1 => (1, 7) | 2 => (2, 56) | 6 => (4, 73) | 7 => (8, 146) | 8 => (16, 292)
  | _ => (0, 0)

private theorem leaves : ∀ (i : Fin 10), i.val ≠ 3 →
    (leaf i).2 ∈ tables (leaf i).1 ∧
    (∀ k : Fin 5, (leaf i).1.getLsbD k → wire k = i.val) ∧
    (∀ p : Fin 9, (leaf i).2.getLsbD p = (oneEach (row p) (col p)).getD i false) := by
  decide +kernel

-- A subtree's table is certified by a mask which only claims actual leaves.
private def Certified (vs : List Nat) (f : Fin 9 → Bool) : Prop :=
  ∃ (m : BitVec 5) (a : BitVec 9), a ∈ tables m ∧
    (∀ k : Fin 5, m.getLsbD k → wire k ∈ vs) ∧ (∀ p : Fin 9, a.getLsbD p = f p)

private theorem combine {xs ys : List Nat} {f g : Fin 9 → Bool}
    (h : (xs ++ ys).Nodup) (hf : Certified xs f) (hg : Certified ys g) :
    Certified (xs ++ ys) (fun p => f p && g p) ∧
    Certified (xs ++ ys) (fun p => f p || g p) := by
  obtain ⟨m, a, ha, hm, ea⟩ := hf
  obtain ⟨n, b, hb, hn, eb⟩ := hg
  have dis : m &&& n = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (m &&& n).getLsbD i = (BitVec.ofNat 5 0).getLsbD i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_imp]
    intro hm'
    apply Bool.eq_false_iff.mpr
    intro hn'
    exact (List.nodup_append.mp h).2.2 _ (hm ⟨i,hi⟩ hm') _ (hn ⟨i,hi⟩ hn') rfl
  have sub : ∀ k : Fin 5, (m ||| n).getLsbD k → wire k ∈ xs ++ ys := by
    intro k hk
    simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hk
    exact List.mem_append.mpr (hk.imp (hm k) (hn k))
  obtain ⟨hc, hd⟩ := closed m n dis a ha b hb
  exact ⟨⟨_, _, hc, sub, fun p => by simp only [BitVec.getLsbD_and, ea p, eb p]⟩,
         ⟨_, _, hd, sub, fun p => by simp only [BitVec.getLsbD_or, ea p, eb p]⟩⟩

private theorem certified (e : E) (nd : e.vars.Nodup) (miss : 3 ∉ e.vars)
    (bound : ∀ i ∈ e.vars, i < 10) : Certified e.vars (fun p => e.eval (oneEach (row p) (col p))) := by
  induction e with
  | var i =>
    obtain ⟨ha, hs, he⟩ := leaves ⟨i, bound i (by simp [E.vars])⟩ (by simpa [E.vars, eq_comm] using miss)
    exact ⟨_, _, ha, fun k hk => by simpa [E.vars] using hs k hk, he⟩
  | lit b =>
    cases b
    · exact ⟨0, 0, by decide, by decide, by decide⟩
    · exact ⟨0, 511, by decide, by decide, by decide⟩
  | conj x y hx hy | disj x y hx hy =>
    change (x.vars ++ y.vars).Nodup at nd
    simp only [E.vars, List.mem_append, not_or] at miss bound
    have hx' := hx (List.nodup_append.mp nd).1 miss.1 (fun i hi => bound i (.inl hi))
    have hy' := hy (List.nodup_append.mp nd).2.1 miss.2 (fun i hi => bound i (.inr hi))
    first | exact (combine nd hx' hy').1 | exact (combine nd hx' hy').2

private theorem bits : ∀ p : Fin 9, (29 : BitVec 9).getLsbD p =
    (851455 : Nat).testBit (6 * (row p).val + (col p).val) := by decide +kernel

/-- No read-once expression omitting wire 3 represents the given adjacency table. -/
theorem obstruction (e : E) (nd : e.vars.Nodup) (miss : 3 ∉ e.vars)
    (bound : ∀ i ∈ e.vars, i < 10)
    (correct : ∀ (u : Fin 4) (v : Fin 6), e.eval (oneEach u v) =
      (851455 : Nat).testBit (6 * u.val + v.val)) : False := by
  obtain ⟨m, a, ha, _, he⟩ := certified e nd miss bound
  have eq : a = 29 := BitVec.eq_of_getLsbD_eq fun i hi =>
    (he ⟨i, hi⟩).trans ((correct _ _).trans (bits ⟨i, hi⟩).symm)
  exact absent m (eq ▸ ha)

end Table

end PEqualNP.Outside.Refute23423

open PEqualNP.Outside.Refute23423 PEqualNP.Represents

theorem PEqualNP.Outside.Refute23423 :
    ¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (851455 : ℕ).testBit (6 * u.val + v.val)) 8 := by
  rintro ⟨C, hmono, hsize, hrep⟩
  obtain ⟨e, he, hbound, hcard, hsmall⟩ := circuitCone8 C hmono hsize
  have correct : Agrees23423 e := fun u v =>
    (he (oneEach u v) (by simp [oneEach])).trans (hrep u v)
  have hnine := nine_le_vars_card correct
  exact Table.obstruction e (hsmall.resolve_left (by omega))
    (three_not_mem_of_card_le_nine correct hcard) hbound correct
