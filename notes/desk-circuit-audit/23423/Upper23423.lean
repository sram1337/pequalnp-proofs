import PEqualNP.Defs

theorem PEqualNP.Outside.Upper23423 : PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (851455 : ℕ).testBit (6 * u.val + v.val)) 9 := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [6, 12]⟩,
    ⟨.and, [1, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [0, 17]⟩], 18⟩,
    ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
