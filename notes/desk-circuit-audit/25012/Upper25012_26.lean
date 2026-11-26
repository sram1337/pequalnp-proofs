import PEqualNP.Defs

-- Local checked upper bound; the leased statement asks for 25, not 26.
example : PEqualNP.Represents.RepSizeAtMost
    (fun u v : Fin 8 => (15612158718957067875 : ℕ).testBit (8 * u.val + v.val)) 26 := by
  refine ⟨⟨[⟨.or, [13, 1]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.or, [6, 19]⟩,
    ⟨.or, [20, 11]⟩,
    ⟨.or, [19, 18]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [15, 24]⟩,
    ⟨.or, [25, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [26, 16]⟩,
    ⟨.or, [27, 24]⟩,
    ⟨.or, [29, 18]⟩,
    ⟨.and, [28, 21]⟩,
    ⟨.and, [30, 23]⟩,
    ⟨.and, [27, 22]⟩,
    ⟨.and, [26, 17]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.and, [15, 7]⟩,
    ⟨.or, [31, 32]⟩,
    ⟨.or, [37, 33]⟩,
    ⟨.or, [38, 34]⟩,
    ⟨.or, [39, 35]⟩,
    ⟨.or, [40, 36]⟩], 41⟩,
    ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
