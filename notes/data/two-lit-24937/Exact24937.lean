import Five24937
import Bounds24937

namespace PEqualNP.Outside.Bounds24937
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT

/-- The LRAT check discharges the sole extra hypothesis *externally*. -/
theorem sixLower_of_unsat (hu : ¬ FormulaSat Five24937.formula)
    (C : Circuit) (hc : FanInTwo C) (h : Fits (n := 6) C 4312639) : 10 ≤ C.size := by
  by_contra! hs
  obtain ⟨D, hd, sd, fd⟩ := quotient (s := 8) hc (by omega) h
  have := Five24937.of_unsat hu D hd fd
  omega

#print axioms sixLower_of_unsat
end PEqualNP.Outside.Bounds24937
