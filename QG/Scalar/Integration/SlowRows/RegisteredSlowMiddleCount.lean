import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleSteps
import QG.Scalar.Scattering.Products.FieldMiddleCount

/-! The corrected three-creator row raises exact total particle count by three. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering

set_option autoImplicit false

/-- The fixed-count shift holds for every vector in the full total number sector. -/
theorem slowMiddle_orderedCount {H : Hilbert} {d : ℕ} (S : Sectors H)
    (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (hpair : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (k M : ℕ) (q j l : Fin d) (n : ℕ) (u : H.E)
    (hu : orderedCount S n u = u) :
    let T := relativeEntry_wickOccupationColumns S e he hpair
    orderedCount S (n+3) (slowMiddle T k M q j l u) = slowMiddle T k M q j l u := by
  intro T
  rw [slowMiddle_eq_steps]
  simp only [ContinuousLinearMap.comp_apply]
  have hq := fieldMiddleCount_create S e he hpair (M+2) q (slowMiddleFirstProfile k M)
    (slowMiddleFirstProfile_above k M) hu
  have hl := fieldMiddleCount_create S e he hpair (M+2) l (slowMiddleUnitProfile M)
    (slowMiddleUnitProfile_above M) hq
  exact fieldMiddleCount_create S e he hpair (M+2) j (slowMiddleUnitProfile M)
    (slowMiddleUnitProfile_above M) hl

end QG.Scalar.Integration.RegisteredSplitting
