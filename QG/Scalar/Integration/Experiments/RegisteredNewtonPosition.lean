import QG.Scalar.Integration.LocalTests.RegisteredBandSpecies
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftWindows

/-! Apply the conversion multiplier to the fitted momentum cut of `sp:II:dy:hits`. The same
operator is used with the free test in Theorem 5. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private theorem soft_iff {c : Constants} {B : ℝ} (u : completedHilbert.E) :
    QG.Scalar.Laboratory.NewtonSoftLegs c B completedSectors u ↔
      InRegion (base c) {p | frequency c p < B ^ (-(1/8) : ℝ)} u := by
  constructor
  · intro h n
    filter_upwards [h n] with k hk σ hσ
    exact hk fun e => hσ (congrFun e σ)
  · intro h n
    filter_upwards [h n] with k hk hne i
    by_contra hi
    apply hne
    funext σ
    by_contra hσ
    exact hi (hk σ hσ i)

/-- Use directly as the remaining soft input of the installed trial. -/
theorem speciesLift_newton {c : Constants} {first : ℕ} (hf : 0 < first)
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) :
    QG.Scalar.Laboratory.NewtonSoftPosition c first (speciesLift c A) := by
  intro j hj u hu
  have h : 1 < r j := one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (hf.trans_le hj).ne'
  exact (soft_iff _).mpr (speciesLift_soft A j h ((soft_iff u).mp hu))

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
