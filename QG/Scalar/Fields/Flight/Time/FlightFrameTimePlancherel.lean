import QG.Scalar.Fields.Flight.Grazing.FlightGrazingFourier

/-! The angular Fourier transform preserves the componentwise defect bound
after transporting the time derivative. -/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry (FourierLp)
open QG.Scalar.Laboratory (faceFlatComplexFourier)

open private grazingAngularFourier grazingAngularFourier_norm grazingAngularFourier_schwartz
  from QG.Scalar.Fields.Flight.Grazing.FlightGrazingFourier

set_option autoImplicit false

local notation "Slots" => Component → FourierLp
local notation "Env" => 𝓢(Space3, ℂ)

theorem flight_frame_time_plancherel :
    ∃ U : FourierLp →L[ℂ] FourierLp,
      (∀ {v : FourierLp} {f : Env}, (⇑v =ᵐ[volume] f) →
        U v = (faceFlatComplexFourier f).toLp 2 volume) ∧
      ∀ {u : Component → ℝ → FourierLp} {v D : Slots} {t K : ℝ},
        0 ≤ K → (∀ a, HasDerivAt (u a) (v a) t) →
        (∀ a, ‖Complex.I • v a - D a‖ ≤ K) →
        let z := fun r a => U (u a r)
        let w := fun a => U (D a)
        ∃ z' : Slots, HasDerivAt z z' t ∧ ‖z' + Complex.I • w‖ ≤ K := by
  refine ⟨grazingAngularFourier, ?_, ?_⟩
  · intro v f hv
    have hEq : v = f.toLp 2 volume := Lp.ext (hv.trans (f.coeFn_toLp 2 volume).symm)
    rw [hEq]
    exact Lp.ext ((grazingAngularFourier_schwartz f).trans
      ((faceFlatComplexFourier f).coeFn_toLp 2 volume).symm)
  · intro u v D t K hK hu hD z w
    refine ⟨fun a => grazingAngularFourier (v a), ?_, ?_⟩
    · apply hasDerivAt_pi.mpr
      intro a
      exact (grazingAngularFourier.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hu a)
    · apply (pi_norm_le_iff_of_nonneg hK).mpr
      intro a
      change ‖grazingAngularFourier (v a) + Complex.I • grazingAngularFourier (D a)‖ ≤ K
      rw [← map_smul, ← map_add, grazingAngularFourier_norm]
      have hRotate : v a + Complex.I • D a = (-Complex.I) • (Complex.I • v a - D a) := by
        rw [smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul,
          sub_neg_eq_add]
      rw [hRotate, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact hD a

end QG.Scalar.Fields
