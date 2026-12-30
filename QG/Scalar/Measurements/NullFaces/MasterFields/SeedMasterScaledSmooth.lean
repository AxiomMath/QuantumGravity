import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledNumerator

/-! Smoothness of the divided polynomial before evaluating it on the seed. -/

noncomputable section

open Matrix QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedMasterScaledNumerator from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledNumerator

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem seedMaster_scaled_numerator_smooth {Ω : Set (ℝ × QuotientPoint)}
    {q r k D t u h f L N c m v : (ℝ × QuotientPoint) → ℝ}
    (hq : ContDiffOn ℝ ∞ q Ω) (hr : ContDiffOn ℝ ∞ r Ω)
    (hk : ContDiffOn ℝ ∞ k Ω) (hD : ContDiffOn ℝ ∞ D Ω)
    (ht : ContDiffOn ℝ ∞ t Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hh : ContDiffOn ℝ ∞ h Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hL : ContDiffOn ℝ ∞ L Ω) (hN : ContDiffOn ℝ ∞ N Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) (hm : ContDiffOn ℝ ∞ m Ω)
    (hv : ContDiffOn ℝ ∞ v Ω) :
    ContDiffOn ℝ ∞ (fun a => seedMasterScaledNumerator
      (q a) (r a) (k a) (D a) (t a) (u a) (h a) (f a) (L a) (N a) (c a) (m a) (v a)) Ω := by
  let mat : (Fin 2 → Fin 2 → ℝ) ≃L[ℝ] Block2 :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hEntry (i j : Fin 2) :
      ContDiffOn ℝ ∞ (fun a => seedMasterScaledNumerator
        (q a) (r a) (k a) (D a) (t a) (u a) (h a) (f a) (L a) (N a) (c a) (m a) (v a) i j) Ω := by
    fin_cases i <;> fin_cases j <;> simp [seedMasterScaledNumerator] <;> fun_prop
  exact mat.contDiff.contDiffOn.comp
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hEntry i)) (fun _ _ => Set.mem_univ _)

end QG.Scalar.Laboratory
