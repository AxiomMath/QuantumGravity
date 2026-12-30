import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierLongitudinal
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout

/-! On one neighbourhood of the flat configuration, both longitudinal
eigenrows and the derivatives of their principal coefficients have a
common uniform bound. -/

noncomputable section
open Filter Metric QG.ScalarModel QG.Canonical
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private def longitudinalCoefficient : Fin 6 → (ReducedComponent → ℝ) → ℝ :=
  ![reducedLongitudinalVelocityCoeff, reducedLongitudinalGradientCoeff,
    reducedLongitudinalEigenvalue false, reducedLongitudinalEigenvalue true,
    fun z => reducedLongitudinalEigenvalue false z - reducedLongitudinalVelocityCoeff z,
    fun z => reducedLongitudinalEigenvalue true z - reducedLongitudinalVelocityCoeff z]

private theorem contDiffAt_longitudinalCoefficient (i : Fin 6) :
    ContDiffAt ℝ 2 (longitudinalCoefficient i) 0 := by
  have hV : ContDiffAt ℝ 2 reducedLongitudinalVelocityCoeff 0 :=
    (analyticAt_reducedPrincipal 2 0).contDiffAt
  have hG : ContDiffAt ℝ 2 reducedLongitudinalGradientCoeff 0 :=
    (analyticAt_reducedPrincipal 2 ((2 : Axis).succ)).contDiffAt
  have hF : ContDiffAt ℝ 2 (reducedLongitudinalEigenvalue false) 0 :=
    contDiffAt_reducedLongitudinalEigenvalue false 2
  have hT : ContDiffAt ℝ 2 (reducedLongitudinalEigenvalue true) 0 :=
    contDiffAt_reducedLongitudinalEigenvalue true 2
  fin_cases i
  · exact hV
  · exact hG
  · exact hF
  · exact hT
  · exact hF.sub hV
  · exact hT.sub hV

/-- One ball works for both eigenvalues, both left eigenrows, and the
first differential bounds for the divided longitudinal coefficients. -/
theorem exists_reducedLongitudinalCoefficient_prices :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ z : ReducedComponent → ℝ, ‖z‖ < δ →
      (1 / 2 : ℝ) ≤ reducedLongitudinalGradientCoeff z ∧
      (∀ σ, |reducedLongitudinalEigenvalue σ z| ≤ K ∧
        ‖fderiv ℝ (reducedLongitudinalEigenvalue σ) z‖ ≤ K) ∧
      (∀ σ, |reducedLongitudinalEigenvalue σ z - reducedLongitudinalVelocityCoeff z| ≤ K ∧
        ‖fderiv ℝ (fun y => reducedLongitudinalEigenvalue σ y - reducedLongitudinalVelocityCoeff y) z‖ ≤ K ∧
        ContDiffAt ℝ 2 (fun y => reducedLongitudinalEigenvalue σ y - reducedLongitudinalVelocityCoeff y) z) ∧
      ‖fderiv ℝ reducedLongitudinalVelocityCoeff z‖ ≤ K ∧
      ‖fderiv ℝ reducedLongitudinalGradientCoeff z‖ ≤ K ∧
      ContDiffAt ℝ 2 reducedLongitudinalVelocityCoeff z ∧
      ContDiffAt ℝ 2 reducedLongitudinalGradientCoeff z := by
  let F := longitudinalCoefficient
  let J (i : Fin 6) := |F i 0| + ‖fderiv ℝ (F i) 0‖ + 1
  let K := ∑ i, J i
  have hJ i : 0 ≤ J i := by dsimp [J]; positivity
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hJ i
  have hBound i : J i ≤ K := Finset.single_le_sum (fun j _ => hJ j) (Finset.mem_univ i)
  have hNear i : ∀ᶠ z : ReducedComponent → ℝ in 𝓝 0,
      ContDiffAt ℝ 2 (F i) z ∧ |F i z| ≤ K ∧ ‖fderiv ℝ (F i) z‖ ≤ K := by
    have h := contDiffAt_longitudinalCoefficient i
    have h₁ : |F i 0| < J i := by dsimp [J]; linarith [norm_nonneg (fderiv ℝ (F i) 0)]
    have h₂ : ‖fderiv ℝ (F i) 0‖ < J i := by dsimp [J]; linarith [abs_nonneg (F i 0)]
    have hc := ((h.fderiv_right (m := 1) (by decide)).continuousAt).norm
    filter_upwards [h.eventually (by decide), h.continuousAt.abs.eventually (gt_mem_nhds h₁),
      hc.eventually (gt_mem_nhds h₂)] with z hz hv hd
    exact ⟨hz,hv.le.trans (hBound i),hd.le.trans (hBound i)⟩
  have hAll := eventually_all.mpr hNear
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hAll.and eventually_reducedLongitudinalGradientCoeff_ge)
  refine ⟨δ,K,hδ,hK,fun z hz => ?_⟩
  obtain ⟨hCF,hGap⟩ := hBall (by simpa only [mem_ball,dist_zero_right] using hz)
  refine ⟨hGap,fun σ => ?_,fun σ => ?_,(hCF 0).2.2,(hCF 1).2.2,(hCF 0).1,(hCF 1).1⟩
  · cases σ
    · exact (hCF 2).2
    · exact (hCF 3).2
  · cases σ
    · exact ⟨(hCF 4).2.1,(hCF 4).2.2,(hCF 4).1⟩
    · exact ⟨(hCF 5).2.1,(hCF 5).2.2,(hCF 5).1⟩

/-- The moving left eigenrow costs only the velocity plus the physical
longitudinal configuration derivative, including its entrance tail. -/
theorem hasDerivWithinAt_reducedLongitudinalRowCoeff_le
    (σ : Bool) (z : ℝ → ReducedComponent → ℝ) (J : Set ℝ) (t : ℝ)
    (v G R : ReducedComponent → ℝ) {speed μ C K : ℝ}
    (_hμ : 0 ≤ μ) (_hC : 0 ≤ C) (hK : 0 ≤ K)
    (hz : HasDerivWithinAt z (v + speed • (G + R)) J t)
    (hV : ‖v‖ ≤ C * μ) (hG : ‖G‖ ≤ C * μ) (hR : ‖R‖ ≤ μ) (hSpeed : |speed| ≤ K)
    (hDiff : DifferentiableAt ℝ
      (fun q => reducedLongitudinalEigenvalue σ q - reducedLongitudinalVelocityCoeff q) (z t))
    (hBound : ‖fderiv ℝ
      (fun q => reducedLongitudinalEigenvalue σ q - reducedLongitudinalVelocityCoeff q) (z t)‖ ≤ K) :
    ∃ d, HasDerivWithinAt (fun τ => reducedLongitudinalEigenvalue σ (z τ) -
        reducedLongitudinalVelocityCoeff (z τ)) d J t ∧
      |d| ≤ K * (C + K * (C + 1)) * μ := by
  let F := fun q => reducedLongitudinalEigenvalue σ q - reducedLongitudinalVelocityCoeff q
  let d := fderiv ℝ F (z t) (v + speed • (G + R))
  refine ⟨d,hDiff.hasFDerivAt.comp_hasDerivWithinAt t hz,?_⟩
  rw [← Real.norm_eq_abs]
  have hStep : ‖v + speed • (G + R)‖ ≤ (C + K * (C + 1)) * μ := by
    calc
      _ ≤ ‖v‖ + |speed| * (‖G‖ + ‖R‖) := (norm_add_le _ _).trans
        (add_le_add le_rfl (by rw [norm_smul,Real.norm_eq_abs]; gcongr; exact norm_add_le _ _))
      _ ≤ C * μ + K * (C * μ + μ) :=
        add_le_add hV (mul_le_mul hSpeed (add_le_add hG hR) (by positivity) hK)
      _ = _ := by ring
  exact ((fderiv ℝ F (z t)).le_opNorm _).trans
    ((mul_le_mul hBound hStep (norm_nonneg _) hK).trans_eq (by ring))

end QG.Scalar.Geometry.AuxiliaryPrice
