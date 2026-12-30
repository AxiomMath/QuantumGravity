import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointRotation
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointNumerator
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPotential

/-! Uniform bounds for the high-degree connection and potential on a joint chart. -/

noncomputable section

open Filter Matrix Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private SeedDiamondRawInputs.seedMaster_scaledPhysical_eq
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPhysical

set_option autoImplicit false

/-- The compact inverse-degree interval and a common neighborhood of the
central mark give one bound for both scaled coefficients. -/
theorem stationJointHigh (c : Constants) {s : ℝ}
    {Ω : Set ((Param × ℝ) × QuotientPoint)} (ho : IsOpen Ω)
    (h₀ : (((0,s),0),0,0) ∈ Ω)
    {k F U D f : (Param × ℝ) × QuotientPoint → ℝ}
    (hk : ContDiffOn ℝ ∞ k Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hU : ContDiffOn ℝ ∞ U Ω) (hD : ContDiffOn ℝ ∞ D Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hne : ∀ d ∈ Ω, k d ≠ 0)
    (he : D (((0,s),0),0,0) = k (((0,s),0),0,0)) :
    ∃ δ > (0:ℝ), ∃ C ≥ (1:ℝ),
      ∀ {x : Realized c} {e : Canonical.Background x} {z : Label} {τ b : ℝ}
        {χ : Test} {θ : Param} (P : SeedDiamondRawInputs e z τ b)
        (hχ : Completion χ) (hz : Seed c χ θ z) (a : ℝ), 6 ≤ a →
        ∀ (y : Param × ℝ) (p : QuotientPoint), p ∈ (P.realize hχ hz).patch →
        (y,p) ∈ ball (((0,s),0),0,0) δ →
        (∀ᶠ r in 𝓝 p, P.fields.k r = k (y,r) ∧ radialSliceDeriv P.fields.φ r = F (y,r) ∧
          angularSliceDeriv P.fields.φ r = U (y,r) ∧ P.fields.V r = r.2 * D (y,r)) →
        k (y,p) - D (y,p) = p.2^2 * f (y,p) →
        ‖seedMasterPolarConnection P a p‖ ≤ C/a ∧
          ‖seedMasterPolarPotential P a p + (a*P.fields.k p/p.2^2) • (1:Block2)‖ ≤ C := by
  let center : (Param × ℝ) × QuotientPoint := (((0,s),0),0,0)
  let J : Set ℝ := Icc 0 (1/6 : ℝ)
  obtain ⟨V, hV, hAxis, det, O, A, hDet, hO, hA, hDomain, hReadRotation⟩ :=
    stationJointRotation c ho hk hF hU hD
  obtain ⟨N, hN, hReadNumerator⟩ := stationJointNumerator c ho hk hF hU hD hf hne
  have hCore : J ×ˢ {center} ⊆ V := by
    rintro ⟨q,d⟩ ⟨hq,hd⟩
    have hdEq : d = center := mem_singleton_iff.mp hd
    subst d
    exact hAxis q hq center h₀ rfl (hne center h₀) he
  obtain ⟨S, T, _, hT, hJS, hCenter, hTube⟩ :=
    generalized_tube_lemma (isCompact_Icc : IsCompact J) isCompact_singleton hV hCore
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hT center (hCenter (mem_singleton center))
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let K := J ×ˢ closedBall center δ
  have hClosed : closedBall center δ ⊆ T := (closedBall_subset_ball (half_lt_self hε)).trans hBall
  have hKV : K ⊆ V := (prod_mono hJS hClosed).trans hTube
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let R (v : ℝ × (Param × ℝ) × QuotientPoint) := (det v)⁻¹ • ((O v)ᵀ * N v)
  have hR : ContDiffOn ℝ ∞ R V := by
    let tr : Block2 ≃L[ℝ] Block2 :=
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
    have hTr : ContDiffOn ℝ ∞ (fun v => (O v)ᵀ) V := tr.contDiff.comp_contDiffOn hO
    have hSub : V ⊆ Iio (1/2 : ℝ) ×ˢ Ω :=
      fun v hv => ⟨(hDomain v hv).1, (hDomain v hv).2.1⟩
    exact (hDet.inv fun v hv => (hDomain v hv).2.2).smul (hTr.mul (hN.mono hSub))
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hKV)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hR.continuousOn.mono hKV)
  let C := max 1 (max C₁ C₂)
  refine ⟨δ, hδ, C, le_max_left _ _, ?_⟩
  intro x e z τ b χ θ P hχ hz a ha y p hp hBallP hRead hFactor
  let q := a⁻¹
  have ha₀ : 0 < a := by linarith
  have hq : q ∈ J := by
    refine ⟨inv_nonneg.mpr ha₀.le, ?_⟩
    simpa only [one_div] using (inv_le_inv₀ ha₀ (show (0 : ℝ) < 6 by norm_num)).mpr ha
  have hInK : (q,y,p) ∈ K := ⟨hq, ball_subset_closedBall hBallP⟩
  have hIn := hKV hInK
  obtain ⟨hEqDet, hEqO, hEqA⟩ := hReadRotation P hχ hz a ha y p hp hIn hRead
  have hEqN := hReadNumerator P q y p (hDomain _ hIn).2.1
    (hRead.mono fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩)
  have hAt := hRead.self_of_nhds
  have hDetNZ : seedMasterScaledDet P (fun r => D (y,r)) (q,p) ≠ 0 := by
    rw [hEqDet]
    exact (hDomain _ hIn).2.2
  have hFactor' : P.fields.k p - D (y,p) = p.2^2 * f (y,p) := by
    rwa [hAt.1]
  have hEqR :
      seedMasterPolarPotential P a p + (a*P.fields.k p/p.2^2) • (1:Block2) = R (q,y,p) := by
    rw [SeedDiamondRawInputs.seedMaster_scaledPhysical_eq P hχ hz (fun r => D (y,r))
      (fun r => f (y,r)) (a := a) (by linarith) hp hAt.2.2.2 hFactor' hDetNZ, hEqDet, hEqO, hEqN]
  refine ⟨?_, ?_⟩
  · have hAC : ‖A (q,y,p)‖ ≤ C :=
      (hC₁ _ hInK).trans ((le_max_left C₁ C₂).trans (le_max_right 1 _))
    rw [hEqA, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha₀.le),
      div_eq_mul_inv, mul_comm C]
    exact mul_le_mul_of_nonneg_left hAC (inv_nonneg.mpr ha₀.le)
  · rw [hEqR]
    exact (hC₂ _ hInK).trans ((le_max_right C₁ C₂).trans (le_max_right 1 _))

end QG.Scalar.Measurements.Stations
