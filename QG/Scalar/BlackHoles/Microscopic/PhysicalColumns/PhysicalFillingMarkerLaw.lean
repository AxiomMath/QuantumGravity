import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingTranslatedLaw
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingMaskMass
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerFamily

/-! Exact flat-marginal integration on the physical marker momentum law. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Laboratory QG.Scalar.Binding QG.Recognition QG.Spectral QG.Witness QG.Scalar.Records
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFillingMarkerLaw

open PhysicalFillingMomentumLaw (momentumLaw single_shell_integral momentumLaw_support
  momentumLaw_real_univ maskWeight maskWeight_continuous maskWeight_le_one cut_join_norm_sq
  cutRestore cutRestore_join_diag crossWeight crossWeight_borel crossWeight_support)
open PhysicalFillingCentreCut (cut unitMask unitMask_support)
open BandFockProduct (InRegion join)
open private split right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open QG.Scalar.Fields (sharpOffBand sharpOffBand_mem_of_wave)
open PhysicalLocalizedFillingPrice (momentumBudget)
open PhysicalCopyTrueMarker (dilation referenceRadius referenceScale)
open PhysicalFillingMaskMass (angular_plateau)

private theorem coefficient_spin_sum (c : Constants) {q : ℕ} (hq : 0 < q) (τ : ℝ)
    (k : Shell 3) :
    (∑ i, ‖FlatMarkerPhysical.coefficient c hq τ k i‖ ^ 2) =
      ‖FlatMarkerPhysical.coefficient c hq τ k (fun _ => sc)‖ ^ 2 := by
  classical
  rw [Finset.sum_eq_single (vacancyScalarSpin 3)]
  · rfl
  · intro i _ hi
    simp [FlatMarkerPhysical.coefficient, FlatMarkerPhysical.physical, vacancyScalarSector, hi]
  · simp

/-- For every bounded central test supported inside the quarter-width
cut, shifting the marker by any allowed filling momentum leaves its
integral unchanged, with the explicit physical Jacobian. -/
theorem locally_flat {c : Constants} {x : Realized c} {q : ℕ} (hq : 0 < q) (τ : ℝ)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    {T : x.H.E} (hT : x.F.wave 3 T =ᵐ[volume] FlatMarkerPhysical.coefficient c hq τ)
    (hOff : ∀ n, n ≠ 3 → x.F.wave n T =ᵐ[volume] 0)
    {g : Space3 → ℂ} (hg : IsBoundedBorel g)
    (hs : ∀ {z}, g z ≠ 0 → ‖z‖ ≤ momentumBudget q τ)
    {y : Space3} (hy : ‖y‖ ≤ momentumBudget q τ) :
    (∫ z, g (y + z) ∂momentumLaw T) =
      (↑(c.length ^ 3 / (dilation q ^ 3 * FlatMarkerEnvelope.envelopeMass (referenceRadius q τ))) : ℂ) *
        (∫ z : Space3, g (c.length • z)) := by
  let M (k : Shell 3) : ℝ := ‖FlatMarkerPhysical.coefficient c hq τ k (fun _ => sc)‖ ^ 2
  have hM : Integrable M := by
    refine (sectorMass_integrable (x.F.valid 3 T)).congr ?_
    filter_upwards [hT] with k hk
    rw [hk, coefficient_spin_sum]
  obtain ⟨hgm, C, hC⟩ := hg
  have hg' : IsBoundedBorel (fun z => g (y + z)) :=
    ⟨hgm.comp (by fun_prop), C, fun _ => hC _⟩
  rw [single_shell_integral hT hOff hg']
  simp_rw [coefficient_spin_sum]
  change (∫ k : Shell 3, g (y + Body.momentum c k) * (M k : ℂ)) = _
  let F (k : Shell 3) := g (y + Body.momentum c k) * (M k : ℂ)
  have hF : Integrable F := by
    have hMeas : AEStronglyMeasurable (fun k : Shell 3 => g (y + Body.momentum c k)) volume :=
      (hgm.comp (by unfold Body.momentum; fun_prop)).aestronglyMeasurable
    refine ((hM.abs.const_mul C).mono (hMeas.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hM.aestronglyMeasurable)) (ae_of_all _ fun k => ?_))
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right ((hC _).trans (le_abs_self C)) (abs_nonneg _)
  let D := oneDateMarkerChart
  have hD : MeasurePreserving D (volume : Measure (Shell 3))
      ((volume : Measure Space3).prod (volume : Measure MarkerRelative)) := oneDateMarkerChart_preserving
  have hK (z : Space3 × MarkerRelative) : Body.momentum c (D.symm z) = c.length • z.1 := by
    have h := congrArg Prod.fst (D.apply_symm_apply z)
    change (oneDateMarkerChart (D.symm z)).1 = z.1 at h
    rw [oneDateMarkerChart_apply] at h
    exact congrArg (c.length • ·) h
  have hTransport := (hD.symm D).integral_comp D.symm.measurableEmbedding F
  rw [← hTransport]
  change (∫ z, (F ∘ D.symm) z ∂_) = _
  rw [integral_prod _ ((hD.symm D).integrable_comp_of_integrable hF)]
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  let K := c.length ^ 3 / (dilation q ^ 3 * FlatMarkerEnvelope.envelopeMass (referenceRadius q τ))
  have hInner (a : Space3) :
      (∫ v : MarkerRelative, F (D.symm (a, v))) = g (y + c.length • a) * (K : ℂ) := by
    simp only [F, hK]
    rw [integral_const_mul, integral_complex_ofReal]
    by_cases hzero : g (y + c.length • a) = 0
    · simp [hzero]
    have hBound := hs hzero
    have hP : ‖c.length • a‖ ≤ 2 * momentumBudget q τ := by
      calc
        _ = ‖(y + c.length • a) - y‖ := by rw [add_comm, add_sub_cancel_right]
        _ ≤ ‖y + c.length • a‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have hNorm : ‖a‖ ≤ dilation q * referenceRadius q τ / (2 * c.length) := by
      rw [norm_smul, Real.norm_of_nonneg hc.le] at hP
      rw [le_div_iff₀ (by positivity)]
      dsimp [momentumBudget] at hP
      linarith
    rw [show (∫ v : MarkerRelative, M (D.symm (a, v))) = K from
      angular_plateau c hq τ hw a hNorm]
  change (∫ a : Space3, ∫ v : MarkerRelative, F (D.symm (a, v))) = _
  simp_rw [hInner]
  rw [integral_mul_const, mul_comm]
  congr 1
  have hy' (a : Space3) : y + c.length • a = c.length • (a + c.length⁻¹ • y) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_comm]
  simp_rw [hy']
  exact integral_add_right_eq_self (fun z : Space3 => g (c.length • z)) _

/-- The measured norm of the actual masked Fock product is exactly one
sixty-fourth of the filling norm squared. Both members use the original
translated Bose product with the same three-leg marker. -/
theorem normalized_join {c : Constants} {x : Realized c} {q : ℕ} (hq : 0 < q) (τ : ℝ)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    {V : Set Space3} (hV : MeasurableSet V) {f T : x.H.E}
    (hf : InRegion x Vᶜ f) (hTV : InRegion x V T)
    (hT : x.F.wave 3 T =ᵐ[volume] FlatMarkerPhysical.coefficient c hq τ)
    (hOff : ∀ n, n ≠ 3 → x.F.wave n T =ᵐ[volume] 0)
    (hF : QG.Canonical.BodyPlacement.Supported x f
      (fun _ k _ => ‖Body.momentum c k‖ ≤ momentumBudget q τ)) :
    ‖(8 : ℂ) • cut x (momentumBudget q τ) (join hV hf hTV)‖ = ‖f‖ := by
  let σ := momentumBudget q τ
  have hσ : 0 < σ := by
    have hd := PhysicalCopyTrueMarker.dilation_pos hq
    have hρ : 0 < referenceRadius q τ := by
      unfold referenceRadius referenceScale
      positivity
    exact div_pos (mul_pos hd hρ) (by norm_num)
  have hB : IsBoundedBorel (fun z => (maskWeight σ z : ℂ)) := by
    refine ⟨Complex.continuous_ofReal.measurable.comp (maskWeight_continuous σ).measurable,
      1, fun z => ?_⟩
    simpa only [Complex.norm_real] using maskWeight_le_one σ z
  have hS {z : Space3} (h : (maskWeight σ z : ℂ) ≠ 0) : ‖z‖ ≤ σ := by
    have hu : unitMask (σ⁻¹ • z) ≠ 0 := by
      intro hz
      exact h (by simp [maskWeight, hz])
    have hp := unitMask_support hu
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),
      ← div_eq_inv_mul, div_lt_iff₀ hσ, one_mul] at hp
    exact hp.le
  have hInner : ∀ᵐ y ∂momentumLaw f,
      ∫ z, maskWeight σ (y + z) ∂momentumLaw T = (1 / 64 : ℝ) := by
    filter_upwards [momentumLaw_support hF] with y hy
    have he := locally_flat hq τ hw hT hOff hB hS hy
    simp_rw [integral_complex_ofReal, ← Complex.ofReal_mul] at he
    rw [Complex.ofReal_inj, mul_comm] at he
    exact he.trans (PhysicalFillingMaskMass.quarter_mask_mass c hq τ)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_smul, mul_pow, cut_join_norm_sq hV hf hTV σ, integral_congr_ae hInner,
    integral_const, smul_eq_mul, momentumLaw_real_univ]
  norm_num
  ring

set_option maxHeartbeats 1000000 in
private def joinOn {c : Constants} {x : Realized c} {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℂ K] {V : Set Space3} (hV : MeasurableSet V)
    (A : K →L[ℂ] x.H.E) (hA : ∀ u, InRegion x Vᶜ (A u))
    {T : x.H.E} (hT : InRegion x V T) : K →L[ℂ] x.H.E :=
  (pairWith (split (x := x) hV) (right hV hT)).comp
    (A.codRestrict (sharpOffBand (housingSectors x) V)
      (fun u => sharpOffBand_mem_of_wave (housingSectors x) hV (hA u)))

/-- The normalized mask has the same translated Gram on the whole code.
Distinct code vectors therefore stay exactly orthogonal under independent
spatial translations on the original realized field. -/
theorem restored_join_pair {c : Constants} {x : Realized c} {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {q : ℕ}
    (hq : 0 < q) (τ : ℝ)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    {V : Set Space3} (hV : MeasurableSet V) {T : x.H.E} (hTV : InRegion x V T)
    (hT : x.F.wave 3 T =ᵐ[volume] FlatMarkerPhysical.coefficient c hq τ)
    (hOff : ∀ n, n ≠ 3 → x.F.wave n T =ᵐ[volume] 0)
    (A : K →L[ℂ] x.H.E) (hA : ∀ u, InRegion x Vᶜ (A u))
    (hF : ∀ u, QG.Canonical.BodyPlacement.Supported x (A u)
      (fun _ k _ => ‖Body.momentum c k‖ ≤ momentumBudget q τ))
    (X Y : Space3) (u v : K) :
    ⟪cutRestore (x := x) (momentumBudget q τ) X (join hV (hA u) hTV),
      cutRestore (x := x) (momentumBudget q τ) Y (join hV (hA v) hTV)⟫_ℂ =
      ((↑(c.length ^ 3 / (dilation q ^ 3 * FlatMarkerEnvelope.envelopeMass (referenceRadius q τ))) : ℂ) *
        (∫ z : Space3, crossWeight (momentumBudget q τ) X Y (c.length • z))) * ⟪A u, A v⟫_ℂ := by
  let σ := momentumBudget q τ
  have hσ : 0 < σ := by
    have hd := PhysicalCopyTrueMarker.dilation_pos hq
    have hρ : 0 < referenceRadius q τ := by
      unfold referenceRadius referenceScale
      positivity
    exact div_pos (mul_pos hd hρ) (by norm_num)
  let J := joinOn hV A hA hTV
  let P := (cutRestore (x := x) σ X).comp J
  let Q := (cutRestore (x := x) σ Y).comp J
  let g := crossWeight σ X Y
  let L : ℂ := (↑(c.length ^ 3 / (dilation q ^ 3 *
      FlatMarkerEnvelope.envelopeMass (referenceRadius q τ))) : ℂ) *
      (∫ z : Space3, g (c.length • z))
  let M := P.adjoint.comp Q
  let N := L • (A.adjoint.comp A)
  have hd (w : K) : ⟪w, M w⟫_ℂ = ⟪w, N w⟫_ℂ := by
    change ⟪w, P.adjoint (Q w)⟫_ℂ = ⟪w, L • A.adjoint (A w)⟫_ℂ
    rw [P.adjoint_inner_right, inner_smul_right, A.adjoint_inner_right]
    change ⟪cutRestore (x := x) σ X (join hV (hA w) hTV),
      cutRestore (x := x) σ Y (join hV (hA w) hTV)⟫_ℂ = _
    rw [cutRestore_join_diag hV (hA w) hTV]
    have hLocal : (fun p => ∫ a, g (p + a) ∂momentumLaw T) =ᵐ[momentumLaw (A w)] fun _ => L := by
      filter_upwards [momentumLaw_support (hF w)] with p hp
      exact locally_flat hq τ hw hT hOff (crossWeight_borel σ X Y)
        (fun {_} h => crossWeight_support hσ X Y h) hp
    rw [integral_congr_ae hLocal, integral_const, Complex.real_smul, momentumLaw_real_univ,
      inner_self_eq_norm_sq_to_K, mul_comm, Complex.ofReal_pow]
    rfl
  have hp : M = N := by
    ext w
    apply ext_inner_left ℂ
    intro z
    rw [polarPair z w (M z) (M w), polarPair z w (N z) (N w)]
    simp only [← map_smul, ← map_sub, ← map_add, hd]
  change ⟪P u, Q v⟫_ℂ = L * ⟪A u, A v⟫_ℂ
  calc
    _ = ⟪u, M v⟫_ℂ := (P.adjoint_inner_right u (Q v)).symm
    _ = _ := by
      rw [hp]
      change ⟪u, L • A.adjoint (A v)⟫_ℂ = _
      rw [inner_smul_right, A.adjoint_inner_right]

end QG.Scalar.Microscopic.PhysicalFillingMarkerLaw
