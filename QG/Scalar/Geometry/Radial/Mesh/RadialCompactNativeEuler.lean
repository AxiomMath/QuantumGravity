import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler

/-! Compact-date Fourier representation of the physical native scalar orbit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (active r units)
open private sliceProfile physicalEnergy physicalEnergy_eq physicalEnergy_continuousOn
  flux flux_on_ray flux_norm_le native_normalization from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private physicalForward from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private angularUnit angularUnit_pos angularFactor from QG.Scalar.Geometry.Dirichlet.Plancherel
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem compactPhysicalEnergyEuler (A : Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ (v : Space3), ‖v‖ = 1 → ∀ u > (0 : ℝ),
      ‖physicalEnergy (A.y t) (u • v)‖ ≤ C ∧
      ∃ d, HasDerivAt (fun q : ℝ => physicalEnergy (A.y t) (q • v)) d u ∧
        ‖u • d‖ ≤ C := by
  obtain ⟨B, hB, hF⟩ := continuation_compact_slice_fourier_euler_bound A hK
  let c := angularFactor⁻¹ * (angularUnit ^ 3)⁻¹
  let K := ‖c‖ * B
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) hB
  refine ⟨‖Complex.I / (Real.sqrt 2 : ℂ)‖ * (K + ∑ _ : Axis, K), by positivity,
    fun t ht v hv u hu => ?_⟩
  have hL : 0 < angularUnit⁻¹ := inv_pos.mpr angularUnit_pos
  have hFu (k : Option Axis) :
      ‖physicalForward (sliceProfile (A.y t) k) (u • v)‖ ≤ K ∧
      ∃ d, HasDerivAt (fun q : ℝ => physicalForward (sliceProfile (A.y t) k) (q • v)) d u ∧
        ‖u • d‖ ≤ K := by
    have h := hF t ht k v hv (angularUnit⁻¹ * u) (mul_pos hL hu)
    dsimp only at h
    obtain ⟨hb, d, hd, hdb⟩ := h
    refine ⟨?_, c • (angularUnit⁻¹ • d), ?_, ?_⟩
    · rw [physicalForward, norm_smul, smul_smul]
      exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    · have hLine : HasDerivAt (fun q : ℝ => angularUnit⁻¹ * q) angularUnit⁻¹ u := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul angularUnit⁻¹
      have h := hd.scomp u hLine
      simpa only [physicalForward, smul_smul, Function.comp_def, Pi.smul_def, c] using h.const_smul c
    · rw [smul_comm u c (angularUnit⁻¹ • d), smul_smul u angularUnit⁻¹, mul_comm u, norm_smul]
      exact mul_le_mul_of_nonneg_left hdb (norm_nonneg _)
  have hMu := (hFu none).1
  obtain ⟨d₀, hd₀, hd₀b⟩ := (hFu none).2
  choose d hd hdb using fun i : Axis => (hFu (some i)).2
  let H (q : ℝ) := physicalForward (sliceProfile (A.y t) none) (q • v) -
    ∑ i : Axis, (flux i v : ℂ) * physicalForward (sliceProfile (A.y t) (some i)) (q • v)
  have hH := hd₀.sub (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hd i).const_mul (flux i v : ℂ)))
  have hEq : (fun q : ℝ => (Complex.I / (Real.sqrt 2 : ℂ)) * H q) =ᶠ[𝓝 u]
      (fun q => physicalEnergy (A.y t) (q • v)) := by
    filter_upwards [Ioi_mem_nhds hu] with q hq
    simp only [physicalEnergy, H, flux_on_ray _ v hq]
  refine ⟨?_, _, (hH.const_mul _).congr_of_eventuallyEq hEq.symm, ?_⟩
  · have hvu := hEq.eq_of_nhds
    rw [← hvu, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hMu ?_)) (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (flux_norm_le i hv)).trans (hFu (some i)).1
  · rw [← mul_smul_comm, norm_mul, smul_sub, Finset.smul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hd₀b ?_)) (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_smul_comm, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (flux_norm_le i hv)).trans (hdb i)

private theorem native_normalization (R : ℝ) (j : ℕ) (y : Amp) (k : Space3)
    (hL : 0 < R / r j) (hk : 0 < ‖k‖) :
    native R j y k sc =
      ((R / r j) ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • y ((R / r j) • k) sc := by
  let L := R / r j
  change L • ((L ^ (3 / 2 : ℝ) : ℝ) •
    (Real.sqrt (units.hbar * ‖L • k‖))⁻¹ • y (L • k) sc) = _
  rw [norm_smul, Real.norm_of_nonneg hL.le, smul_smul, smul_smul]
  congr 1
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL, Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul units.quantum.le, Real.sqrt_mul hL.le]
  field_simp [(Real.sqrt_pos.mpr hL).ne', (Real.sqrt_pos.mpr hk).ne',
    (Real.sqrt_pos.mpr units.quantum).ne']
  ring

/-- One native Fourier profile bound and Euler bound for every date on the compact physical continuation. -/
theorem continuation_compact_native_radial_euler (A : Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ F : ℝ → ℂ,
      (∀ u > 0, ContDiffAt ℝ 1 F u ∧ ‖F u‖ ≤ C ∧ ‖u • deriv F u‖ ≤ C) ∧
      ∀ R j, active R j →
        ∀ᵐ k ∂(volume : Measure Space3),
          native R j (A.y t) k sc =
            ((R / r j) ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) •
              F ((R / r j) * ‖k‖) := by
  obtain ⟨C, hC, hEuler⟩ := compactPhysicalEnergyEuler A hK
  refine ⟨C, hC, fun t ht => ?_⟩
  let E := physicalEnergy (A.y t)
  let v := axis (0 : Axis)
  let F (u : ℝ) := E (u • v)
  have hv : ‖v‖ = 1 := by simp [v, axis, EuclideanSpace.single, PiLp.norm_single]
  obtain ⟨w, _, _, hrad, hws, hwae⟩ := continuation_scalar_fourier_representative A t
  let W (k : Space3) := Real.sqrt (units.hbar * ‖k‖) • w k sc
  have hAE : E =ᵐ[volume] W := by
    filter_upwards [physicalEnergy_eq A t, hwae, Measure.ae_ne volume (0 : Space3)] with k hk hw hn
    have hs : Real.sqrt (units.hbar * ‖k‖) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hn))).ne'
    change physicalEnergy (A.y t) k = Real.sqrt (units.hbar * ‖k‖) • w k sc
    rw [hk]
    rw [hw]
    change _ = Real.sqrt (units.hbar * ‖k‖) •
      (Real.sqrt (units.hbar * ‖k‖))⁻¹ • A.y t k sc
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hW (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ 1 W k := by
    have hn : ContDiffAt ℝ 1 (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
    have hp := (contDiffAt_const (c := units.hbar)).mul hn
    exact (hp.sqrt (mul_pos units.quantum (norm_pos_iff.mpr hk)).ne').smul (hws k hk 1)
  have hEq : EqOn E W ({0}ᶜ : Set Space3) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hAE) isClosed_singleton.isOpen_compl
      (physicalEnergy_continuousOn A t)
      (fun k hk => (hW k hk).continuousAt.continuousWithinAt)
  have hRad (k : Space3) (hk : k ≠ 0) : E k = F ‖k‖ := by
    have hvk : ‖‖k‖ • v‖ = ‖k‖ := by simp only [norm_smul, Real.norm_of_nonneg (norm_nonneg k), hv, mul_one]
    have hvk' : ‖k‖ • v ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [hvk]
      exact norm_ne_zero_iff.mpr hk
    change E k = E (‖k‖ • v)
    rw [hEq (show k ∈ ({0}ᶜ : Set Space3) from hk),
      hEq (show ‖k‖ • v ∈ ({0}ᶜ : Set Space3) from hvk')]
    simp only [W, hvk, hrad _ _ hvk.symm]
  refine ⟨F, ?_, fun R j hR => ?_⟩
  · intro u hu
    obtain ⟨hb, d, hd, hdb⟩ := hEuler t ht v hv u hu
    have hNonzero (s : ℝ) (hs : 0 < s) : s • v ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hs.le]
      exact hs.ne'
    have he : (fun q : ℝ => W (q • v)) =ᶠ[𝓝 u] F := by
      filter_upwards [Ioi_mem_nhds hu] with q hq using
        (hEq (show q • v ∈ ({0}ᶜ : Set Space3) from hNonzero q hq)).symm
    refine ⟨?_, hb, hd.deriv.symm ▸ hdb⟩
    have hRay : ContDiffAt ℝ 1 (fun q : ℝ => q • v) u := by fun_prop
    have hWV : ContDiffAt ℝ 1 (fun q : ℝ => W (q • v)) u := by
      have hComp := (hW (u • v) (hNonzero u hu)).comp u hRay
      simpa only [Function.comp_def] using hComp
    exact hWV.congr_of_eventuallyEq he.symm
  · let L := R / r j
    have hL : 0 < L := lt_of_lt_of_le (by norm_num) (active_ratio R j hR).1
    have hQ := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne'
    filter_upwards [hQ.ae (physicalEnergy_eq A t), Measure.ae_ne volume (0 : Space3)] with k he hk
    have hn := norm_pos_iff.mpr hk
    have hLk : L • k ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_smul, Real.norm_of_nonneg hL.le]
      exact (mul_pos hL hn).ne'
    rw [native_normalization R j _ k hL hn, ← he]
    change (L ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • E (L • k) = _
    rw [hRad _ hLk, norm_smul, Real.norm_of_nonneg hL.le]

end QG.Scalar.Geometry
