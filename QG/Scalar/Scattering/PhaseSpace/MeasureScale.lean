import QG.Scalar.Scattering.PhaseSpace.Conservation
import QG.Scalar.Scattering.PhaseSpace.Integrated
import QG.Scalar.Scattering.SoftLimits.Packets.Hard

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

theorem massShell_dilate {n : ℕ} (a : ℝ) (ha : 0 < a) (p : Shell n) :
    massShell (a • p) ↔ massShell p := by
  simp [massShell, Pi.smul_apply, ha.ne', total_smul a ha.le,
    invariantMass_smul a ha.le, mul_pos_iff_of_pos_left ha]

theorem onShell_dilate {n : ℕ} (a : ℝ) (ha : 0 < a) (p : Shell n) :
    onShell (a • p) = (a ^ n)⁻¹ * onShell p := by
  have hleg (q : Space3) : legMeasure (a • q) = a⁻¹ * legMeasure q := by
    simp only [legMeasure, norm_smul, Real.norm_of_nonneg ha.le]
    rw [show (2 * Real.pi) ^ 3 * 2 * (a * ‖q‖) = a * ((2 * Real.pi) ^ 3 * 2 * ‖q‖) by ring,
      mul_inv_rev, mul_comm]
  simp [onShell, Pi.smul_apply, hleg, Finset.prod_mul_distrib]

theorem deltaApprox_dilate (a : ℝ) (ha : 0 < a) (ε : ℝ) (p : Four) :
    deltaApprox ε (a • p) = (a ^ 4)⁻¹ * deltaApprox (ε / a) p := by
  have hdim : Module.finrank ℝ Four = 4 := by simp [Four, Module.finrank_prod]
  let : (volume : Measure Four).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)
  have hvol := Measure.addHaar_ball_mul_of_pos (volume : Measure Four) (0 : Four) ha (ε / a)
  rw [mul_div_cancel₀ _ ha.ne'] at hvol
  have hball : (volume : Measure Four).real (Metric.ball 0 ε) =
      a ^ 4 * (volume : Measure Four).real (Metric.ball 0 (ε / a)) := by
    simp only [measureReal_def, hvol, hdim, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
  have hlt : ‖a • p‖ < ε ↔ ‖p‖ < ε / a := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, mul_comm a]
    exact (lt_div_iff₀ ha).symm
  simp only [deltaApprox, hlt, hball]
  split <;> simp [mul_inv_rev, mul_comm]

theorem mismatch_dilate {r s : ℕ} (a : ℝ) (ha : 0 ≤ a) (z : Shell r × Shell s) :
    mismatch (a • z) = a • mismatch z := by
  simp only [mismatch, Prod.smul_fst, Prod.smul_snd, total_smul a ha, smul_sub]

theorem shellDensity_dilate {r s : ℕ} (a : ℝ) (ha : 0 < a) (z : Shell r × Shell s) :
    shellDensity (a • z) = (a ^ (r + s))⁻¹ * shellDensity z := by
  simp only [shellDensity, Prod.smul_fst, Prod.smul_snd, onShell_dilate a ha, pow_add, mul_inv_rev]
  ring

theorem tsupport_dilate_regular {r s : ℕ} {V : Type*} [Zero V]
    (f : Shell r × Shell s → V) (a : ℝ) (ha : 0 < a)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    ∀ z ∈ tsupport (fun z => f (a • z)), massShell z.1 ∧ massShell z.2 := by
  intro z hz
  have h := ht (a • z) (tsupport_comp_subset_preimage f (continuous_const_smul a) hz)
  exact ⟨(massShell_dilate a ha z.1).mp h.1, (massShell_dilate a ha z.2).mp h.2⟩

theorem conservation_dilate_real {r s : ℕ} {μ : Measure (Shell r × Shell s)}
    (hμ : Conservation μ) (a : ℝ) (ha : 0 < a)
    (f : Shell r × Shell s → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    (∫ z, f (a⁻¹ • z) ∂μ) = (a ^ (2 * (r + s)) / a ^ 4) * ∫ z, f z ∂μ := by
  let e : (Shell r × Shell s) ≃ₜ (Shell r × Shell s) :=
    Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
  let J := a ^ (2 * (r + s)) / a ^ 4
  let G (ε : ℝ) (z : Shell r × Shell s) := f z * shellDensity z * deltaApprox ε (mismatch z)
  let H (ε : ℝ) (z : Shell r × Shell s) :=
    f (a⁻¹ • z) * shellDensity z * deltaApprox ε (mismatch z)
  have hH : Tendsto (fun ε => ∫ z, H ε z) (𝓝[>] 0) (𝓝 (∫ z, f (a⁻¹ • z) ∂μ)) := by
    simpa only [H, shellDensity, mismatch, mul_assoc, Function.comp_apply, e,
      Homeomorph.smulOfNeZero_apply] using
      (hμ.2 (f ∘ e) (hc.comp e.continuous) (hs.comp_homeomorph e)
        (tsupport_dilate_regular f a⁻¹ (inv_pos.mpr ha) ht)).2
  have hG : Tendsto (fun ε => ∫ z, G ε z) (𝓝[>] 0) (𝓝 (∫ z, f z ∂μ)) := by
    simpa only [G, shellDensity, mismatch, mul_assoc] using (hμ.2 f hc hs ht).2
  let : (volume : Measure (Shell r × Shell s)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Shell r)) (volume : Measure (Shell s))
  have hdim (n : ℕ) : Module.finrank ℝ (Shell n) = 3 * n := by
    simp [Shell, Module.finrank_pi_fintype, Nat.mul_comm]
  have hdim_pair : Module.finrank ℝ (Shell r × Shell s) = 3 * (r + s) := by
    rw [Module.finrank_prod, hdim, hdim, Nat.mul_add]
  have hscale (ε : ℝ) : (∫ z, H ε z) = J * ∫ z, G (ε / a) z := by
    let g (z : Shell r × Shell s) := H ε (a • z)
    have hpull (z : Shell r × Shell s) : H ε z = g (a⁻¹ • z) := by
      simp only [g, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    have hg (z : Shell r × Shell s) : g z =
        ((a ^ (r + s))⁻¹ * (a ^ 4)⁻¹) * G (ε / a) z := by
      simp only [g, H, G, smul_smul, inv_mul_cancel₀ ha.ne', one_smul,
        shellDensity_dilate a ha, mismatch_dilate a ha.le, deltaApprox_dilate a ha]
      ring
    simp_rw [hpull, Measure.integral_comp_inv_smul_of_nonneg volume g ha.le, hdim_pair, hg,
      integral_const_mul, smul_eq_mul, ← mul_assoc]
    congr 1
    have hadd : 3 * (r + s) = 2 * (r + s) + (r + s) := by omega
    rw [hadd, pow_add]
    dsimp only [J]
    field_simp [ha.ne']
  have hε : Tendsto (fun ε : ℝ => ε / a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_div] using h0.div_const a
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε
      exact div_pos hε ha
  exact tendsto_nhds_unique hH (((hG.comp hε).const_mul J).congr'
    (Eventually.of_forall fun ε => (hscale ε).symm))

theorem conservation_dilate {r s : ℕ} {μ : Measure (Shell r × Shell s)}
    (hμ : Conservation μ) (a : ℝ) (ha : 0 < a) (f : Shell r × Shell s → ℂ)
    (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    (∫ z, f (a⁻¹ • z) ∂μ) = (a ^ (2 * (r + s)) / a ^ 4 : ℝ) • ∫ z, f z ∂μ := by
  let e : (Shell r × Shell s) ≃ₜ (Shell r × Shell s) :=
    Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
  have hf := conservation_complex hμ f hc hs ht
  have hfe : Integrable (fun z => f (a⁻¹ • z)) μ :=
    conservation_complex hμ (f ∘ e) (hc.comp e.continuous) (hs.comp_homeomorph e)
      (tsupport_dilate_regular f a⁻¹ (inv_pos.mpr ha) ht)
  have hcomponent (c : ℂ → ℝ) (hc' : Continuous c) (hc₀ : c 0 = 0) :
      (∫ z, c (f (a⁻¹ • z)) ∂μ) =
        (a ^ (2 * (r + s)) / a ^ 4) * ∫ z, c (f z) ∂μ :=
    conservation_dilate_real hμ a ha (c ∘ f) (hc'.comp hc) (hs.comp_left hc₀)
      (fun z hz => ht z (tsupport_comp_subset hc₀ f hz))
  refine Complex.ext ?_ ?_
  · rw [Complex.smul_re]
    exact (integral_re hfe).symm.trans
      ((hcomponent Complex.re Complex.continuous_re Complex.zero_re).trans
        (congrArg ((a ^ (2 * (r + s)) / a ^ 4) * ·) (integral_re hf)))
  · rw [Complex.smul_im]
    exact (integral_im hfe).symm.trans
      ((hcomponent Complex.im Complex.continuous_im Complex.zero_im).trans
        (congrArg ((a ^ (2 * (r + s)) / a ^ 4) * ·) (integral_im hf)))

end QG.Scalar.Scattering
