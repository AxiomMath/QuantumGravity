import QG.Scalar.Fields.Reconstruction.PositiveQuant
import QG.Scalar.Fields.Reconstruction.ReadingTransfer
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform transfer of the Fourier quantization to finite-rank classical symbols. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {n : ℕ}

private theorem positiveQuant_phase (w : Field x) {b : ℕ → Amp} (hb : XBasis b)
    {L : ℝ} (hL : 0 < L) (ξ : Fin n → ℝ) {v : x.H.E} {a δ : ℝ}
    (h : rms (w.Φ (responseProbe L (rankTest c b ξ))) v a δ) :
    ‖w.W (responseProbe L (rankTest c b ξ)) v - cis a • v‖ < δ := by
  obtain ⟨u, hu, herr⟩ := h
  have hvalid := line_valid (dilate_valid hL (rankTest_probe c hb ξ).1) L⁻¹
  change Amplitude (responseProbe L (rankTest c b ξ)) at hvalid
  have he := (w.physical _ hvalid).1 1 v
  simp only [one_smul] at he
  rw [he]
  exact (spectral_phase_error _ hu a).trans_lt herr

private theorem gaussianWeight_tendsto (k : ℝ) :
    Tendsto (fun L : ℝ => Real.exp (-k ^ 2 / (2 * L ^ 2))) atTop (𝓝 1) := by
  have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (-k ^ 2 / 2)
  have h' : Tendsto (fun L : ℝ => -k ^ 2 / (2 * L ^ 2)) atTop (𝓝 0) := by
    simp only [zero_pow two_ne_zero, mul_zero] at h
    refine h.congr fun L => ?_
    simp only [inv_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  simpa only [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp h'

private theorem phase_gaussian_bound (W : Unitary x.H x.H) (v : x.H.E) (a g : ℝ)
    (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1) :
    ‖(g : ℂ) • W v - cis a • v‖ ≤ ‖W v - cis a • v‖ + |g - 1| * ‖v‖ := by
  have he : (g : ℂ) • W v - cis a • v =
      (g : ℂ) • (W v - cis a • v) + ((g - 1 : ℝ) : ℂ) • (cis a • v) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, smul_sub, sub_smul, one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hg₀, Real.norm_eq_abs, show ‖cis a‖ = 1 from
      Complex.norm_exp_I_mul_ofReal _, one_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg (W v - cis a • v)) hg₁) le_rfl

/-- At fixed rank the exact positive quantization converges on a family of
marked vectors, uniformly over any index set with a common integrable Fourier
majorant and uniform position rms estimates at each fixed frequency. -/
theorem positiveQuant_uniform_of_rms {I : Type*} (w : Field x)
    {b : ℕ → Amp} (hb : XBasis b) (A : I → (Fin n → ℝ) → ℝ)
    (Q : ℝ → I → Op x.H) (v : ℝ → I → x.H.E) (u : I → Fin n → ℝ)
    (B : (Fin n → ℝ) → ℝ) (hB : Integrable B)
    (hmajor : ∀ p ξ, ‖fourierWeight (A p) ξ‖ ≤ B ξ)
    (hQ : ∀ᶠ L in atTop, ∀ p, PositiveQuant w b L (A p) (Q L p))
    (hv : ∀ᶠ L in atTop, ∀ p, ‖v L p‖ ≤ 1)
    (hrms : ∀ ξ : Fin n → ℝ, ∀ δ > 0, ∀ᶠ L in atTop, ∀ p,
      rms (w.Φ (responseProbe L (rankTest c b ξ))) (v L p) (∑ i, ξ i * u p i) δ) :
    ∀ ε > 0, ∀ᶠ L in atTop, ∀ p,
      ‖Q L p (v L p) - A p (u p) • v L p‖ < ε := by
  intro ε hε
  by_contra hbad
  simp only [eventually_atTop, not_exists, not_forall, not_lt] at hbad
  obtain ⟨L₀, h₀⟩ := eventually_atTop.mp (hQ.and hv)
  have hseq (j : ℕ) : ∃ L p, max (max L₀ 1) (j : ℝ) ≤ L ∧
      ε ≤ ‖Q L p (v L p) - A p (u p) • v L p‖ := by
    obtain ⟨L, hL, p, hp⟩ := hbad (max (max L₀ 1) (j : ℝ))
    exact ⟨L, p, hL, hp⟩
  choose L p hL hbad using hseq
  have hLtop : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun j => (le_max_right _ _).trans (hL j)) tendsto_natCast_atTop_atTop
  have hLpos (j : ℕ) : 0 < L j :=
    zero_lt_one.trans_le ((le_max_right L₀ 1).trans ((le_max_left _ _).trans (hL j)))
  have hQL (j : ℕ) := h₀ (L j) ((le_max_left L₀ 1).trans ((le_max_left _ _).trans (hL j)))
  let V (j : ℕ) := v (L j) (p j)
  let a (j : ℕ) (ξ : Fin n → ℝ) := ∑ i, ξ i * u (p j) i
  let W (j : ℕ) (ξ : Fin n → ℝ) := w.W (responseProbe (L j) (rankTest c b ξ))
  let g (j : ℕ) (ξ : Fin n → ℝ) := Real.exp (-normAmp (rankTest c b ξ) ^ 2 / (2 * L j ^ 2))
  let F (j : ℕ) (ξ : Fin n → ℝ) :=
    (fourierWeight (A (p j)) ξ * g j ξ) • W j ξ (V j)
  let K (j : ℕ) (ξ : Fin n → ℝ) :=
    (fourierWeight (A (p j)) ξ * cis (a j ξ)) • V j
  have hF (j : ℕ) : Integrable (F j) := ((hQL j).1 (p j)).2.2.2 (V j) |>.1
  have hK (j : ℕ) : Integrable (K j) := by
    have hA := (hQL j).1 (p j)
    have hcis : Continuous (fun ξ => cis (a j ξ)) := by unfold cis a; fun_prop
    exact (((fourierWeight_integrable hA.1 hA.2.1).mul_bdd hcis.aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun _ => (Complex.norm_exp_I_mul_ofReal _).le)).smul_const _)
  have hEq (j : ℕ) : Q (L j) (p j) (V j) - A (p j) (u (p j)) • V j =
      ∫ ξ, (F j ξ - K j ξ) := by
    have hA := (hQL j).1 (p j)
    rw [integral_sub (hF j) (hK j), (hA.2.2.2 (V j)).2]
    congr 1
    dsimp only [K]
    rw [integral_smul_const, fourierWeight_inversion hA.1 hA.2.1, Complex.coe_smul]
  have hg (j : ℕ) (ξ : Fin n → ℝ) : 0 ≤ g j ξ ∧ g j ξ ≤ 1 :=
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))⟩
  have hvj (j : ℕ) : ‖V j‖ ≤ 1 := (hQL j).2 (p j)
  have hmajor' (j : ℕ) (ξ : Fin n → ℝ) : ‖F j ξ - K j ξ‖ ≤ 2 * B ξ := by
    have hF' : ‖F j ξ‖ ≤ B ξ := by
      dsimp only [F]
      rw [norm_smul, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hg j ξ).1]
      exact (mul_le_of_le_one_right (by positivity) (hvj j)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hg j ξ).2).trans (hmajor (p j) ξ))
    have hK' : ‖K j ξ‖ ≤ B ξ := by
      dsimp only [K]
      rw [norm_smul, norm_mul, show ‖cis (a j ξ)‖ = 1 from
          Complex.norm_exp_I_mul_ofReal _, mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hvj j)).trans (hmajor (p j) ξ)
    simpa only [two_mul] using (norm_sub_le _ _).trans (add_le_add hF' hK')
  have hlim (ξ : Fin n → ℝ) : Tendsto (fun j => ‖F j ξ - K j ξ‖) atTop (𝓝 0) := by
    have hp : Tendsto (fun j => ‖W j ξ (V j) - cis (a j ξ) • V j‖) atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun z hz => Eventually.of_forall fun _ => hz.trans_le (norm_nonneg _),
        fun δ hδ => ?_⟩
      filter_upwards [hLtop.eventually (hrms ξ δ hδ)] with j hj
      exact positiveQuant_phase w hb (hLpos j) ξ (hj (p j))
    have hg' : Tendsto (fun j => |g j ξ - 1|) atTop (𝓝 0) := by
      have h := ((gaussianWeight_tendsto (normAmp (rankTest c b ξ))).comp hLtop).sub_const 1
      simpa only [Function.comp_def, sub_self, abs_zero] using h.abs
    have ht := (hp.add hg').const_mul (B ξ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => B ξ * (‖W j ξ (V j) - cis (a j ξ) • V j‖ + |g j ξ - 1|))
        atTop (𝓝 0) by simpa only [add_zero, mul_zero] using ht)
      (fun _ => norm_nonneg _) ?_
    intro j
    dsimp only [F, K]
    rw [mul_smul, mul_smul, ← smul_sub, norm_smul]
    exact (mul_le_mul_of_nonneg_left ((phase_gaussian_bound (W j ξ) (V j) (a j ξ)
      (g j ξ) (hg j ξ).1 (hg j ξ).2).trans
        (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (hvj j))))
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (hmajor (p j) ξ) (by positivity))
  have hconv := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun ξ => 2 * B ξ) (fun j => ((hF j).sub (hK j)).norm.aestronglyMeasurable)
    (hB.const_mul 2) (fun j => Eventually.of_forall (fun ξ =>
      by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hmajor' j ξ))
    (Eventually.of_forall hlim)
  rw [integral_zero] at hconv
  obtain ⟨j, hj⟩ := (hconv.eventually_lt_const hε).exists
  have hle : ‖Q (L j) (p j) (V j) - A (p j) (u (p j)) • V j‖ ≤
      ∫ ξ, ‖F j ξ - K j ξ‖ := by
    rw [hEq j]
    exact norm_integral_le_integral_norm _
  exact (not_lt_of_ge (hbad j)) (hle.trans_lt hj)

end QG.Scalar.Fields
