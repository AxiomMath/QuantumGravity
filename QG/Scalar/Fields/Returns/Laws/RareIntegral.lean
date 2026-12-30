import QG.Scalar.Fields.Returns.Laws.RareSymbol
import QG.Boson.Labels.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Prod

/-! Weighted integrability of the unfiltered tensor--scalar charge term. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel

private theorem scalar_amplitude_measurable (h : ℝ) (z : Label) :
    Measurable (fun l : Space3 => amplitude h z l sc) := by
  have ht (f : Test) : Measurable (transform f) := by
    rw [← funext (Boson.Labels.transformSchwartz_apply f)]
    exact (Boson.Labels.transformSchwartz f).continuous.measurable
  simp only [amplitude, fourierSlice, sc, Sum.elim_inr]
  fun_prop

theorem openLeg_measurable (c : Constants) (d : History) (neg : Bool) :
    Measurable (fun x : Space3 × ℝ => openLeg c d x.1 x.2 neg) := by
  have h (s : History) : Measurable (fun x : Space3 × ℝ =>
      (s.map fun b => cis (-b.2 * x.2) *
        (if neg then conj (amplitude c.hbar b.1 (-x.1) sc) else amplitude c.hbar b.1 x.1 sc)).sum) := by
    induction s with
    | nil => exact measurable_const
    | cons a s ih =>
      simp only [List.map_cons, List.sum_cons]
      apply Measurable.add _ ih
      have hphase : Measurable (fun x : Space3 × ℝ => cis (-a.2 * x.2)) := by
        unfold cis
        fun_prop
      apply hphase.mul
      have ha := scalar_amplitude_measurable c.hbar a.1
      cases neg
      · exact ha.comp measurable_fst
      · exact Complex.continuous_conj.measurable.comp (ha.comp measurable_fst.neg)
  exact h (dated d)

theorem tt_component_measurable (i j : Axis) : Measurable (fun z : Space3 × Space3 =>
    TTproject z.1 (Matrix.of fun a b => (z.1 + z.2) a * (z.1 + z.2) b) i j) := by
  have hc (a : Axis) : Measurable (fun x : Space3 => x a) :=
    (PiLp.continuous_apply 2 _ a).measurable
  have hP (a b : Axis) : Measurable (fun k : Space3 => Project k a b) := by
    simp only [Project, Matrix.of_apply]
    fun_prop
  simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop

theorem rarePair_measurable (c : Constants) (d : History) (i j : Axis) :
    Measurable (fun z : Space3 × Space3 => rarePair c d z i j) := by
  have hl : Measurable (fun z : Space3 × Space3 => z.1 + z.2) := measurable_fst.add measurable_snd
  have h₁ : Measurable (fun z : Space3 × Space3 => ‖z.1‖) := measurable_fst.norm
  have h₂ : Measurable (fun z : Space3 × Space3 => ‖z.2‖) := measurable_snd.norm
  have hm : Measurable (fun z : Space3 × Space3 => (z.1 + z.2, ‖z.1‖ + ‖z.2‖)) :=
    hl.prodMk (h₁.add h₂)
  have ho (neg : Bool) : Measurable (fun z : Space3 × Space3 =>
      openLeg c d (z.1 + z.2) (‖z.1‖ + ‖z.2‖) neg) := by
    have h := (openLeg_measurable c d neg).comp hm
    simpa only [Function.comp_def] using h
  let Q (z : Space3 × Space3) :=
    TTproject z.1 (Matrix.of fun a b => (z.1 + z.2) a * (z.1 + z.2) b) i j
  have hQ : Measurable Q := tt_component_measurable i j
  have hpref : Measurable (fun z : Space3 × Space3 =>
      (-c.kappa * Real.sqrt c.hbar * Q z /
        (2 ^ (3/2 : ℝ) * (2 * Real.pi) ^ (3/2 : ℝ) * Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖z.1 + z.2‖)) : ℝ)) :=
    (measurable_const.mul hQ).div
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp ((h₁.mul h₂).mul hl.norm)))
  have hplus : Measurable (fun z : Space3 × Space3 => ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((h₁.add h₂).add hl.norm)
  have hminus : Measurable (fun z : Space3 × Space3 => ((‖z.1‖ + ‖z.2‖ - ‖z.1 + z.2‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((h₁.add h₂).sub hl.norm)
  have h := (Complex.continuous_ofReal.measurable.comp hpref).mul
    (((ho false).div hminus).add ((ho true).div hplus))
  simpa only [rarePair, Q, Function.comp_def, Pi.mul_def, Pi.add_def, Pi.div_def] using h

private theorem norm_pairWeight (c : Constants) {j : ℝ} (hj : 0 ≤ j)
    {a : Four → ℂ} (ha : BorelWeight j a) (k p : Space3) :
    ‖a (quantum c k + quantum c p)‖ ≤
      (1 + c.hbar) ^ j * (1 + (‖k‖ + ‖p‖)) ^ j := by
  have hc : 0 < c.hbar := c.quantum
  have hcone : quantum c k + quantum c p ∈ cone := by
    change ‖c.hbar • k + c.hbar • p‖ ≤ c.hbar * ‖k‖ + c.hbar * ‖p‖
    simpa only [norm_smul, Real.norm_of_nonneg hc.le] using norm_add_le (c.hbar • k) (c.hbar • p)
  have hE : (quantum c k + quantum c p).1 = c.hbar * (‖k‖ + ‖p‖) := by
    simp only [quantum, nullVec, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_add]
  apply (ha.2 _ hcone).trans
  rw [hE, ← Real.mul_rpow (by positivity : 0 ≤ 1 + c.hbar) (by positivity : 0 ≤ 1 + (‖k‖ + ‖p‖))]
  apply Real.rpow_le_rpow (by positivity) _ hj
  nlinarith [norm_nonneg k, norm_nonneg p]

private def localPole (L : ℝ) (k : Space3) : ℝ :=
  (Metric.ball (0 : Space3) L).indicator (fun k : Space3 => (‖k‖ ^ 2)⁻¹) k

private theorem localPole_integrable (L : ℝ) : Integrable (localPole L) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by norm_num [Space3])
    (by norm_num [Space3]) _ (by fun_prop)
  exact Eventually.of_forall fun k => by
    simp [Real.rpow_neg (norm_nonneg k), Real.norm_of_nonneg (by positivity : 0 ≤ (‖k‖ ^ 2)⁻¹)]

private theorem localPole_nonneg (L : ℝ) (k : Space3) : 0 ≤ localPole L k := by
  exact indicator_nonneg (fun _ _ => by positivity) _

private theorem inv_mul_bound (u v : ℝ) : (u * v)⁻¹ ≤ (u ^ 2)⁻¹ + (v ^ 2)⁻¹ := by
  rw [mul_inv_rev, ← inv_pow, ← inv_pow]
  nlinarith [sq_nonneg (u⁻¹ - v⁻¹), sq_nonneg u⁻¹, sq_nonneg v⁻¹]

private theorem pair_kernel_majorant {R j : ℝ} (hR : 0 < R) (hj : j < 1)
    (k p : Space3) (h : ‖k + p‖ ≤ R) :
    (‖k‖ * ‖p‖)⁻¹ * (1 + (‖k‖ + ‖p‖)) ^ (j - 2) ≤
      localPole (3 * R + 2) k + localPole (3 * R + 2) p + 8 * (1 + ‖k‖) ^ (j - 4) := by
  have h₁ : 0 < 1 + ‖k‖ := by positivity
  have h₂ : 0 < 1 + (‖k‖ + ‖p‖) := by positivity
  have hj₀ : j - 2 ≤ 0 := by linarith
  have hrpow₀ : 0 ≤ (1 + (‖k‖ + ‖p‖)) ^ (j - 2) := by positivity
  have htail : 0 ≤ 8 * (1 + ‖k‖) ^ (j - 4) := by positivity
  by_cases hk : ‖k‖ ≤ 2 * R + 1
  · have hp : ‖p‖ ≤ ‖k‖ + R := by
      have he : p = (k + p) - k := by abel
      nth_rw 1 [he]
      exact (norm_sub_le _ _).trans (by linarith)
    have hkball : k ∈ Metric.ball (0 : Space3) (3 * R + 2) := by
      rw [mem_ball, dist_zero_right]
      linarith
    have hpball : p ∈ Metric.ball (0 : Space3) (3 * R + 2) := by
      rw [mem_ball, dist_zero_right]
      linarith
    have hdecay : (1 + (‖k‖ + ‖p‖)) ^ (j - 2) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1 : ℝ))
        (le_add_of_nonneg_right (by positivity : 0 ≤ ‖k‖ + ‖p‖)) hj₀
    calc
      _ ≤ (‖k‖ * ‖p‖)⁻¹ := mul_le_of_le_one_right (by positivity) hdecay
      _ ≤ (‖k‖ ^ 2)⁻¹ + (‖p‖ ^ 2)⁻¹ := inv_mul_bound _ _
      _ ≤ _ := by rw [localPole, localPole, indicator_of_mem hkball, indicator_of_mem hpball]; linarith
  · have hp₀ : ‖k‖ ≤ ‖p‖ + R := by
      have he : k = (k + p) - p := by abel
      nth_rw 1 [he]
      exact (norm_sub_le _ _).trans (by linarith)
    have hkpos : 0 < ‖k‖ := by linarith
    have hppos : 0 < ‖p‖ := by linarith
    have hk₁ : 1 + ‖k‖ ≤ 2 * ‖k‖ := by linarith
    have hp₁ : 1 + ‖k‖ ≤ 4 * ‖p‖ := by linarith
    have hinv : (‖k‖ * ‖p‖)⁻¹ ≤ 8 / (1 + ‖k‖) ^ 2 := by
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hk₁ hp₁ (by positivity) (by positivity)]
    have hrpow : (1 + (‖k‖ + ‖p‖)) ^ (j - 2) ≤ (1 + ‖k‖) ^ (j - 2) :=
      Real.rpow_le_rpow_of_nonpos h₁ (by linarith [norm_nonneg p]) hj₀
    calc
      _ ≤ (8 / (1 + ‖k‖) ^ 2) * (1 + ‖k‖) ^ (j - 2) :=
        mul_le_mul hinv hrpow hrpow₀ (by positivity)
      _ = 8 * (1 + ‖k‖) ^ (j - 4) := by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_two, ← Real.rpow_neg h₁.le,
          ← Real.rpow_add h₁ (-(2 : ℝ)) (j - 2)]
        congr 2
        ring
      _ ≤ _ := le_add_of_nonneg_left (add_nonneg (localPole_nonneg _ _) (localPole_nonneg _ _))

/-- A measurable amplitude with the rare-pair annular envelope has an
integrable square against every Borel weight of order `0 ≤ j < 1`. -/
theorem weighted_integrable_of_pair_envelope (c : Constants) {j r R M : ℝ}
    (hj : j ∈ Set.Ico (0 : ℝ) 1) {a : Four → ℂ} (ha : BorelWeight j a)
    {f : Space3 × Space3 → ℂ} (hf : Measurable f) (hr : 0 < r) (hR : r < R)
    (henv : ∀ᵐ l : Space3 ∂volume, ∀ k : Space3,
      let p := l - k
      let A := ‖k‖ + ‖p‖
      ‖f (k, p)‖ ≤ if ‖l‖ ∈ Set.Icc r R then M / (Real.sqrt (‖k‖ * ‖p‖) * (1 + A)) else 0) :
    Integrable (fun z : Space3 × Space3 =>
      a (quantum c z.1 + quantum c z.2) * (↑(‖f z‖ ^ 2) : ℂ)) := by
  let μ : Measure Space3 := volume
  let ν := μ.prod μ
  let pole := localPole (3 * R + 2)
  let tail (k : Space3) : ℝ := 8 * (1 + ‖k‖) ^ (j - 4)
  let I := (Metric.ball (0 : Space3) (R + 1)).indicator (fun _ : Space3 => (1 : ℝ))
  let C := (1 + c.hbar) ^ j * M ^ 2
  let g (z : Space3 × Space3) : ℝ :=
    (pole z.1 + tail z.1) * I (z.1 + z.2) + pole z.2 * I (z.1 + z.2)
  have hR₀ := hr.trans hR
  have hc : 0 < c.hbar := c.quantum
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs₁ : MeasurePreserving (fun z : Space3 × Space3 => (z.1, z.1 + z.2)) ν ν := by
    simpa only [add_comm] using (measurePreserving_prod_add_right μ μ)
  have hs₂ : MeasurePreserving (fun z : Space3 × Space3 => (z.2, z.1 + z.2)) ν ν :=
    measurePreserving_prod_add_swap_right μ μ
  have hsum : Measure.QuasiMeasurePreserving (fun z : Space3 × Space3 => z.1 + z.2) ν μ :=
    Measure.quasiMeasurePreserving_snd.comp hs₁.quasiMeasurePreserving
  have hI : Integrable I μ := by
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    exact integrableOn_const measure_ball_lt_top.ne
  have hpole : Integrable pole μ := localPole_integrable _
  have htail : Integrable tail μ := by
    have ht := integrable_one_add_norm (μ := μ) (r := 4 - j)
      (by simpa only [Space3, finrank_euclideanSpace_fin, Nat.cast_ofNat, lt_sub_iff_add_lt] using
        (show (3 : ℝ) + j < 4 by linarith [hj.2]))
    simpa only [tail, neg_sub] using ht.const_mul 8
  have hg : Integrable g ν := by
    have h₁ := (hpole.add htail).mul_prod hI
    have h₂ := hpole.mul_prod hI
    change Integrable _ ν at h₁ h₂
    rw [← hs₁.map_eq] at h₁
    rw [← hs₂.map_eq] at h₂
    exact (h₁.comp_measurable hs₁.measurable).add (h₂.comp_measurable hs₂.measurable)
  have hI₀ (x : Space3) : 0 ≤ I x := indicator_nonneg (fun _ _ => zero_le_one) _
  have hg₀ (z : Space3 × Space3) : 0 ≤ g z := by
    have hp (k : Space3) : 0 ≤ pole k := localPole_nonneg _ _
    have ht (k : Space3) : 0 ≤ tail k := by dsimp [tail]; positivity
    dsimp only [g]
    exact add_nonneg (mul_nonneg (add_nonneg (hp _) (ht _)) (hI₀ _)) (mul_nonneg (hp _) (hI₀ _))
  have hquantum : Continuous (quantum c) := by unfold quantum nullVec; fun_prop
  have harg : Measurable (fun z : Space3 × Space3 => a (quantum c z.1 + quantum c z.2)) :=
    ha.1.comp ((hquantum.measurable.comp measurable_fst).add (hquantum.measurable.comp measurable_snd))
  apply (hg.const_mul C).mono'
    (harg.mul (Complex.continuous_ofReal.measurable.comp
      (hf.norm.pow_const 2))).aestronglyMeasurable
  filter_upwards [hsum.ae henv] with z hz
  change ‖a (quantum c z.1 + quantum c z.2) * (↑(‖f z‖ ^ 2) : ℂ)‖ ≤ C * g z
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hsub : z.1 + z.2 - z.1 = z.2 := by abel
  specialize hz z.1
  dsimp only at hz
  rw [hsub] at hz
  let A := ‖z.1‖ + ‖z.2‖
  by_cases hann : ‖z.1 + z.2‖ ∈ Set.Icc r R
  · rw [ite_eq_left hann] at hz
    have hA : 0 ≤ 1 + A := by dsimp [A]; positivity
    have hApos : 0 < 1 + A := by dsimp [A]; positivity
    have hsq : ‖f z‖ ^ 2 ≤ M ^ 2 / ((‖z.1‖ * ‖z.2‖) * (1 + A) ^ 2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) hz 2
      simpa only [A, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hh
    have hb : I (z.1 + z.2) = 1 := by
      apply indicator_of_mem
      rw [mem_ball, dist_zero_right]
      linarith [hann.2]
    calc
      _ ≤ ((1 + c.hbar) ^ j * (1 + A) ^ j) * (M ^ 2 / ((‖z.1‖ * ‖z.2‖) * (1 + A) ^ 2)) :=
        mul_le_mul (norm_pairWeight c hj.1 ha z.1 z.2) hsq (sq_nonneg _) (by positivity)
      _ = C * ((‖z.1‖ * ‖z.2‖)⁻¹ * ((1 + A) ^ j * ((1 + A) ^ 2)⁻¹)) := by
        simp only [C, div_eq_mul_inv, mul_inv_rev]
        ring
      _ = C * ((‖z.1‖ * ‖z.2‖)⁻¹ * (1 + A) ^ (j - 2)) := by
        rw [← Real.rpow_two (1 + A), ← Real.rpow_neg hA, ← Real.rpow_add hApos, sub_eq_add_neg]
      _ ≤ C * (pole z.1 + pole z.2 + tail z.1) :=
        mul_le_mul_of_nonneg_left (pair_kernel_majorant hR₀ hj.2 z.1 z.2 hann.2) hC
      _ = _ := by dsimp only [g]; rw [hb]; ring
  · rw [ite_eq_right hann] at hz
    have hzero := le_antisymm hz (norm_nonneg _)
    simp only [hzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
    exact mul_nonneg hC (hg₀ z)

/-- The actual unfiltered rare-pair term is integrable against every Borel
weight of order `0 ≤ j < 1`, uniformly in the sense of a common integrable
majorant for all tests with that order. -/
theorem rarePair_weighted_integrable (c : Constants) (d : History) (hd : closing c d)
    {j : ℝ} (hj : j ∈ Set.Ico (0 : ℝ) 1) {a : Four → ℂ} (ha : BorelWeight j a) :
    Integrable (fun z : Space3 × Space3 => a (quantum c z.1 + quantum c z.2) * pairSq c d z) := by
  obtain ⟨r, R, M, hr, hR, _, henv⟩ := rarePair_annular_envelope c d hd
  have hslot (i n : Axis) : Integrable (fun z : Space3 × Space3 =>
      a (quantum c z.1 + quantum c z.2) * (↑(‖rarePair c d z i n‖ ^ 2) : ℂ)) :=
    weighted_integrable_of_pair_envelope c hj ha (rarePair_measurable c d i n)
      hr hR (henv.mono fun _ hl k => hl k i n)
  have he (z : Space3 × Space3) : a (quantum c z.1 + quantum c z.2) * pairSq c d z =
      ∑ i : Axis, ∑ n : Axis, a (quantum c z.1 + quantum c z.2) * (↑(‖rarePair c d z i n‖ ^ 2) : ℂ) := by
    simp only [pairSq, Complex.ofReal_sum, Finset.mul_sum]
  simp_rw [he]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun n _ => hslot i n

end QG.Scalar.Fields
