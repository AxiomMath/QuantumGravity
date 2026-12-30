import QG.Spectral.Continuous
import QG.Spectral.Calculus
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Relative energy estimates for the sum of dyadic trial shells. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral
open private boundedNormSq from QG.Spectral.Continuous

variable {H : Hilbert}

/-- The support interval for the dyadic trial row at scale 2^j. -/
def trialShell (a : ℝ) (j : ℕ) : Set ℝ :=
  Icc (a * (2 : ℝ)^j / 2) (2*a * (2 : ℝ)^j)

/-- At most three dyadic trial rows touch any energy. The bound includes
the shared endpoints of the closed shell supports. -/
theorem trialShell_card_le_three {a : ℝ} (ha : 0 < a) (I : Finset ℕ) (e : ℝ) :
    ((I.filter fun j => e ∈ trialShell a j).card : ℝ) ≤ 3 := by
  classical
  let J := I.filter fun j => e ∈ trialShell a j
  change (J.card : ℝ) ≤ 3
  by_cases hJ : J.Nonempty
  · let k := J.min' hJ
    have hk : e ∈ trialShell a k := (Finset.mem_filter.mp (J.min'_mem hJ)).2
    have hJ' : J ⊆ Finset.Icc k (k+2) := by
      intro j hj
      refine Finset.mem_Icc.mpr ⟨J.min'_le j hj, ?_⟩
      by_contra! hh
      have hp : (2 : ℝ)^(k+3) ≤ (2 : ℝ)^j :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hh' : a * (2 : ℝ)^(k+3) / 2 ≤ e :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha.le) (by norm_num)).trans
          ((Finset.mem_filter.mp hj).2.1)
      rw [pow_add] at hh'
      norm_num at hh'
      have hpk : 0 < a*(2 : ℝ)^k := by positivity
      have hu := hk.2
      change e ≤ 2*a*(2 : ℝ)^k at hu
      nlinarith
    have hc := Finset.card_le_card hJ'
    rw [Nat.card_Icc] at hc
    exact_mod_cast (show J.card ≤ 3 by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    norm_num

private theorem trialShell_mem_measurable (a : ℝ) (j : ℕ) :
    MeasurableSet (trialShell a j) := measurableSet_Icc

/-- Bessel bound on the physical free energy resolution, with the actual
threefold incidence constant. No occupation cutoff is used. -/
theorem sum_trialShell_projection_sq (S : Spectrum H) {a : ℝ} (ha : 0 < a)
    (I : Finset ℕ) (v : H.E) :
    ∑ j ∈ I, ‖S.P (trialShell a j) v‖^2 ≤ 3 * ‖v‖^2 := by
  classical
  let D := trialShell a
  let μ := S.law v
  let : IsFiniteMeasure μ := S.finite v
  have he : (∫ e, (3 : ℝ) ∂μ) = 3 * ‖v‖^2 := by
    rw [integral_const, smul_eq_mul, show μ.real univ = ‖v‖^2 from lawMass S v, mul_comm]
  have hb (j : ℕ) := indBB (trialShell_mem_measurable a j)
  have hi (j : ℕ) : Integrable (fun e => ‖ind (D j) e‖^2) μ := by
    have hm : MemLp (ind (D j)) 2 μ := bbLp μ (hb j)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  simp_rw [← boundedInd S (trialShell_mem_measurable a _), boundedNormSq S (hb _)]
  rw [← integral_finsetSum I (fun j _ => hi j), ← he]
  apply integral_mono (integrable_finsetSum _ (fun j _ => hi j)) (integrable_const _)
  intro e
  convert trialShell_card_le_three ha I e using 1
  simp only [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : e ∈ D j
  · simp [D, h, ind]
  · simp [D, h, ind]

/-- Squared norm estimate for finite shell outputs. The incidence constant
is applied on the test vector, leaving the original shell norms on the right. -/
theorem norm_sq_sum_trialShell_output (S : Spectrum H) {a : ℝ} (ha : 0 < a)
    (g : ℕ → H.E) (hg : ∀ j, S.P (trialShell a j) (g j) = g j) (I : Finset ℕ) :
    ‖∑ j ∈ I, g j‖^2 ≤ 3 * ∑ j ∈ I, ‖g j‖^2 := by
  let w := ∑ j ∈ I, g j
  let P (j : ℕ) := S.P (trialShell a j)
  have hp (j : ℕ) : ⟪w,g j⟫_ℂ = ⟪P j w,g j⟫_ℂ := by
    change ⟪w,g j⟫_ℂ = ⟪S.P (trialShell a j) w,g j⟫_ℂ
    rw [← (S.symm _ (trialShell_mem_measurable a j)).adjoint_eq,
      ContinuousLinearMap.adjoint_inner_left]
    change ⟪w,g j⟫_ℂ = ⟪w, P j (g j)⟫_ℂ
    rw [hg j]
  have h1 : ‖w‖^2 ≤ ∑ j ∈ I, ‖P j w‖ * ‖g j‖ := by
    calc
      _ = ‖⟪w,w⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
      _ = ‖∑ j ∈ I, ⟪P j w,g j⟫_ℂ‖ := by
        congr 1
        change ⟪w, (∑ j ∈ I, g j)⟫_ℂ = _
        rw [inner_sum]
        exact Finset.sum_congr rfl fun j _ => hp j
      _ ≤ _ := norm_sum_le_of_le _ fun j _ => norm_inner_le_norm _ _
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt I (fun j => ‖P j w‖) (fun j => ‖g j‖)
  have h3 : Real.sqrt (∑ j ∈ I, ‖P j w‖^2) ≤ Real.sqrt 3 * ‖w‖ := by
    have h := Real.sqrt_le_sqrt (sum_trialShell_projection_sq S ha I w)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have h4 := (h1.trans h2).trans
    (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))
  by_cases hw : ‖w‖ = 0
  · simp only [w] at hw
    rw [hw, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hw' := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have h5 : ‖w‖ ≤ Real.sqrt 3 * Real.sqrt (∑ j ∈ I, ‖g j‖^2) := by
      apply le_of_mul_le_mul_left _ hw'
      nlinarith only [h4]
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h6

/-- The full shell sum converges on every vector with a square-summable
shell output, including arbitrary soft spectator occupation. -/
theorem summable_trialShell_output (S : Spectrum H) {a : ℝ} (ha : 0 < a)
    (g : ℕ → H.E) (hg : ∀ j, S.P (trialShell a j) (g j) = g j)
    (hs : Summable fun j => ‖g j‖^2) : Summable g := by
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  obtain ⟨I, hI⟩ := summable_iff_vanishing_norm.mp hs (ε^2 / 3) (by positivity)
  refine ⟨I, fun J hJ => ?_⟩
  have h := hI J hJ
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  have hu := norm_sq_sum_trialShell_output S ha g hg J
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by linarith)

private def trialShellInverse (a : ℝ) (j : ℕ) (e : ℝ) : ℂ :=
  (trialShell a j).indicator (fun q : ℝ => (q⁻¹ : ℝ)) e

private theorem trialShellInverse_norm {a : ℝ} (ha : 0 < a) (j : ℕ) (e : ℝ) :
    ‖trialShellInverse a j e‖ ≤ (a * (2 : ℝ)^j / 2)⁻¹ := by
  have hl : 0 < a * (2 : ℝ)^j / 2 := by positivity
  by_cases he : e ∈ trialShell a j
  · have h := he.1
    change a * (2 : ℝ)^j / 2 ≤ e at h
    rw [trialShellInverse, indicator_of_mem he, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (hl.le.trans h))]
    exact inv_anti₀ hl h
  · rw [trialShellInverse, indicator_of_notMem he]
    change ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]
    positivity

private theorem trialShellInverse_bb {a : ℝ} (ha : 0 < a) (j : ℕ) :
    IsBoundedBorel (trialShellInverse a j) := by
  refine ⟨(Complex.continuous_ofReal.measurable.comp measurable_inv).indicator
    (trialShell_mem_measurable a j), _, trialShellInverse_norm ha j⟩

private theorem trialShellInverse_mul_freq {a : ℝ} (ha : 0 < a) (j : ℕ) :
    trialShellInverse a j * freq = ind (trialShell a j) := by
  ext e
  have hl : 0 < a * (2 : ℝ)^j / 2 := by positivity
  by_cases he : e ∈ trialShell a j
  · have hn : (e : ℂ) ≠ 0 := by exact_mod_cast (hl.trans_le he.1).ne'
    simp [trialShellInverse, freq, he, ind, hn]
  · simp [trialShellInverse, freq, he, ind]

/-- Inverting the free energy only inside a shell gives its exact lower
edge in the pointwise applied bound. -/
theorem trialShell_projection_le {a : ℝ} (ha : 0 < a) (S : Spectrum H)
    {v w : H.E} (hv : Graph S.operator v w) (j : ℕ) :
    ‖S.P (trialShell a j) v‖ ≤
      (a * (2 : ℝ)^j / 2)⁻¹ * ‖S.P (trialShell a j) w‖ := by
  let D := trialShell a j
  let f := trialShellInverse a j
  have hf : IsBoundedBorel f := trialShellInverse_bb ha j
  have hD : MeasurableSet D := trialShell_mem_measurable a j
  have hprod := boundedAfterGraph freqMeas hf hv
  change Graph (S.mult (trialShellInverse a j * freq)) v _ at hprod
  rw [trialShellInverse_mul_freq ha j] at hprod
  have hval := graphUnique hprod (graphBounded S (indBB hD) v)
  rw [boundedInd S hD] at hval
  have hfix : f * ind D = f := by
    ext e
    by_cases he : e ∈ D <;> simp [f,D,he,trialShellInverse,ind]
  have he : S.bounded f (S.P D w) = S.P D v := by
    rw [← boundedInd S hD, boundedMul S hf (indBB hD), hfix, hval, boundedInd S hD]
  rw [← he]
  exact ((S.bounded f).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      (boundedNorm S hf (by positivity) (trialShellInverse_norm ha j)) (norm_nonneg _))

/-- The manifold of all free energy graph vectors carries the applied
relative estimate for the complete trial sum. The assumptions are only
the individual shell norms and their exact two-sided energy support. -/
theorem trialShellSum_relative {a ζ : ℝ} (ha : 0 < a) (hζ : 0 ≤ ζ)
    (S : Spectrum H) (C : ℕ → Op H)
    (hsupport : ∀ j, let P := S.P (trialShell a j); P*C j = C j ∧ C j*P = C j)
    (hC : ∀ j, ‖C j‖ ≤ ζ*a*(2 : ℝ)^j/6) {v w : H.E} (hv : Graph S.operator v w) :
    Summable (fun j => C j v) ∧ ‖∑' j, C j v‖ ≤ ζ*‖w‖ := by
  let P (j : ℕ) := S.P (trialShell a j)
  have hOut (j : ℕ) : P j (C j v) = C j v := DFunLike.congr_fun (hsupport j).1 v
  have hcol (j : ℕ) : ‖C j v‖ ≤ (ζ/3)*‖P j w‖ := by
    have he : C j (P j v) = C j v := DFunLike.congr_fun (hsupport j).2 v
    rw [← he]
    have h := ((C j).le_opNorm (P j v)).trans (mul_le_mul (hC j)
      (trialShell_projection_le ha S hv j) (norm_nonneg _) (by positivity))
    have hz : a*(2 : ℝ)^j ≠ 0 := by positivity
    convert h using 1
    field_simp; ring
  have hprice (I : Finset ℕ) : ∑ j ∈ I, ‖C j v‖^2 ≤ ζ^2 * ‖w‖^2 / 3 := by
    calc
      _ ≤ ∑ j ∈ I, ((ζ/3)*‖P j w‖)^2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hcol j) 2
      _ = (ζ/3)^2 * ∑ j ∈ I, ‖P j w‖^2 := by simp_rw [mul_pow]; rw [Finset.mul_sum]
      _ ≤ (ζ/3)^2 * (3*‖w‖^2) := mul_le_mul_of_nonneg_left
        (sum_trialShell_projection_sq S ha I w) (sq_nonneg _)
      _ = _ := by ring
  have hs := summable_trialShell_output S ha (fun j => C j v) hOut
    (summable_of_sum_le (fun j => sq_nonneg _) hprice)
  refine ⟨hs, le_of_tendsto (hs.hasSum.norm) (Eventually.of_forall fun I => ?_)⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hζ (norm_nonneg _))).mp
  have ho := norm_sq_sum_trialShell_output S ha (fun j => C j v) hOut I
  have hb := hprice I
  nlinarith only [ho, hb]

end QG.Scalar.Scattering
