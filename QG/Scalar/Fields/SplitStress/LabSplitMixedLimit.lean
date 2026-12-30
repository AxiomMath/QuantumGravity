import QG.Scalar.Fields.SplitStress.LabSplitMixed
import QG.Scalar.Fields.SplitStress.LabSplitTime

/-! Theorem 6 · Strong convergence under a bounded pointwise limit of the regularizing
multipliers. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

private theorem dominatedL2_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : ℕ → Lp ℂ 2 μ} {V : Lp ℂ 2 μ} {D : X → ℝ}
    (hD : Integrable (fun x => D x ^ 2) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖U n x - V x‖ ≤ D x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => U n x) atTop (𝓝 (V x))) :
    Tendsto U atTop (𝓝 V) := by
  have hSq (n : ℕ) : ‖U n - V‖ ^ 2 = ∫ x, ‖U n x - V x‖ ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) (U n - V) (U n - V))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U n) V] with x hx
    rw [hx, Pi.sub_apply, norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hI : Tendsto (fun n => ∫ x, ‖U n x - V x‖ ^ 2 ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := μ)
        (F := fun n x => ‖U n x - V x‖ ^ 2) (f := fun _ => (0 : ℝ))
        (fun x => D x ^ 2)
        (fun n => ((Lp.aestronglyMeasurable (U n)).sub (Lp.aestronglyMeasurable V)).norm.pow 2)
        hD
        (fun n => (hbound n).mono fun x hx => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
        (hlim.mono fun x hx => by
          simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
            (hx.sub (tendsto_const_nhds (x := V x))).norm.pow 2))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hI
  change Tendsto (fun n => Real.sqrt (∫ x, ‖U n x - V x‖ ^ 2 ∂μ)) atTop
    (𝓝 (Real.sqrt 0)) at hroot
  simpa only [← hSq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using hroot

private def absolutePhase (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

private theorem absolutePhase_measurable : Measurable absolutePhase :=
  Complex.continuous_conj.measurable.div (Complex.continuous_ofReal.measurable.comp measurable_norm)

private theorem absolutePhase_norm_le (z : ℂ) : ‖absolutePhase z‖ ≤ 1 := by
  rw [absolutePhase, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hz : ‖z‖ = 0 <;> simp [hz]

private theorem mul_absolutePhase (z : ℂ) : z * absolutePhase z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [absolutePhase, ← mul_div_assoc, Complex.mul_conj', pow_two,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

/-- At fixed positive width, bounded pointwise convergence of the multipliers
implies strong convergence of the weighted mixed operators on every L² input. -/
theorem labSplitMixedOperator_tendsto (c : Constants) (R : Smoothing) (h : Mat3)
    (j j' : Index) (i i' : Component) {ρ : ℝ} (hρ : 0 < ρ)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16)
    {Pn : ℕ → Space3 → Space3 → ℂ} {P : Space3 → Space3 → ℂ}
    (hPn : ∀ n, Measurable (fun p : Space3 × Space3 => Pn n p.1 p.2))
    (hP : Measurable (fun p : Space3 × Space3 => P p.1 p.2))
    (hPn_le : ∀ n k l, ‖Pn n k l‖ ≤ 1) (hP_le : ∀ k l, ‖P k l‖ ≤ 1)
    (hconv : ∀ k l, Tendsto (fun n => Pn n k l) atTop (𝓝 (P k l)))
    (f : Lp ℂ 2 (volume : Measure Space3)) :
    Tendsto (fun n => labSplitMixedOperator c R h j j' i i' ρ (Pn n) (hPn n)
      hh hclose (hPn_le n) hρ f) atTop
      (𝓝 (labSplitMixedOperator c R h j j' i i' ρ P hP hh hclose hP_le hρ f)) := by
  let K := labSplitMixedKernel c R h j j' i i' ρ
  let K₀ := K (fun _ _ => 1)
  have hK (Q : Space3 → Space3 → ℂ) (k l : Space3) :
      K Q k l = K₀ k l * Q k l := by
    simp only [K₀, K, labSplitMixedKernel, mul_one]
  have h₀m : Measurable (fun p : Space3 × Space3 => K₀ p.1 p.2) :=
    labSplitMixedKernel_measurable c R h j j' i i' ρ (fun _ _ => 1) measurable_const
  let Qabs (k l : Space3) := absolutePhase (K₀ k l)
  have hAbsM : Measurable (fun p : Space3 × Space3 => Qabs p.1 p.2) :=
    absolutePhase_measurable.comp h₀m
  have hAbsLe (k l : Space3) : ‖Qabs k l‖ ≤ 1 := absolutePhase_norm_le _
  have hAbs (k l : Space3) : K Qabs k l = (‖K₀ k l‖ : ℂ) :=
    (hK Qabs k l).trans (mul_absolutePhase _)
  let g (l : Space3) : ℂ := (‖f l‖ : ℂ)
  have hgm : AEStronglyMeasurable g volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm
  have hg : MemLp g 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hgm).2
    simpa only [g, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  let Fabs := labSplitMixedOperator c R h j j' i i' ρ Qabs hAbsM hh hclose hAbsLe hρ (hg.toLp g)
  let D (k : Space3) := ∫ l, ‖K₀ k l‖ * ‖f l‖
  have hD_nonneg (k : Space3) : 0 ≤ D k :=
    integral_nonneg fun l => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hD_repr : ∀ᵐ k ∂(volume : Measure Space3), Fabs k = (D k : ℂ) := by
    filter_upwards [labSplitMixedOperator_ae_eq c R h j j' i i' ρ
      Qabs hAbsM hh hclose hAbsLe hρ (hg.toLp g)] with k hk
    calc
      Fabs k = ∫ l, K Qabs k l * (hg.toLp g) l := hk
      _ = ∫ l, (↑(‖K₀ k l‖ * ‖f l‖) : ℂ) := by
        refine integral_congr_ae (hg.coeFn_toLp.mono fun l hl => ?_)
        change K Qabs k l * (hg.toLp g) l = (↑(‖K₀ k l‖ * ‖f l‖) : ℂ)
        rw [hAbs, hl]
        simp only [g, Complex.ofReal_mul]
      _ = _ := integral_complex_ofReal
  have hD2 : Integrable (fun k => (2 * D k) ^ 2) := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Fabs)).1 (Lp.memLp Fabs)
    refine (hi.const_mul (4 : ℝ)).congr (hD_repr.mono fun k hk => ?_)
    change (4 : ℝ) * ‖Fabs k‖ ^ 2 = (2 * D k) ^ 2
    rw [hk, Complex.norm_real, Real.norm_of_nonneg (hD_nonneg k), mul_pow]
    norm_num
  have hrow (k : Space3) : Integrable (fun l => ‖K₀ k l‖ * ‖f l‖) := by
    simpa only [norm_mul] using
      (labSplitMixed_integrable_apply c R h j j' i i' ρ (fun _ _ => 1) measurable_const
        hh hclose (fun _ _ => by simp) hρ f k).norm
  have hprod (Q : Space3 → Space3 → ℂ) (hQ : ∀ k l, ‖Q k l‖ ≤ 1) (k l : Space3) :
      ‖K Q k l * f l‖ ≤ ‖K₀ k l‖ * ‖f l‖ := by
    rw [hK Q k l, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hQ k l)) (norm_nonneg _)
  let I (Q : Space3 → Space3 → ℂ) (k : Space3) := ∫ l, K Q k l * f l
  have hI (Q : Space3 → Space3 → ℂ) (hQ : ∀ k l, ‖Q k l‖ ≤ 1) (k : Space3) :
      ‖I Q k‖ ≤ D k :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hrow k)
        (ae_of_all _ (hprod Q hQ k)))
  have hlim (k : Space3) : Tendsto (fun n => I (Pn n) k) atTop (𝓝 (I P k)) := by
    refine tendsto_integral_of_dominated_convergence (fun l => ‖K₀ k l‖ * ‖f l‖)
      (fun n => (labSplitMixed_integrable_apply c R h j j' i i' ρ (Pn n) (hPn n)
        hh hclose (hPn_le n) hρ f k).aestronglyMeasurable)
      (hrow k) (fun n => ae_of_all _ (hprod (Pn n) (hPn_le n) k)) ?_
    refine ae_of_all _ fun l => ?_
    have heq : (fun n => K (Pn n) k l * f l) = fun n => K₀ k l * Pn n k l * f l :=
      funext fun n => by rw [hK (Pn n) k l]
    rw [heq, hK P k l]
    exact ((hconv k l).const_mul (K₀ k l)).mul_const (f l)
  let U (n : ℕ) := labSplitMixedOperator c R h j j' i i' ρ (Pn n) (hPn n)
    hh hclose (hPn_le n) hρ f
  let V := labSplitMixedOperator c R h j j' i i' ρ P hP hh hclose hP_le hρ f
  have hU (n : ℕ) : U n =ᵐ[volume] I (Pn n) :=
    labSplitMixedOperator_ae_eq c R h j j' i i' ρ (Pn n) (hPn n) hh hclose (hPn_le n) hρ f
  have hV : V =ᵐ[volume] I P :=
    labSplitMixedOperator_ae_eq c R h j j' i i' ρ P hP hh hclose hP_le hρ f
  refine dominatedL2_tendsto (U := U) (V := V) hD2 (fun n => ?_) ?_
  · filter_upwards [hU n, hV] with k hnk hk
    rw [hnk, hk, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hI (Pn n) (hPn_le n) k) (hI P hP_le k))
  · filter_upwards [ae_all_iff.2 hU, hV] with k hnk hk
    rw [hk]
    exact (hlim k).congr fun n => (hnk n).symm

/-- The same pointwise limit gives norm convergence of the pure tensors for
either same-sign time frequency. -/
theorem labSplitTimePureKernel_tendsto {c : Constants} {R : Smoothing} {h : Mat3}
    {j j' : Index} {i i' : Component} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : σ = 1 ∨ σ = -1)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16)
    {Pn : ℕ → Space3 → Space3 → ℂ} {P : Space3 → Space3 → ℂ}
    (hPn : ∀ n, Measurable (fun p : Space3 × Space3 => Pn n p.1 p.2))
    (hP : Measurable (fun p : Space3 × Space3 => P p.1 p.2))
    (hPn_le : ∀ n k l, ‖Pn n k l‖ ≤ 1) (hP_le : ∀ k l, ‖P k l‖ ≤ 1)
    (hconv : ∀ k l, Tendsto (fun n => Pn n k l) atTop (𝓝 (P k l))) :
    ∃ (hn : ∀ n, MemLp (labSplitTimePureKernel c R h j j' i i' ρ σ (Pn n)) 2 volume)
      (hf : MemLp (labSplitTimePureKernel c R h j j' i i' ρ σ P) 2 volume),
      Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) := by
  let K := labSplitTimePureKernel c R h j j' i i' ρ σ
  let K₀ := K (fun _ _ => 1)
  have hK (Q : Space3 → Space3 → ℂ) (p : Space3 × Space3) :
      K Q p = K₀ p * Q p.1 p.2 := by
    simp only [K₀, K, labSplitTimePureKernel, mul_one]
  have hmem (Q : Space3 → Space3 → ℂ) (hm : Measurable (fun p : Space3 × Space3 => Q p.1 p.2))
      (hb : ∀ k l, ‖Q k l‖ ≤ 1) : MemLp (K Q) 2 volume :=
    (labSplitTimePure_estimate (c := c) (R := R) (j := j) (j' := j') (i := i) (i' := i')
      hρ hσ hh hclose hm hb).choose
  let hn (n : ℕ) := hmem (Pn n) (hPn n) (hPn_le n)
  let hf := hmem P hP hP_le
  have h₀ : MemLp K₀ 2 volume := hmem (fun _ _ => 1) measurable_const (fun _ _ => by simp)
  have hD : Integrable (fun p => (2 * ‖K₀ p‖) ^ 2) := by
    have hi := (memLp_two_iff_integrable_sq_norm h₀.aestronglyMeasurable).1 h₀
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hi.const_mul (4 : ℝ)
  have hBound (Q : Space3 → Space3 → ℂ) (hQ : ∀ k l, ‖Q k l‖ ≤ 1) (p : Space3 × Space3) :
      ‖K Q p‖ ≤ ‖K₀ p‖ := by
    rw [hK, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hQ p.1 p.2)
  refine ⟨hn, hf, dominatedL2_tendsto hD (fun n => ?_) ?_⟩
  · filter_upwards [(hn n).coeFn_toLp, hf.coeFn_toLp] with p hp hq
    rw [hp, hq, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hBound (Pn n) (hPn_le n) p) (hBound P hP_le p))
  · filter_upwards [ae_all_iff.2 (fun n => (hn n).coeFn_toLp), hf.coeFn_toLp] with p hp hq
    rw [hq, hK P p]
    exact ((hconv p.1 p.2).const_mul (K₀ p)).congr fun n => by rw [hp n, hK (Pn n) p]

end QG.Scalar.Fields
