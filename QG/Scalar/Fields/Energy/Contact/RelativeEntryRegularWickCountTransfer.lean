import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
import QG.Spectral.Continuous
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! A compact Fourier support gives exact spectral transfer on arbitrary
Borel bins, via simple-function approximation of the two spectral laws. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open private boundedAdd boundedSmul from QG.Spectral.Continuous
open private countAverage_integrable countConjugation
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

variable {H : Hilbert}

private theorem count_bounded_sum (A : Spectrum H) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i, IsBoundedBorel (f i)) (v : H.E) :
    IsBoundedBorel (∑ i ∈ s, f i) ∧ A.bounded (∑ i ∈ s, f i) v = ∑ i ∈ s, A.bounded (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    constructor
    · exact ⟨measurable_const, 0, fun _ => by simp⟩
    · simpa only [zero_smul] using boundedSmul A 0 bbOne v
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, boundedAdd A (hf _) ih.1, ih.2]
    exact ⟨bbAdd (hf _) ih.1, rfl⟩

private def count_step_phase (a : SimpleFunc ℝ ℝ) (s : ℝ) (e : ℝ) := wave s (a e)

private theorem count_step_phase_bb (a : SimpleFunc ℝ ℝ) (s : ℝ) :
    IsBoundedBorel (count_step_phase a s) :=
  ⟨(waveBB s).1.comp a.measurable, 1, fun e => (waveNorm s (a e)).le⟩

private theorem count_step_phase_sum (A : Spectrum H) (a : SimpleFunc ℝ ℝ) (s : ℝ) (v : H.E) :
    A.bounded (count_step_phase a s) v =
      ∑ e ∈ a.range, wave s e • A.P (a ⁻¹' {e}) v := by
  let f (e : ℝ) : ℝ → ℂ := wave s e • ind (a ⁻¹' {e})
  have he : count_step_phase a s = ∑ e ∈ a.range, f e := by
    funext e
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (a e) (a.mem_range_self e)]
    · simp [count_step_phase, f, ind]
    · intro x _ hx
      simp [f, ind, Ne.symm hx]
  rw [he, (count_bounded_sum A _ f (fun e => bbSmul _ (indBB (a.measurableSet_fiber e))) v).2]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show f e = wave s e • ind (a ⁻¹' {e}) from rfl,
    boundedSmul A _ (indBB (a.measurableSet_fiber e)), boundedInd A (a.measurableSet_fiber e)]

private theorem count_step_phase_norm (A : Spectrum H) (a : SimpleFunc ℝ ℝ) (s : ℝ) (v : H.E) :
    ‖A.bounded (count_step_phase a s) v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using
    (A.bounded (count_step_phase a s)).le_of_opNorm_le
      (boundedNorm A (count_step_phase_bb a s) zero_le_one fun _ => (waveNorm _ _).le) v

private theorem count_wave_transfer (t w a b : ℝ) :
    conj (wave (-t/w) a) * wave (-t/w) b = wave t ((a-b)/w) := by
  have h : conj (wave (-t/w) a) = wave (-(-t/w)) a :=
    (congrFun (waveNeg (-t/w)) a).symm
  rw [h]
  simp only [wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem count_pair_step_zero (A : Spectrum H) (w : ℝ) (T : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (a b : SimpleFunc ℝ ℝ) (u v : H.E)
    (hz : ∀ x ∈ a.range, ∀ y ∈ b.range, (∫ t, ψ t * wave t ((x-y)/w)) = 0) :
    (∫ t, ψ t * ⟪A.bounded (count_step_phase a (-t/w)) u,
      T (A.bounded (count_step_phase b (-t/w)) v)⟫_ℂ) = 0 := by
  have hpt (x y : ℝ) : Integrable (fun t => ψ t * wave t ((x-y)/w) *
      ⟪A.P (a ⁻¹' {x}) u, T (A.P (b ⁻¹' {y}) v)⟫_ℂ) := by
    refine (hψ.norm.mul_const ‖⟪A.P (a ⁻¹' {x}) u, T (A.P (b ⁻¹' {y}) v)⟫_ℂ‖).mono' ?_ ?_
    · exact (hψ.aestronglyMeasurable.mul (show Continuous fun t => wave t ((x-y)/w) by
        unfold wave; fun_prop).aestronglyMeasurable).mul aestronglyMeasurable_const
    · exact ae_of_all _ fun t => by rw [norm_mul, norm_mul, waveNorm, mul_one]
  have he (t : ℝ) : ψ t * ⟪A.bounded (count_step_phase a (-t/w)) u,
      T (A.bounded (count_step_phase b (-t/w)) v)⟫_ℂ =
      ∑ x ∈ a.range, ∑ y ∈ b.range, ψ t * wave t ((x-y)/w) *
        ⟪A.P (a ⁻¹' {x}) u, T (A.P (b ⁻¹' {y}) v)⟫_ℂ := by
    simp only [count_step_phase_sum, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    calc
      _ = ψ t * (conj (wave (-t/w) x) * wave (-t/w) y) *
          ⟪A.P (a ⁻¹' {x}) u, T (A.P (b ⁻¹' {y}) v)⟫_ℂ := by ring
      _ = _ := by rw [count_wave_transfer]
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hpt x y))]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [integral_finsetSum _ (fun y _ => hpt x y)]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [integral_mul_const, hz x hx y hy, zero_mul]

/-- A pair of bins sees no averaged block if every difference of their
spectral values lies in the zero set of the averaging Fourier multiplier. -/
theorem relativeEntry_countAverage_transfer (A : Spectrum H) (w : ℝ) (T : Op H)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) {p q : Set ℝ} (hp : MeasurableSet p) (hq : MeasurableSet q)
    (hz : ∀ x ∈ p, ∀ y ∈ q, (∫ t, ψ t * wave t ((x-y)/w)) = 0) :
    (A.P p).comp ((relativeEntry_countAverage A w T hψ).comp (A.P q)) = 0 := by
  classical
  have he : A.P ∅ = 0 := by
    rw [← boundedInd A MeasurableSet.empty, show ind (∅ : Set ℝ) = 0 by funext e; simp [ind]]
    ext z
    simpa only [zero_smul, zero_apply] using boundedSmul A 0 bbOne z
  by_cases hp₀ : p.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hp₀, he]
  by_cases hq₀ : q.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hq₀, he]
  obtain ⟨p₀, hp₀⟩ := hp₀
  obtain ⟨q₀, hq₀⟩ := hq₀
  ext v
  apply ext_inner_left ℂ
  intro u
  let x := A.P p u
  let y := A.P q v
  have hx : ∀ᵐ e ∂A.law x, e ∈ p := by
    dsimp only [x]
    rw [projLaw A hp]
    exact ae_restrict_mem hp
  have hy : ∀ᵐ e ∂A.law y, e ∈ q := by
    dsimp only [y]
    rw [projLaw A hq]
    exact ae_restrict_mem hq
  let a (n : ℕ) := SimpleFunc.approxOn id measurable_id p p₀ hp₀ n
  let b (n : ℕ) := SimpleFunc.approxOn id measurable_id q q₀ hq₀ n
  have hap (n : ℕ) : ∀ e ∈ (a n).range, e ∈ p :=
    SimpleFunc.forall_mem_range.mpr (SimpleFunc.approxOn_mem measurable_id hp₀ n)
  have hbq (n : ℕ) : ∀ e ∈ (b n).range, e ∈ q :=
    SimpleFunc.forall_mem_range.mpr (SimpleFunc.approxOn_mem measurable_id hq₀ n)
  have hlim (t : ℝ) (z : H.E) (r : Set ℝ) (z₀ : ℝ) (hz₀ : z₀ ∈ r)
      (hzr : ∀ᵐ e ∂A.law z, e ∈ r) :
      Tendsto (fun n => A.bounded (count_step_phase (SimpleFunc.approxOn id measurable_id r z₀ hz₀ n) t) z)
        atTop (𝓝 (A.bounded (wave t) z)) := by
    refine boundedTendsto A (fun n => count_step_phase_bb _ _) (waveBB t) z
      (Eventually.of_forall fun n => ae_of_all _ fun e => (waveNorm t _).le) ?_
    filter_upwards [hzr] with e he
    exact ((show Continuous (wave t) from (by unfold wave; fun_prop)).tendsto e).comp
      (SimpleFunc.tendsto_approxOn measurable_id hz₀ (subset_closure he))
  let F (n : ℕ) (t : ℝ) := ψ t * ⟪A.bounded (count_step_phase (a n) (-t/w)) x,
    T (A.bounded (count_step_phase (b n) (-t/w)) y)⟫_ℂ
  let G (t : ℝ) := ψ t * ⟪A.bounded (wave (-t/w)) x, T (A.bounded (wave (-t/w)) y)⟫_ℂ
  have hcont (a' : SimpleFunc ℝ ℝ) (z : H.E) :
      Continuous fun t : ℝ => A.bounded (count_step_phase a' (-t/w)) z := by
    simp_rw [count_step_phase_sum]
    exact continuous_finsetSum _ fun i _ => (show Continuous fun t : ℝ => wave (-t/w) i by
      unfold wave; fun_prop).smul continuous_const
  have hlimI : Tendsto (fun n => ∫ t, F n t) atTop (𝓝 (∫ t, G t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖ψ t‖ * (‖x‖ * (‖T‖ * ‖y‖)))
      (Eventually.of_forall fun n => hψ.aestronglyMeasurable.mul
        (((hcont (a n) x).inner (T.continuous.comp (hcont (b n) y))).aestronglyMeasurable))
      (Eventually.of_forall fun n => ae_of_all _ fun t => ?_)
      (hψ.norm.mul_const _) (ae_of_all _ fun t => ?_)
    · dsimp only [F]
      rw [norm_mul]
      gcongr
      exact (norm_inner_le_norm _ _).trans (mul_le_mul
        (count_step_phase_norm A _ _ _) ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (count_step_phase_norm A _ _ _) (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _))
    · exact ((hlim (-t/w) x p p₀ hp₀ hx).inner
        ((T.continuous.tendsto _).comp (hlim (-t/w) y q q₀ hq₀ hy))).const_mul _
  have hzero (n : ℕ) : (∫ t, F n t) = 0 :=
    count_pair_step_zero A w T hψ _ _ x y fun e he d hd => hz e (hap n e he) d (hbq n d hd)
  simp_rw [hzero] at hlimI
  have hG := tendsto_nhds_unique hlimI (tendsto_const_nhds (x := (0 : ℂ)))
  simp only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right]
  have hPA : (A.P p).adjoint = A.P p := by
    rw [← boundedInd A hp, boundedAdj A (indBB hp)]
    congr 1
    funext e
    by_cases he : e ∈ p <;> simp [ind, he]
  rw [← ContinuousLinearMap.adjoint_inner_left, hPA, relativeEntry_countAverage_apply]
  change ⟪x, ∫ t, ψ t • countConjugation A w T y t⟫_ℂ = _
  rw [← integral_inner (countAverage_integrable A w T hψ y)]
  convert hG using 1
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change ⟪x, ψ t • A.bounded (wave (t/w)) (T (A.bounded (wave (-t/w)) y))⟫_ℂ = G t
    rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, boundedAdj A (waveBB (t/w)),
      ← waveNeg, neg_div]
    simp only [G, neg_div]

end QG.Scalar.Fields
