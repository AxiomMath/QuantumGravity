import QG.Scalar.Scattering.Shifts.HardShiftMarkedBound
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Strong free ends of the exact phase-multiplied marked section in
the physical three-body norm. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance hardShiftLimitPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance hardShiftLimitSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

open private measurableSet_hardShiftCut from QG.Scalar.Scattering.Shifts.HardShiftMarkedBound
open private measurable_shiftTotal measurable_shiftNominal measurable_shiftMass
  measurable_shiftRadius measurable_shiftUnit from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

private theorem measurable_hardShiftMarkedFactor (c : Constants) (B : ℝ) :
    Measurable (fun k : Shell 3 =>
      ((-c.vertex * hardShiftMask c B (arguments k) / (2 * radius k) : ℝ) : ℂ)) := by
  have hT : Measurable (total (n := 3)) := measurable_shiftTotal
  have hE : Measurable energy := hT.fst
  have hM : Measurable Canonical.HardShift.mass := measurable_shiftMass.comp hT
  have harg : Measurable arguments := hE.prodMk (hM.prodMk measurable_shiftRadius)
  have hs := (Real.smoothTransition.contDiff (n := 0)).continuous.measurable
  have hm : Measurable (hardShiftMask c B) := by
    unfold hardShiftMask boostPrice radiusLowerPrice radiusUpperPrice
    exact (((hs.comp (by fun_prop : Measurable (fun v : Window => 3 - 8*v.1/B))).mul
      (hs.comp (by fun_prop))).mul (hs.comp (by fun_prop))).mul (hs.comp (by fun_prop))
  exact Complex.continuous_ofReal.measurable.comp
    ((measurable_const.mul (hm.comp harg)).div (measurable_const.mul measurable_shiftRadius))

set_option maxHeartbeats 800000 in
private theorem measurable_hardShiftSoft (i : Fin 2) (a : Component) :
    Measurable (fun k : Shell 3 => soft k i a) := by
  rcases a with ⟨a,b⟩ | ⟨⟩
  · let p : Shell 3 → Four := fun k => nominal k i
    let l := fun k : Shell 3 => unitDirection (k 2)
    have hp : Measurable p := measurable_shiftNominal i
    have hl : Measurable l := measurable_shiftUnit.comp (measurable_pi_apply _)
    have hcomp (A : Axis) : Measurable (fun v : Space3 => v A) :=
      (PiLp.continuous_apply 2 _ A).measurable
    have hP (a b : Axis) : Measurable (fun k : Shell 3 => Project (l k) a b) := by
      change Measurable (fun k => kr a b - l k a * l k b / ‖l k‖^2)
      exact measurable_const.sub (((hcomp a).comp hl).mul ((hcomp b).comp hl) |>.div (hl.norm.pow_const 2))
    have hA (a b : Axis) : Measurable (fun k : Shell 3 => (p k).2 a * (p k).2 b) :=
      ((hcomp a).comp hp.snd).mul ((hcomp b).comp hp.snd)
    have hV : Measurable (fun k : Shell 3 => ((p k).1 - ⟪(p k).2,l k⟫_ℝ)⁻¹) :=
      (hp.fst.sub (hp.snd.inner hl)).inv
    change Measurable (fun k : Shell 3 => Tsoft (p k) (l k) a b)
    simp only [Tsoft, TTproject, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.trace, Matrix.diag, Matrix.of_apply, smul_eq_mul]
    exact hV.mul ((Finset.measurable_sum _ fun j _ =>
      (Finset.measurable_sum _ fun d _ => (hP a d).mul (hA d j)).mul (hP j b)).sub
      (((Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun d _ =>
      (hP j d).mul (hA d j)).div measurable_const).mul (hP a b)))
  · exact measurable_const

set_option maxHeartbeats 900000 in
theorem measurable_hardShiftFreeMarked (c : Constants) (B D t : ℝ) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (a : Spins 3) :
    Measurable (fun k => hardShiftFreeMarked c B D t u k a) := by
  let G (i : Fin 2) : Shell 3 × Sample → ℂ := fun z =>
    hardShiftFreePhase c t z.1 i z.2 * sample c z.1 i (fun j => a j.castSucc) u z.2
  have hG (i : Fin 2) : Measurable (G i) :=
    (measurable_hardShiftFreePhase c t i).mul (measurable_hardShiftSample c i _ u hu)
  have hJ (i : Fin 2) : Measurable (fun k : Shell 3 => ∫ z, G i (k,z) ∂sampleMeasure) :=
    (hG i).stronglyMeasurable.integral_prod_right'.measurable
  exact ((measurable_hardShiftMarkedFactor c B).mul (Finset.measurable_sum _ fun i _ =>
    (Complex.continuous_ofReal.measurable.comp (measurable_hardShiftSoft i (a 2))).mul (hJ i))).piecewise
    (measurableSet_hardShiftCut c B D) measurable_const

theorem ae_hardShiftRowSquare_lt_top (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j))
    (hfin : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤) :
    ∀ᵐ k ∂occupationSpectralMeasure 1,
      massShell k → hardShiftMask c B (arguments k) ≠ 0 → energy k ≤ D →
        ∀ i, hardShiftRowSquare c k i u < ⊤ := by
  have hF := measurable_hardShiftSpinSquare hu
  have hA := ae_all_iff.mpr fun i : Fin 2 =>
    ae_lt_top (measurable_hardShiftCutSquare c B D i hF)
      (hardShiftCutSquare_integrable c hB hsmall hD hDc i hF hfin).ne
  filter_upwards [hA] with k h hk hm he i
  have hh := h i
  rw [hardShiftCutSquare, ite_eq_left ⟨hk,hm,he⟩] at hh
  have hpos : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell hk)
  have hsq : 0 < (energy k / radius k)^2 :=
    sq_pos_of_pos (div_pos hpos (norm_pos_iff.mpr (hk.1 2)))
  by_contra! htop
  have heq : hardShiftRowSquare c k i u = ⊤ := top_le_iff.mp htop
  change ENNReal.ofReal ((energy k / radius k)^2) * hardShiftRowSquare c k i u < ⊤ at hh
  rw [heq, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsq).ne'] at hh
  exact (lt_irrefl _) hh

theorem hardShiftFreeMarked_memLp (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    (hfin : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤)
    (a : Spins 3) (t : ℝ) :
    MemLp (fun k => hardShiftFreeMarked c B D t u k a) 2 (occupationSpectralMeasure 1) := by
  have hm := measurable_hardShiftFreeMarked c B D t hu a
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [Real.enorm_eq_ofReal (sq_nonneg _)]
  exact (lintegral_mono (hardShiftFreeMarked_sq_le c hB hsmall t hu hs · a)).trans_lt
    (hardShiftMarkedMajorant_integrable c hB hsmall hD hDc hu hfin)

theorem hardShiftFreeMarked_sq_tendsto (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    (hfin : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤)
    (a : Spins 3) :
    Tendsto (fun t => ∫⁻ k, ENNReal.ofReal (‖hardShiftFreeMarked c B D t u k a‖ ^ 2)
      ∂occupationSpectralMeasure 1) (cocompact ℝ) (𝓝 0) := by
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := occupationSpectralMeasure 1)
    (l := cocompact ℝ) (f := fun _ => 0) (hardShiftMarkedMajorant c B D u)
    (F := fun t k => ENNReal.ofReal (‖hardShiftFreeMarked c B D t u k a‖ ^ 2))
    (Eventually.of_forall fun t => ((measurable_hardShiftFreeMarked c B D t hu a).norm.pow_const 2).ennreal_ofReal)
    (Eventually.of_forall fun t => ae_of_all _ fun k => hardShiftFreeMarked_sq_le c hB hsmall t hu hs k a)
    (hardShiftMarkedMajorant_integrable c hB hsmall hD hDc hu hfin).ne
  rw [lintegral_zero] at hlim
  apply hlim
  filter_upwards [ae_hardShiftRowSquare_lt_top c hB hsmall hD hDc hu hfin] with k hk
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hardShiftFreeMarked_tendsto_pointwise c hB hsmall hu hs k a hk).norm.pow 2)
  simpa only [Function.comp_def, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero] using ht

end QG.Scalar.Scattering
