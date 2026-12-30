import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialClock
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFade

/-! A chosen history can be continued smoothly after the last incoming ray
with a global positive mass floor. The clock, rates and all derivatives on
the original interval are preserved, including at its final endpoint. -/

noncomputable section

open Filter Set MeasureTheory QG.Canonical.TrialFamily
open QG.ScalarModel.BH (Tag M last)
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

variable {l : Tag} {B : ℕ → ℝ} {W : RateWindow}

theorem trialHistory_clock_eq (h : History l B W) : h.η = trialClock h.m := by
  funext z
  have hf := h.smooth.1.continuous.inv₀ (fun v => (h.clock.2 v).1.ne')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => (h.clock.2 v).2.2.1) (hf.intervalIntegrable 0 z)
  rw [h.clock.1, sub_zero] at he
  exact he.symm

theorem trialHistory_clock_strictMono (h : History l B W) : StrictMono h.η :=
  strictMono_of_deriv_pos fun z => by
    rw [((h.clock.2 z).2.2.1).deriv]
    exact inv_pos.mpr (h.clock.2 z).1

private theorem prefix_derivative {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (heq : EqOn f g (Iic a)) (n : ℕ) :
    EqOn (iteratedDeriv n f) (iteratedDeriv n g) (Iic a) := by
  intro z hz
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic a)
      (hf.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).contDiffAt hz,
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic a)
      (hg.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).contDiffAt hz]
  exact iteratedDerivWithin_congr heq hz

theorem trialHistory_inverse_clock (h : History l B W) : Function.RightInverse h.t h.η :=
  fun s => (h.clock.2 s).2.2.2.2

/-- Positivity of the physical mass gives an ordered clock. The rate
condition implies monotonicity all the way from the static past through
the incoming travel reserve. -/
theorem trialHistory_antitone (h : History l B W) :
    AntitoneOn h.m (Iic (h.t (h.finish + W.travel))) := by
  let b := h.finish + W.travel
  have ht := Function.strictMono_of_rightInverse (trialHistory_clock_strictMono h)
    (trialHistory_inverse_clock h)
  apply antitoneOn_of_deriv_nonpos (convex_Iic _) h.smooth.1.continuous.continuousOn
    (h.smooth.1.differentiable (by simp)).differentiableOn
  intro z hz
  have hle : h.η z ≤ b := by
    have htη : h.t (h.η z) = z := (h.clock.2 z).2.2.2.1
    have hz₁ : z ≤ h.t b := mem_Iic.mp (interior_subset hz : z ∈ Iic (h.t b))
    have hz' : h.t (h.η z) ≤ h.t b := by rwa [htη]
    exact ht.le_iff_le.mp hz'
  by_cases hz₀ : h.η z < -1
  · have hconst : h.m =ᶠ[𝓝 z] (fun _ => M l) := by
      filter_upwards [h.smooth.2.1.continuous.continuousAt.eventually (Iio_mem_nhds hz₀)] with y hy
      exact (h.clock.2 y).2.1 (mem_Iio.mp hy).le
    rw [((hasDerivAt_const z (M l)).congr_of_eventuallyEq hconst).deriv]
  · have hi := (h.rate (h.η z) ⟨le_of_not_gt hz₀, hle⟩).1
    change 0 ≤ -deriv h.m (h.t (h.η z)) at hi
    rw [(h.clock.2 z).2.2.2.1] at hi
    exact neg_nonneg.mp hi


theorem trialHistory_prefix_bounds (h : History l B W) (hm : 0 < M l) {z : ℝ}
    (hz : z ≤ h.t (h.finish + W.travel)) : h.m z ∈ Icc (0.97 * M l) (M l) := by
  let b := h.finish + W.travel
  have hb : 0 < b := add_pos h.residence W.positive.1
  have hi := trialHistory_inverse_clock h
  have h₀ : h.m (h.t (-1)) = M l := (h.clock.2 _).2.1 (by rw [hi])
  have hmono := trialHistory_clock_strictMono h
  have ht : StrictMono h.t := Function.strictMono_of_rightInverse hmono hi
  have hend : 0.97 * M l ≤ h.m (h.t b) :=
    (le_div_iff₀ hm).mp (h.extension _ ⟨(le_add_of_nonneg_right W.positive.1.le),le_rfl⟩).1
  have hanti := trialHistory_antitone h
  refine ⟨hend.trans (hanti hz self_mem_Iic hz), ?_⟩
  rcases le_total z (h.t (-1)) with hL | hR
  · have hzη := hmono.monotone hL
    rw [hi] at hzη
    exact ((h.clock.2 z).2.1 hzη).le
  · rw [← h₀]
    exact hanti ((ht.monotone (by linarith : -1 ≤ b))) hz hR

private theorem trialClock_eqOn {f g : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (he : EqOn f g (Iic a)) :
    EqOn (trialClock f) (trialClock g) (Iic a) := by
  intro z hz
  apply intervalIntegral.integral_congr
  intro v hv
  change (f v)⁻¹ = (g v)⁻¹
  rw [he (show v ≤ a from hv.2.trans (max_le ha hz))]

/-- Continue the mass after the last ray by flattening it in a short
neighbourhood. The continuation agrees with the same history and clock
on the entire prefix used by the trial response. -/
theorem trialHistory_continue_buffered (h : History l B W) (hm : 0 < M l) :
    ∃ g : History l B W, h.samePast g (h.finish + W.travel) ∧
      g.finish = h.finish ∧ (∀ z, 0.96 * M l ≤ g.m z) ∧
      ∀ z ≤ h.t (h.finish + W.travel), h.m =ᶠ[𝓝 z] g.m := by
  let b := h.finish + W.travel
  let a := h.t b
  have hb : 0 < b := add_pos h.residence W.positive.1
  have he := trialHistory_clock_strictMono h
  have hi := trialHistory_inverse_clock h
  have ht := Function.strictMono_of_rightInverse he hi
  have hηa : h.η a = b := hi b
  have ha : 0 ≤ a := he.le_iff_le.mp (by rw [h.clock.1,hηa]; exact hb.le)
  have hband := trialHistory_prefix_bounds h hm (z := a) le_rfl
  have hnear : ∀ᶠ z in 𝓝 a, h.m z ∈ Ioo (0.96 * M l) (2 * M l) :=
    h.smooth.1.continuous.continuousAt.eventually (Ioo_mem_nhds
      (by linarith only [hband.1, hm]) (by linarith only [hband.2, hm]))
  obtain ⟨ε, hε, hn⟩ := Metric.mem_nhds_iff.mp hnear
  let w := apertureStep (a+ε/4) (a+ε/2)
  let m (z : ℝ) := (1-w z)*h.m z + w z*h.m a
  have hw := apertureStep_spec (show a+ε/4 < a+ε/2 by linarith)
  have hms : ContDiff ℝ ∞ m := by
    have hs := contDiff_infty.mpr hw.2.1
    exact ((contDiff_const.sub hs).mul h.smooth.1).add (hs.mul contDiff_const)
  have hmNear (z : ℝ) (hz : z < a+ε/4) : m z = h.m z := by
    simp [m, w, hw.2.2.2.1 z hz.le]
  have hεa : a < a+ε/4 := by linarith
  have hmEq : EqOn m h.m (Iic a) := fun z hz => hmNear z (lt_of_le_of_lt hz hεa)
  have hmGerm (z : ℝ) (hz : z ≤ a) : h.m =ᶠ[𝓝 z] m := by
    filter_upwards [gt_mem_nhds (hz.trans_lt hεa)] with y hy
    exact (hmNear y hy).symm
  have hmAll (z : ℝ) : m z ∈ Icc (0.96*M l) (2*M l) := by
    by_cases hz : z ≤ a
    · rw [hmEq hz]
      have hh := trialHistory_prefix_bounds h hm hz
      exact ⟨by linarith only [hh.1, hm], by linarith only [hh.2, hm]⟩
    by_cases hz' : a+ε/2 ≤ z
    · have hmid : m z = h.m a := by simp [m, w, hw.2.2.2.2 z hz']
      rw [hmid]
      exact ⟨by linarith only [hband.1, hm], by linarith only [hband.2, hm]⟩
    have hv := hn (show z ∈ Metric.ball a ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have hw₀ : 0 ≤ w z := Real.smoothTransition.nonneg _
    have hw₁ : w z ≤ 1 := Real.smoothTransition.le_one _
    change 0.96*M l ≤ (1-w z)*h.m z+w z*h.m a ∧
      (1-w z)*h.m z+w z*h.m a ≤ 2*M l
    constructor
    · have h₁ := mul_le_mul_of_nonneg_left hv.1.le (sub_nonneg.mpr hw₁)
      have h₂ := mul_le_mul_of_nonneg_left (show 0.96*M l ≤ h.m a by linarith only [hband.1, hm]) hw₀
      linarith only [h₁, h₂]
    · have h₁ := mul_le_mul_of_nonneg_left hv.2.le (sub_nonneg.mpr hw₁)
      have h₂ := mul_le_mul_of_nonneg_left (show h.m a ≤ 2*M l by linarith only [hband.2, hm]) hw₀
      linarith only [h₁, h₂]
  have hp (z : ℝ) : 0 < m z := (by positivity : 0 < 0.96*M l).trans_le (hmAll z).1
  let η := trialClock m
  have hη : EqOn η h.η (Iic a) := by
    rw [trialHistory_clock_eq h]
    exact trialClock_eqOn ha hmEq
  have hηMono := strictMono_of_deriv_pos (f := η) fun z => by
    rw [(trialClock_deriv hms.continuous hp z).deriv]
    exact inv_pos.mpr (hp z)
  obtain ⟨t, hts, _, htl, htr, _⟩ := trialClock_inverse_exists hms hp (fun z => (hmAll z).2)
  have htEq : EqOn t h.t (Iic b) := by
    intro s hs
    have hz : h.t s ≤ a := ht.monotone hs
    have hre := hη hz
    rw [hi] at hre
    have hh : t (η (h.t s)) = h.t s := htl _
    rwa [hre] at hh
  have hfin : M l * (last l+2) ≤ a :=
    he.le_iff_le.mp (hηa ▸ (le_add_of_nonneg_right W.positive.1.le : h.finish ≤ b))
  have ho : EqOn (fun v => m (M l*v)/M l) (fun v => h.m (M l*v)/M l) (Iic (last l+2)) :=
    fun v hv => congrArg (· / M l) (hmEq ((mul_le_mul_of_nonneg_left hv hm.le).trans hfin))
  have hdEq : EqOn (deriv m) (deriv h.m) (Iic a) := by
    simpa only [iteratedDeriv_one] using prefix_derivative hms h.smooth.1 hmEq 1
  have hrateEq : EqOn (fun y => -deriv m (t y)) (fun y => -deriv h.m (h.t y)) (Iic b) :=
    fun y hy => by
      change -deriv m (t y) = -deriv h.m (h.t y)
      rw [htEq hy, hdEq (ht.monotone hy)]
  have hsRate : ContDiff ℝ ∞ (fun y => -deriv m (t y)) :=
    (ContDiff.deriv' (n := ∞) hms).neg.comp hts
  have hhRate : ContDiff ℝ ∞ (fun y => -deriv h.m (h.t y)) :=
    (ContDiff.deriv' (n := ∞) h.smooth.1).neg.comp h.smooth.2.2
  have hmtEq (s : ℝ) (hs : s ≤ b) : m (t s) = h.m (h.t s) := by
    rw [htEq hs, hmEq (ht.monotone hs)]
  let g : History l B W :=
    { m := m
      η := η
      t := t
      smooth := ⟨hms, trialClock_smooth hms hp, hts⟩
      clock := ⟨trialClock_zero m, fun z => ⟨hp z, ?_, trialClock_deriv hms.continuous hp z,
        htl z, htr z⟩⟩
      bounds := ?_
      residence := ?_
      extension := ?_
      rate := ?_ }
  · exact ⟨g, ⟨(htEq (show b ∈ Iic b from self_mem_Iic)).symm, hmEq.symm, htEq.symm⟩, hη hfin,
      (fun z => (hmAll z).1), hmGerm⟩
  · intro hz
    have hza : z ≤ a := hηMono.le_iff_le.mp
      (by rw [hη (show a ∈ Iic a from self_mem_Iic), hηa]; exact hz.trans (by linarith))
    rw [hmEq hza]
    exact (h.clock.2 z).2.1 ((hη hza) ▸ hz)
  · intro v hv
    have hv' : v ∈ Iic (last l+2) := hv.2
    refine ⟨ho hv' ▸ (h.bounds v hv).1, fun j hj hJ => ?_⟩
    have hf : ContDiff ℝ ∞ (fun v => m (M l*v)/M l) :=
      (hms.comp (contDiff_const.mul contDiff_id)).div_const _
    have hg : ContDiff ℝ ∞ (fun v => h.m (M l*v)/M l) :=
      (h.smooth.1.comp (contDiff_const.mul contDiff_id)).div_const _
    rw [prefix_derivative hf hg ho j hv']
    exact (h.bounds v hv).2 j hj hJ
  · rw [hη hfin]
    exact h.residence
  · intro s hs
    rw [hη hfin] at hs
    rw [hmtEq s hs.2]
    exact h.extension s hs
  · intro s hs
    rw [hη hfin] at hs
    have hr := h.rate s hs
    have hsb : s ∈ Iic b := hs.2
    change 0 ≤ -deriv m (t s) ∧ -deriv m (t s) ≤ B 0 * (m (t s))⁻¹ ^ 2 ∧
      (0 ≤ s → W.lower * (m (t s))⁻¹ ^ 2 ≤ -deriv m (t s)) ∧ _
    have hpoint : -deriv m (t s) = -deriv h.m (h.t s) := hrateEq hsb
    rw [hmtEq s hs.2, hpoint]
    exact ⟨hr.1, hr.2.1, hr.2.2.1, fun j hj hJ => by
      rw [prefix_derivative hsRate hhRate hrateEq j hsb]
      exact hr.2.2.2 j hj hJ⟩

/-- The mass floor and the original prefix, forgetting the open buffer. -/
theorem trialHistory_continue (h : History l B W) (hm : 0 < M l) :
    ∃ g : History l B W, h.samePast g (h.finish + W.travel) ∧
      g.finish = h.finish ∧ ∀ z, 0.96 * M l ≤ g.m z := by
  obtain ⟨g,hg,hf,hb,_⟩ := trialHistory_continue_buffered h hm
  exact ⟨g,hg,hf,hb⟩

end QG.Scalar.Barriers
