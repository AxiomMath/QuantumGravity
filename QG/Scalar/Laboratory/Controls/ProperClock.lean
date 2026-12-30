import QG.Canonical.AppliedStress
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The marked laboratory clock uses the integral of the lapse on the
chosen physical collar, with the certified one-sided sampling shape. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Canonical.AppliedStress

private theorem positiveTimeOrder (f : ℝ → ℝ) (hf : Continuous f)
    {a : ℝ} (ha : 0 < a) (hlo : ∀ t, a ≤ f t) :
    ∃ T : ℝ ≃o ℝ, T 0 = 0 ∧
      (∀ u v, u ≤ v → a * (v - u) ≤ T v - T u) ∧
      ∀ s, HasDerivAt T.symm (f (T.symm s))⁻¹ s := by
  let F (u : ℝ) := ∫ t in 0..u, f t
  have hF (u : ℝ) : HasDerivAt F (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hLip (u v : ℝ) (h : u ≤ v) : a * (v - u) ≤ F v - F u := by
    change a * (v - u) ≤ (∫ t in 0..v, f t) - ∫ t in 0..u, f t
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    have hR := intervalIntegral.integral_mono_on (μ := volume) h
      (continuous_const.intervalIntegrable u v) (hf.intervalIntegrable u v) (fun t _ => hlo t)
    simpa [intervalIntegral.integral_const, mul_comm] using hR
  have hMono : StrictMono F := fun u v h => by
    have hv := hLip u v h.le
    have hp := mul_pos ha (sub_pos.mpr h)
    linarith
  have hTop : Tendsto F atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (max 0 (m / a))] with t ht
    have hz : 0 ≤ t := (le_max_left _ _).trans ht
    have hm : m ≤ a * t := by
      simpa only [mul_comm a t] using (div_le_iff₀ ha).mp ((le_max_right _ _).trans ht)
    have hl := hLip 0 t hz
    rw [hF0, sub_zero, sub_zero] at hl
    exact hm.trans hl
  have hBot : Tendsto F atBot atBot := by
    apply tendsto_atBot.2
    intro m
    filter_upwards [eventually_le_atBot (min 0 (m / a))] with t ht
    have hz : t ≤ 0 := ht.trans (min_le_left _ _)
    have hm : a * t ≤ m := by
      simpa only [mul_comm a t] using (le_div_iff₀ ha).mp (ht.trans (min_le_right _ _))
    have hl := hLip t 0 hz
    rw [hF0, zero_sub, zero_sub, mul_neg] at hl
    linarith
  have hCont : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF u).continuousAt
  let T := hMono.orderIsoOfSurjective F (hCont.surjective hTop hBot)
  refine ⟨T, hF0, hLip, fun s => ?_⟩
  apply HasDerivAt.of_local_left_inverse T.symm.continuous.continuousAt (hF (T.symm s))
    (ha.trans_le (hlo _)).ne'
  exact .of_forall T.apply_symm_apply

private def properKernel (R : Smoothing) (d σ : ℝ) : ℝ → ℝ :=
  fun s => R.χ (σ * 4 * s / d) * 4 / d

private theorem properKernel_support (R : Smoothing) {d σ : ℝ} (hd : 0 < d)
    (hσ : σ = 1 ∨ σ = -1) :
    tsupport (properKernel R d σ) ⊆ {s | σ * s ∈ Ioo 0 (d/4)} := by
  let a := fun s : ℝ => σ * 4 * s / d
  have ha : Continuous a := by dsimp only [a]; fun_prop
  have H : tsupport (properKernel R d σ) ⊆ a ⁻¹' tsupport R.χ := by
    apply closure_minimal ?_ (isClosed_closure.preimage ha)
    intro s hs
    by_contra he
    exact hs (by simp [properKernel, a, image_eq_zero_of_notMem_tsupport he])
  intro s hs
  have hk := R.proper.2 (H hs)
  have hLo := (lt_div_iff₀ hd).mp hk.1
  have hHi := (div_lt_iff₀ hd).mp hk.2
  change σ * 4 * s / d ∈ Ioo 0 1 at hk
  change 0 * d < σ * 4 * s at hLo
  change σ * 4 * s < 1 * d at hHi
  change 0 < σ*s ∧ σ*s < d/4
  rcases hσ with rfl | rfl <;> constructor <;> linarith

private theorem properKernel_unit (R : Smoothing) {d σ : ℝ} (hd : 0 < d)
    (hσ : σ = 1 ∨ σ = -1) : bump1 (properKernel R d σ) (d/4) := by
  let A : ℝ := σ * 4 / d
  have hAbs : |A| = 4/d := by
    rcases hσ with rfl | rfl
    · simp [A, abs_of_pos (show 0 < 4 / d by positivity)]
    · simp [A, neg_div, abs_of_pos (show 0 < 4 / d by positivity)]
  have hFormula : properKernel R d σ = fun s => (4/d) * R.χ (A * s) := by
    funext s
    simp only [properKernel, A]
    rw [show σ * 4 * s / d = (σ * 4 / d) * s by ring]
    ring
  refine ⟨fun n => ?_, ?_, fun s => ?_, ?_⟩
  · rw [hFormula]
    have hs := (R.proper.1.1 n).comp (contDiff_const.mul contDiff_id : ContDiff ℝ n (fun s => A * s))
    exact contDiff_const.mul hs
  · intro s hs
    have h := properKernel_support R hd hσ hs
    rcases hσ with rfl | rfl <;> change _ < _ ∧ _ < _ <;> change _ < _ ∧ _ < _ at h <;> constructor <;> linarith [h.1, h.2]
  · rw [hFormula]
    exact mul_nonneg (by positivity) (R.proper.1.2.2.1 _)
  · rw [hFormula, integral_const_mul, Measure.integral_comp_mul_left, R.proper.1.2.2.2]
    simp only [smul_eq_mul, mul_one, abs_inv, hAbs]
    field_simp

/-- The exact marked clock exists whenever the prescribed direction has a
coordinate collar of width d / 2 on which the measured lapse is continuous
and at least 1 / 2. The clock keeps the frozen sampling normalization
and its marks lie in the same physical history. -/
theorem properClock_of_collar (R : Smoothing) {I : Set ℝ} {d : ℝ} {g : Metric4} {p : Four}
    (hd : 0 < d)
    (hcollar : let σ : ℝ := if p.1 + d/2 ∈ I then 1 else -1
      ∀ u ∈ Icc 0 (d/2), p.1 + σ*u ∈ I)
    (hContinuous : let σ : ℝ := if p.1 + d/2 ∈ I then 1 else -1
      ContinuousOn (fun u => Real.sqrt (-g (p.1 + σ*u, p.2) 0 0)) (Icc 0 (d/2)))
    (hMin : let σ : ℝ := if p.1 + d/2 ∈ I then 1 else -1
      ∀ u ∈ Icc 0 (d/2), 1/2 ≤ Real.sqrt (-g (p.1 + σ*u, p.2) 0 0)) :
    Nonempty (Clock R I d g p) := by
  classical
  let σ : ℝ := if p.1 + d/2 ∈ I then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by by_cases h : p.1 + d/2 ∈ I <;> simp [σ, h]
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  let clamp (u : ℝ) := max 0 (min (d/2) u)
  have hClamp (u : ℝ) : clamp u ∈ Icc 0 (d/2) :=
    ⟨le_max_left _ _, max_le (by positivity) (min_le_left _ _)⟩
  let f (u : ℝ) := Real.sqrt (-g (p.1 + σ*u, p.2) 0 0)
  have hClampSelf {u : ℝ} (hu : u ∈ Icc 0 (d/2)) : clamp u = u := by
    change max 0 (min (d/2) u) = u
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hfc : Continuous (f ∘ clamp) := hContinuous.comp_continuous
    (by dsimp only [clamp]; fun_prop) hClamp
  obtain ⟨T, hT0, hT, hDerivative⟩ :=
    positiveTimeOrder (f ∘ clamp) hfc (show 0 < (1/2 : ℝ) by norm_num) (fun u => hMin _ (hClamp u))
  have hInvMem (s : ℝ) (hs : σ*s ∈ Icc 0 (d/4)) : T.symm (σ*s) ∈ Icc 0 (d/2) := by
    have hu : 0 ≤ T.symm (σ*s) := by
      have h : T 0 ≤ T (T.symm (σ*s)) := by simpa only [hT0, OrderIso.apply_symm_apply] using hs.1
      exact T.le_iff_le.mp h
    have ht := hT 0 (T.symm (σ*s)) hu
    rw [sub_zero, OrderIso.apply_symm_apply, hT0, sub_zero] at ht
    exact ⟨hu, by linarith [hs.2]⟩
  let date (s : ℝ) := p.1 + σ * T.symm (σ*s)
  have hInside s (hs : σ*s ∈ Icc 0 (d/4)) : date s ∈ I :=
    hcollar _ (hInvMem _ hs)
  refine ⟨⟨properKernel R d σ, date, properKernel_unit R hd hσ, ?_, fun _ => rfl, ?_, ?_⟩⟩
  · have hInv0 : T.symm 0 = 0 := (congrArg T.symm hT0).symm.trans (T.symm_apply_apply 0)
    simp [date, hInv0]
  · intro s hs
    have hc := hClampSelf (hInvMem s hs)
    have ht := hDerivative (σ*s)
    change HasDerivAt T.symm (f (clamp (T.symm (σ*s))))⁻¹ (σ*s) at ht
    rw [hc] at ht
    have hh := ((ht.comp s ((hasDerivAt_id s).const_mul σ)).const_mul σ).const_add p.1
    refine ⟨hInside s hs, ?_⟩
    change HasDerivAt date (σ * ((f (T.symm (σ*s)))⁻¹ * (σ * 1))) s at hh
    have he : σ * ((f (T.symm (σ*s)))⁻¹ * (σ * 1)) = (f (T.symm (σ*s)))⁻¹ := by
      rw [show σ * ((f (T.symm (σ*s)))⁻¹ * (σ * 1)) =
        (σ * σ) * (f (T.symm (σ*s)))⁻¹ by ring, hσσ, one_mul]
    rw [he] at hh
    exact hh
  · intro s hs
    exact hInside s (Ioo_subset_Icc_self (properKernel_support R hd hσ hs))

/-- At every mark of a sufficiently long closed history, choose the
certified forward or backward collar without moving the marked event. -/
theorem properClock_on_closedHistory (R : Smoothing) {a b d : ℝ} {g : Metric4} {p : Four}
    (hd : 0 < d) (hlen : d ≤ b - a) (hp : p.1 ∈ Icc a b)
    (hg : ContinuousOn (fun t => g (t, p.2) 0 0) (Icc a b))
    (hclose : ∀ t ∈ Icc a b, |g (t, p.2) 0 0 - flat4 0 0| ≤ 3/4) :
    Nonempty (Clock R (Icc a b) d g p) := by
  let σ : ℝ := @ite ℝ (p.1 + d/2 ∈ Icc a b) (Classical.propDecidable _) 1 (-1)
  have hc (u : ℝ) (hu : u ∈ Icc 0 (d/2)) : p.1 + σ*u ∈ Icc a b := by
    by_cases hf : p.1 + d/2 ∈ Icc a b
    · have hs : σ = 1 := by simp only [σ, ite_eq_left hf]
      rw [hs, one_mul]
      exact ⟨by linarith [hp.1, hu.1], by linarith [hf.2, hu.2]⟩
    · have hs : σ = -1 := by simp only [σ, ite_eq_right hf]
      have hgt : b < p.1 + d/2 :=
        lt_of_not_ge fun hle => hf ⟨by linarith [hp.1], hle⟩
      rw [hs, neg_one_mul]
      exact ⟨by linarith [hu.2], by linarith [hp.2, hu.1]⟩
  refine properClock_of_collar (I := Icc a b) (g := g) (p := p) R hd hc ?_ ?_
  · change ContinuousOn (fun u => Real.sqrt (-g (p.1 + σ*u, p.2) 0 0)) (Icc 0 (d/2))
    have hmaps : MapsTo (fun u : ℝ => p.1 + σ*u) (Icc 0 (d/2)) (Icc a b) := fun u hu => hc u hu
    exact (Real.continuous_sqrt.comp_continuousOn hg.neg).comp
      (show ContinuousOn (fun u : ℝ => p.1 + σ*u) _ from by fun_prop) hmaps
  · change ∀ u ∈ Icc 0 (d/2), 1/2 ≤ Real.sqrt (-g (p.1 + σ*u, p.2) 0 0)
    intro u hu
    have ht := (abs_le.mp (hclose _ (hc u hu))).2
    have hFlat : flat4 0 0 = -1 := by norm_num [flat4, assemble]
    rw [hFlat] at ht
    apply (Real.le_sqrt (by norm_num : 0 ≤ (1/2 : ℝ)) (by linarith)).mpr
    nlinarith

end QG.Scalar.Laboratory
