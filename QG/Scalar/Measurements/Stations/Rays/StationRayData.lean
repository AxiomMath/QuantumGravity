import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Regular compact Cauchy data and their first-order lowering on a radial line. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def StationRayData (t : ℝ) (n : ℕ) (q : ℝ → ℝ) : Prop :=
  ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ r, u (-r) = u r) ∧
    tsupport u ⊆ Ioo (-t) t ∧ ∀ r ≥ (0:ℝ), q r = r^(n+1) * u r

theorem stationRayData_of_compact {t : ℝ} (ht : 0 < t) (n : ℕ) {q : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (hs : tsupport q ⊆ Ioo 0 t) :
    StationRayData t n q := by
  let w (r : ℝ) := q r / r^(n+1)
  let u (r : ℝ) := w r + w (-r)
  have hw : ContDiff ℝ ∞ w := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    by_cases hr : r = 0
    · subst r
      have hOut : (0:ℝ) ∈ (tsupport q)ᶜ := fun h => (hs h).1.false
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hOut] with x hx
      simp [w, image_eq_zero_of_notMem_tsupport hx]
    · exact hq.contDiffAt.div (contDiff_id.pow (n+1)).contDiffAt (pow_ne_zero (n+1) hr)
  refine ⟨u, hw.add (hw.comp contDiff_id.neg), fun r => ?_, ?_, ?_⟩
  · simp only [u, neg_neg, add_comm]
  · have hSupp : tsupport u ⊆ tsupport q ∪ (fun r : ℝ => -r) ⁻¹' tsupport q := by
      apply closure_minimal ?_ ((isClosed_tsupport q).union ((isClosed_tsupport q).preimage continuous_neg))
      intro r hr
      by_contra hOut
      have hRight : q r = 0 := image_eq_zero_of_notMem_tsupport fun h => hOut (Or.inl h)
      have hLeft : q (-r) = 0 := image_eq_zero_of_notMem_tsupport fun h => hOut (Or.inr h)
      exact hr (by simp [u, w, hRight, hLeft])
    intro r hr
    rcases hSupp hr with h | h
    · exact ⟨(neg_lt_zero.mpr ht).trans (hs h).1, (hs h).2⟩
    · have h' : -r ∈ Ioo 0 t := hs h
      exact ⟨by linarith only [h'.2], (neg_pos.mp h'.1).trans ht⟩
  · intro r hr
    have hLeft : q (-r) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => (not_lt_of_ge (neg_nonpos.mpr hr)) (hs h).1)
    rcases hr.eq_or_lt with h | h
    · subst r
      simpa [u, w] using hLeft
    · simp only [u, w, hLeft, zero_div, add_zero]
      exact (mul_div_cancel₀ _ (pow_ne_zero (n+1) h.ne')).symm

theorem stationRayData_lower {t : ℝ} (ht : 0 < t) (n : ℕ) {q p : ℝ → ℝ}
    (hq : StationRayData t (n+1) q) (hp : StationRayData t (n+1) p) :
    ∃ Q P : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ P ∧
      StationRayData t n Q ∧ StationRayData t n P ∧
      ∀ r > (0:ℝ), -deriv Q r + ((n:ℝ)+1)*(Q r/r) = p r ∧
        P r = -deriv q r - ((n:ℝ)+1)*(q r/r) := by
  obtain ⟨u, hu, huEven, huSupp, huRead⟩ := hq
  obtain ⟨v, hv, hvEven, hvSupp, hvRead⟩ := hp
  let f (r : ℝ) := r * v r
  let V (r : ℝ) := ∫ s in r..t, f s
  let U (r : ℝ) := -(2*(n:ℝ)+3) * u r - r * deriv u r
  let Q (r : ℝ) := r^(n+1) * V r
  let P (r : ℝ) := r^(n+1) * U r
  have hf : ContDiff ℝ ∞ f := contDiff_id.mul hv
  have hVD (r : ℝ) : HasDerivAt V (-f r) r :=
    intervalIntegral.integral_hasDerivAt_left (hf.continuous.intervalIntegrable r t)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hV : ContDiff ℝ ∞ V := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun r => (hVD r).differentiableAt, ?_⟩
    rw [show deriv V = fun r => -f r from funext fun r => (hVD r).deriv]
    exact hf.neg
  have hVEven (r : ℝ) : V (-r) = V r := by
    have hOdd (s : ℝ) : f (-s) = -f s := by simp [f, hvEven]
    have hChange := intervalIntegral.integral_comp_neg (f := f) (a := (0:ℝ)) (b := r)
    rw [show (fun s => f (-s)) = fun s => -f s from funext hOdd,
      intervalIntegral.integral_neg, neg_zero,
      intervalIntegral.integral_symm (a := (0:ℝ)) (b := -r)] at hChange
    have hPrimitive := neg_injective hChange.symm
    have hLeft := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.continuous.intervalIntegrable 0 (-r)) (hf.continuous.intervalIntegrable (-r) t)
    have hRight := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.continuous.intervalIntegrable 0 r) (hf.continuous.intervalIntegrable r t)
    dsimp only [V]
    linarith only [hPrimitive, hLeft, hRight]
  have hVSupp : tsupport V ⊆ Ioo (-t) t := by
    have hOut : t ∈ (tsupport v)ᶜ := fun h => (hvSupp h).2.false
    obtain ⟨a,b,htI,hNear⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((isClosed_tsupport v).isOpen_compl.mem_nhds hOut)
    let c := max 0 a
    have hct : c < t := max_lt ht htI.1
    have hOff (r : ℝ) (hr : c < r) : V r = 0 := by
      calc
        V r = ∫ s in r..t, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          have hcs : c < s := (lt_min hr hct).trans_le hs.1
          have hVs : v s = 0 := image_eq_zero_of_notMem_tsupport fun h =>
            hNear ⟨(le_max_right 0 a).trans_lt hcs, (hvSupp h).2.trans htI.2⟩ h
          simp [f, hVs]
        _ = 0 := by simp
    refine (closure_minimal ?_ isClosed_Icc).trans (Icc_subset_Ioo (neg_lt_neg hct) hct)
    intro r hr
    exact ⟨le_of_not_gt (fun h => hr ((hVEven r).symm.trans (hOff (-r) (by linarith only [h])))),
      le_of_not_gt (fun h => hr (hOff r h))⟩
  have huDeriv : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp hu).2
  have hU : ContDiff ℝ ∞ U := (contDiff_const.mul hu).sub (contDiff_id.mul huDeriv)
  have hUEven (r : ℝ) : U (-r) = U r := by
    have hOdd := deriv_comp_neg u r
    rw [show (fun s => u (-s)) = u from funext huEven] at hOdd
    simp only [U, huEven, neg_mul]
    linarith only [congrArg (fun y : ℝ => r*y) hOdd]
  have hUSupp : tsupport U ⊆ Ioo (-t) t := by
    refine (closure_minimal ?_ (isClosed_tsupport u)).trans huSupp
    intro r hr
    by_contra hOut
    have hZero := image_eq_zero_of_notMem_tsupport hOut
    have hDerivZero : deriv u r = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hOut (tsupport_deriv_subset h))
    exact hr (by simp [U, hZero, hDerivZero])
  refine ⟨Q, P, (contDiff_id.pow (n+1)).mul hV, (contDiff_id.pow (n+1)).mul hU,
    ⟨V, hV, hVEven, hVSupp, fun _ _ => rfl⟩, ⟨U, hU, hUEven, hUSupp, fun _ _ => rfl⟩, ?_⟩
  intro r hr
  have hPowQ : HasDerivAt (fun s : ℝ => s^(n+1)) (((n:ℝ)+1)*r^n) r := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one] using
      (hasDerivAt_id' r).fun_pow (n+1)
  have hPowP : HasDerivAt (fun s : ℝ => s^(n+2)) (((n:ℝ)+2)*r^(n+1)) r := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, show n+2-1 = n+1 by omega, mul_one] using
      (hasDerivAt_id' r).fun_pow (n+2)
  have hQDeriv := (hPowQ.mul (hVD r)).deriv
  change deriv Q r = _ at hQDeriv
  have hqDeriv := hPowP.mul ((hu.differentiable (by simp) r).hasDerivAt)
  have hqDeriv' := (hqDeriv.congr_of_eventuallyEq
    (show q =ᶠ[𝓝 r] (fun s : ℝ => s^(n+2) * u s) from
      (show ∀ᶠ s : ℝ in 𝓝 r, 0 < s from Ioi_mem_nhds hr).mono
        (fun s hs => huRead s hs.le))).deriv
  constructor
  · rw [hQDeriv, hvRead r hr.le]
    dsimp only [Q, f]
    simp only [pow_succ]
    field_simp [hr.ne']
    ring
  · rw [hqDeriv', huRead r hr.le]
    dsimp only [P, U]
    simp only [pow_succ]
    field_simp [hr.ne']
    ring

end QG.Scalar.Measurements.Stations
