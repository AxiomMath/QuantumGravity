import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Fields.Operators.StrongUnitaryComparison

/-! A signed comparison against a moving column in the domain of the
actual installed wait generator. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open private orbit_graph group_zero from QG.Boson.Propagation
open private response_stone_group response_stone_continuous response_moving_clock_deriv
  from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

variable {c : Constants} (x : Realized c)

private theorem marked_wait_stone : Stone x.D.energy (fun s => x.wait (-c.hbar * s)) := by
  apply stoneOfGroup
  intro s u
  have hPhase : forward c.hbar (-c.hbar * s) = wave s := by
    rw [waveForward c.quantum]
    congr 1
    ring
  rw [Realized.wait, x.D.wait, hPhase]

private theorem marked_wait_as_stone (t : ℝ) :
    x.wait t = x.wait (-c.hbar * (-t / c.hbar)) := by
  congr 1
  field_simp [c.quantum.ne']

theorem marked_wait_strong (v : x.H.E) : Continuous (fun t => x.wait t v) := by
  let U (s : ℝ) := x.wait (-c.hbar * s)
  have hc := (response_stone_continuous (marked_wait_stone x) v).comp
    (show Continuous fun t : ℝ => -t / c.hbar by fun_prop)
  convert hc using 1
  ext t
  exact congrFun (congrArg DFunLike.coe (marked_wait_as_stone x t)) v

theorem marked_wait_zero (v : x.H.E) : x.wait 0 v = v := by
  simpa only [mul_zero] using group_zero (response_stone_group (marked_wait_stone x)) v

/-- The actual wait at scaled time has the energy derivative on its
maximal graph, including at negative dates and scales. -/
theorem marked_wait_orbit_derivative {v a : x.H.E} (ha : Graph x.D.energy.operator v a)
    (L t : ℝ) :
    HasDerivAt (fun s : ℝ => x.wait (L*s) v)
      ((-Complex.I * (L / c.hbar : ℝ)) • x.wait (L*t) a) t := by
  let U (s : ℝ) := x.wait (-c.hbar * s)
  let rate := -L / c.hbar
  have hU := marked_wait_stone x
  have hd := (orbit_graph hU (response_stone_group hU) ha (rate*t)).1.scomp t
    (show HasDerivAt (fun s : ℝ => rate*s) rate t by simpa using (hasDerivAt_id t).const_mul rate)
  have he (s : ℝ) : U (rate*s) = x.wait (L*s) := by
    dsimp [U, rate]
    congr 1
    field_simp [c.quantum.ne']
  change HasDerivAt (fun s => U (rate*s) v) (rate • (Complex.I • U (rate*t) a)) t at hd
  simp only [he] at hd
  simpa only [smul_smul, ← Complex.coe_smul, rate,
    neg_div, Complex.ofReal_neg, mul_neg, neg_mul, mul_comm] using hd

private theorem marked_wait_residual_derivative {p p' a : ℝ → x.H.E} {L t s : ℝ}
    (hp : HasDerivAt p (p' s) s) (ha : Graph x.D.energy.operator (p s) (a s)) :
    HasDerivAt (fun q => x.wait (L*(t-q)) (p q))
      (x.wait (L*(t-s)) (p' s + (Complex.I * (L / c.hbar : ℝ)) • a s)) s := by
  have hd := (marked_wait_orbit_derivative x ha L (t-s)).scomp s
    (show HasDerivAt (fun q : ℝ => t-q) (-1) s by
      simpa using (hasDerivAt_id s).const_sub t)
  have hc (v : x.H.E) : ContinuousAt (fun q : ℝ => x.wait (L * (t-q)) v) s :=
    ((marked_wait_strong x v).comp (by fun_prop)).continuousAt
  have h := response_moving_clock_deriv (fun q => x.wait (L*(t-q))) hc hp hd
  convert h using 1
  rw [map_add, map_smul, neg_mul, neg_smul, neg_smul, one_smul, neg_neg, add_comm]

/-- A comparison column can vary freely along the wait. Only that column
needs to be in the physical energy domain. The identity transports its
actual signed Schrödinger residual by the remaining portion of the wait. -/
theorem marked_wait_duhamel (L r t : ℝ) {p p' a : ℝ → x.H.E}
    (hp : ∀ s ∈ uIcc r t, HasDerivAt p (p' s) s)
    (ha : ∀ s ∈ uIcc r t, Graph x.D.energy.operator (p s) (a s))
    (hi : IntervalIntegrable
      (fun s => x.wait (L*(t-s)) (p' s + (Complex.I * (L / c.hbar : ℝ)) • a s)) volume r t) :
    p t - x.wait (L*(t-r)) (p r) =
      ∫ s in r..t, x.wait (L*(t-s)) (p' s + (Complex.I * (L / c.hbar : ℝ)) • a s) := by
  let F (s : ℝ) := x.wait (L*(t-s)) (p s)
  let R (s : ℝ) := x.wait (L*(t-s)) (p' s + (Complex.I * (L / c.hbar : ℝ)) • a s)
  have hd (s : ℝ) (hs : s ∈ uIcc r t) : HasDerivAt F (R s) s :=
    marked_wait_residual_derivative x (hp s hs) (ha s hs)
  have he : EqOn (deriv F) R (uIcc r t) := fun s hs => (hd s hs).deriv
  have h := intervalIntegral.integral_deriv_eq_sub
    (fun s hs => (hd s hs).differentiableAt)
    (hi.congr (fun s hs => (he (uIoc_subset_uIcc hs)).symm))
  rw [intervalIntegral.integral_congr he] at h
  simpa only [F, sub_self, mul_zero, marked_wait_zero] using h.symm

/-- A uniform moving-column residual bound is sufficient even without
continuity of the residual. Both signs use the same absolute wait span. -/
theorem marked_wait_residual_bound (L r t : ℝ) {p p' a : ℝ → x.H.E} {C : ℝ}
    (hp : ∀ s ∈ uIcc r t, HasDerivAt p (p' s) s)
    (ha : ∀ s ∈ uIcc r t, Graph x.D.energy.operator (p s) (a s))
    (hC : ∀ s ∈ uIcc r t, ‖p' s + (Complex.I * (L / c.hbar : ℝ)) • a s‖ ≤ C) :
    ‖p t - x.wait (L*(t-r)) (p r)‖ ≤ |t-r| * C := by
  let F (s : ℝ) := x.wait (L*(t-s)) (p s)
  have hd (s : ℝ) (hs : s ∈ uIcc r t) : HasDerivAt F
      (x.wait (L*(t-s)) (p' s + (Complex.I * (L / c.hbar : ℝ)) • a s)) s :=
    marked_wait_residual_derivative x (hp s hs) (ha s hs)
  have hb (s : ℝ) (hs : s ∈ uIcc r t) : ‖deriv F s‖ ≤ C := by
    rw [(hd s hs).deriv, LinearIsometryEquiv.norm_map]
    exact hC s hs
  have hBound : ‖F t - F r‖ ≤ |t-r| * C := by
    rcases le_total r t with hrt | htr
    · have hl := norm_image_sub_le_of_norm_deriv_le_segment' (f' := deriv F)
        (fun s hs => (hd s (by rwa [uIcc_of_le hrt])).deriv ▸
          (hd s (by rwa [uIcc_of_le hrt])).hasDerivWithinAt)
        (fun s hs => hb s (by rw [uIcc_of_le hrt]; exact Ico_subset_Icc_self hs))
        t ⟨hrt, le_rfl⟩
      simpa [abs_of_nonneg (sub_nonneg.mpr hrt), mul_comm] using hl
    · have hl := norm_image_sub_le_of_norm_deriv_le_segment' (f' := deriv F)
        (fun s hs => (hd s (by rwa [uIcc_comm r t, uIcc_of_le htr])).deriv ▸
          (hd s (by rwa [uIcc_comm r t, uIcc_of_le htr])).hasDerivWithinAt)
        (fun s hs => hb s (by rw [uIcc_comm, uIcc_of_le htr]; exact Ico_subset_Icc_self hs))
        r ⟨htr, le_rfl⟩
      simpa [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr htr), neg_sub, mul_comm] using hl
  simpa only [F, sub_self, mul_zero, marked_wait_zero] using hBound

end QG.Scalar.Fields
