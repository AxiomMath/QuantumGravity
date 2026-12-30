import QG.Scalar.BlackHoles.Records.Histories.PoweredGuidePoisson
import QG.Scalar.BlackHoles.Records.Histories.PoweredPreterminalMass
import QG.Scalar.BlackHoles.Records.Histories.ThermalRate
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Finite-calendar quadrature and local payments for the installed powered run. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology FourierTransform ContDiff ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.RecordTape Witness
open ScalarModel.BH.Driven (Mesh Smooth Schedule Route massLevel gap τ₀ Lw loadTime
  portTime retTime price guideKernel guideWidth drift Bplus)
open QG.Canonical.BH.Driven

private theorem powerCell_quadrature {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b : ℝ} (hab : a ≤ b) :
    |(b - a) * f a - ∫ x in a..b, f x| ≤
      (b - a) * ∫ x in a..b, |deriv f x| := by
  have hdc : Continuous (deriv f) := hf.continuous_deriv_one
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hint : IntervalIntegrable (fun x => f a - f x) volume a b :=
    (continuous_const.sub hf.continuous).intervalIntegrable _ _
  have he : (b - a) * f a - (∫ x in a..b, f x) = ∫ x in a..b, (f a - f x) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hf.continuous.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
  rw [he]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  rw [show (b - a) * (∫ x in a..b, |deriv f x|) =
    ∫ _ in a..b, (∫ x in a..b, |deriv f x|) from by
      rw [intervalIntegral.integral_const, smul_eq_mul]]
  apply intervalIntegral.integral_mono_on hab (hint.abs) intervalIntegrable_const
  intro x hx
  rw [abs_sub_comm, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => (hdiff y).hasDerivAt) (hdc.intervalIntegrable a x)]
  exact (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
    (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (ae_of_all _ fun _ => abs_nonneg _) (hdc.abs.intervalIntegrable a b))

/-- A finite left-endpoint lattice sum has error at most one period times
the integrated absolute derivative, with the integral over its exact cells. -/
theorem powerLattice_quadrature {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (n : ℕ) :
    |T * (∑ r ∈ Finset.range n, f (a + (r : ℝ) * T)) -
        ∫ x in a..(a + (n : ℝ) * T), f x| ≤
      T * ∫ x in a..(a + (n : ℝ) * T), |deriv f x| := by
  let y (r : ℕ) := a + (r : ℝ) * T
  have h0 : y 0 = a := by simp [y]
  have hstep (r : ℕ) : y (r + 1) - y r = T := by simp [y, Nat.cast_add, add_mul]
  have hmono (r : ℕ) : y r ≤ y (r + 1) := sub_nonneg.mp ((hstep r).symm ▸ hT)
  change |T * (∑ r ∈ Finset.range n, f (y r)) - ∫ x in a..y n, f x| ≤
    T * ∫ x in a..y n, |deriv f x|
  rw [← h0, ← intervalIntegral.sum_integral_adjacent_intervals
    (fun k _ => hf.continuous.intervalIntegrable (y k) (y (k + 1))),
    ← intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => hf.continuous_deriv_one.abs.intervalIntegrable (y k) (y (k + 1))),
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => by
    simpa only [hstep] using powerCell_quadrature hf (hmono r))

private theorem powerCompact_intervalIntegral {f : ℝ → ℝ} {a b L : ℝ}
    (ha : a < -L) (hb : L ≤ b)
    (hs : Function.support f ⊆ Icc (-L) L) :
    (∫ y in a..b, f y) = ∫ y, f y := by
  exact intervalIntegral.integral_eq_integral_of_support_subset (fun y hy =>
    ⟨ha.trans_le ((hs hy).1), ((hs hy).2).trans hb⟩)

private theorem powerReflection_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (u x : ℝ) :
    |deriv (fun v => f (u - v)) x| = |deriv f (u - x)| := by
  have hD := ((hf (u - x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_sub u)).deriv
  simpa only [Function.comp_def, mul_neg, mul_one, abs_neg] using congrArg abs hD

/-- Reflected sampling of a compact pulse with both support margins inside the
finite calendar. The variation integral is on the unshifted pulse. -/
theorem powerLattice_reflected_quadrature {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {T : ℝ} (hT : 0 ≤ T) (a u L : ℝ) (n : ℕ)
    (hleft : L ≤ u - a) (hright : u - (a + (n : ℝ) * T) < -L)
    (hs : Function.support f ⊆ Icc (-L) L)
    (hd : Integrable (fun x => |deriv f x|)) :
    |T * (∑ r : Fin n, f (u - (a + (r.val : ℝ) * T))) - ∫ x, f x| ≤
      T * ∫ x, |deriv f x| := by
  have hcd : ContDiff ℝ 1 (fun v => f (u - v)) :=
    hf.comp (contDiff_const.sub contDiff_id)
  have he := powerLattice_quadrature hcd hT a n
  rw [← Fin.sum_univ_eq_sum_range, intervalIntegral.integral_comp_sub_left] at he
  have horder : u - (a + (n : ℝ) * T) ≤ u - a := by
    have hprod : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT
    linarith
  rw [powerCompact_intervalIntegral hright hleft hs] at he
  have hderiv : (fun x => |deriv (fun v => f (u - v)) x|) =
      fun x => |deriv f (u - x)| :=
    funext (powerReflection_deriv (hf.differentiable (by norm_num)) u)
  rw [hderiv, intervalIntegral.integral_comp_sub_left (f := fun x => |deriv f x|),
    intervalIntegral.integral_of_le horder] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hd (ae_of_all _ fun _ => abs_nonneg _)) hT)

private theorem powerCell_abs_quadrature {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b : ℝ} (hab : a ≤ b) :
    (b - a) * |f a| ≤ (∫ x in a..b, |f x|) + (b - a) * ∫ x in a..b, |deriv f x| := by
  have hdc := hf.continuous_deriv_one
  have hdiff := hf.differentiable (by norm_num)
  have he (z : ℝ) : (b-a) * z = ∫ _ in a..b, z := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [he |f a|, he (∫ x in a..b, |deriv f x|),
    ← intervalIntegral.integral_add (hf.continuous.abs.intervalIntegrable a b) intervalIntegrable_const]
  apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((hf.continuous.abs.intervalIntegrable a b).add intervalIntegrable_const)
  intro x hx
  calc
    |f a| ≤ |f x| + |f a - f x| := by
      simpa only [sub_add_cancel, add_comm |f a - f x|] using abs_add_le (f a - f x) (f x)
    _ ≤ _ := by
      apply add_le_add_right
      rw [abs_sub_comm, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => (hdiff y).hasDerivAt) (hdc.intervalIntegrable a x)]
      exact (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
        (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (ae_of_all _ fun _ => abs_nonneg _) (hdc.abs.intervalIntegrable a b))

private theorem powerLattice_abs_quadrature {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (n : ℕ) :
    T * (∑ r ∈ Finset.range n, |f (a + (r : ℝ) * T)|) ≤
      (∫ x in a..(a + (n : ℝ) * T), |f x|) +
      T * ∫ x in a..(a + (n : ℝ) * T), |deriv f x| := by
  let y (r : ℕ) := a + (r : ℝ) * T
  have h0 : y 0 = a := by simp [y]
  have hstep (r : ℕ) : y (r+1) - y r = T := by simp [y, Nat.cast_add, add_mul]
  have hmono (r : ℕ) : y r ≤ y (r+1) := sub_nonneg.mp ((hstep r).symm ▸ hT)
  change T * (∑ r ∈ Finset.range n, |f (y r)|) ≤
    (∫ x in a..y n, |f x|) + T * ∫ x in a..y n, |deriv f x|
  rw [← h0, ← intervalIntegral.sum_integral_adjacent_intervals
    (fun k _ => hf.continuous.abs.intervalIntegrable (y k) (y (k+1))),
    ← intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => hf.continuous_deriv_one.abs.intervalIntegrable (y k) (y (k+1))),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r _ => by simpa only [hstep] using powerCell_abs_quadrature hf (hmono r)

/-- Reflected absolute lattice mass is bounded by the integral of the
absolute pulse plus one period times its variation. -/
theorem powerLattice_reflected_abs_quadrature {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {T : ℝ} (hT : 0 ≤ T) (a u L : ℝ) (n : ℕ)
    (hleft : L ≤ u - a) (hright : u - (a + (n : ℝ) * T) < -L)
    (hs : Function.support f ⊆ Icc (-L) L)
    (hd : Integrable (fun x => |deriv f x|)) :
    T * (∑ r : Fin n, |f (u - (a + (r.val : ℝ) * T))|) ≤
      (∫ x, |f x|) + T * ∫ x, |deriv f x| := by
  have hcd : ContDiff ℝ 1 (fun v => f (u - v)) := hf.comp (contDiff_const.sub contDiff_id)
  have he := powerLattice_abs_quadrature hcd hT a n
  rw [← Fin.sum_univ_eq_sum_range, intervalIntegral.integral_comp_sub_left (f := fun x => |f x|)] at he
  have horder : u - (a + (n : ℝ) * T) ≤ u - a := by
    have hprod : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT
    linarith
  have hs' : Function.support (fun x => |f x|) ⊆ Icc (-L) L := by
    intro x hx
    exact hs (by change f x ≠ 0; exact fun hz => hx (abs_eq_zero.mpr hz))
  rw [powerCompact_intervalIntegral hright hleft hs'] at he
  have hderiv : (fun x => |deriv (fun v => f (u - v)) x|) = fun x => |deriv f (u - x)| :=
    funext (powerReflection_deriv (hf.differentiable (by norm_num)) u)
  rw [hderiv, intervalIntegral.integral_comp_sub_left (f := fun x => |deriv f x|),
    intervalIntegral.integral_of_le horder] at he
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hd (ae_of_all _ fun _ => abs_nonneg _)) hT) _)

section Calendar

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- Retarded date of slot `i` in the first lattice cell, including the
canonical shift of three flight widths. -/
def powerSlotEpoch (i : Fin t.slots) : ℝ :=
  loadTime R + 3 + ((i.val : ℝ) + 1) * τ₀ d * R / t.slots + 3 * Lw d R

theorem retTime_thermalRoundPort (r : Fin t.rounds) (i : Fin t.slots) :
    retTime t (thermalRoundPort t r i) =
      powerSlotEpoch t i + (r.val : ℝ) * (τ₀ d * R) := by
  have hs : (t.slots : ℝ) ≠ 0 := by exact_mod_cast t.nonempty.ne'
  unfold retTime portTime Schedule.date powerSlotEpoch
  rw [thermalRoundPort_val, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

/-- Every physical port occurs once in the slot-first finite lattice. -/
theorem powerPorts_sum_by_slot (g : t.Port → ℝ) :
    (∑ l, g l) = ∑ i : Fin t.slots, ∑ r : Fin t.rounds, g (thermalRoundPort t r i) := by
  let e : Fin t.rounds × Fin t.slots ≃ t.Port :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm t.rounds t.slots))
  rw [← e.sum_comp g, Fintype.sum_prod_type]
  change (∑ r : Fin t.rounds, ∑ i : Fin t.slots, g (thermalRoundPort t r i)) = _
  exact Finset.sum_comm

theorem powerSlotEpoch_le (hT : 0 ≤ τ₀ d * R) (i : Fin t.slots) :
    powerSlotEpoch t i ≤ loadTime R + 3 + τ₀ d * R + 3 * Lw d R := by
  have hs : 0 < (t.slots : ℝ) := by exact_mod_cast t.nonempty
  have hi : (i.val : ℝ) + 1 ≤ t.slots := by exact_mod_cast i.isLt
  have hle : ((i.val : ℝ) + 1) * τ₀ d * R / t.slots ≤ τ₀ d * R := by
    rw [div_le_iff₀ hs, mul_assoc]
    exact mul_le_mul_of_nonneg_right hi hT |>.trans_eq (mul_comm _ _)
  unfold powerSlotEpoch
  linarith

theorem powerSlotEnd_ge (hR : 0 < R) (i : Fin t.slots) :
    t.endDate * R ^ 3 + 3 + 3 * Lw d R ≤
      powerSlotEpoch t i + (t.rounds : ℝ) * (τ₀ d * R) := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  have hτ : 0 < τ₀ d := by unfold τ₀; positivity
  have hr : (t.endDate - 120) * R ^ 2 / τ₀ d ≤ t.rounds :=
    (Nat.le_ceil _).trans (by exact_mod_cast t.floorRounds)
  rw [div_le_iff₀ hτ] at hr
  have hround := mul_le_mul_of_nonneg_right hr hR.le
  have hoff : 0 ≤ ((i.val : ℝ) + 1) * τ₀ d * R / t.slots := by positivity
  unfold powerSlotEpoch loadTime
  nlinarith

end Calendar

private theorem power_tsupport_iteratedDeriv {f : ℝ → ℝ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using Set.Subset.rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private theorem power_integral_iteratedDeriv_succ {f : ℝ → ℝ}
    (hc : ∀ n : ℕ, ContDiff ℝ n f) {L : ℝ} (hL : 0 ≤ L)
    (hs : tsupport f ⊆ Icc (-L) L) (n : ℕ) :
    ∫ x, iteratedDeriv (n + 1) f x = 0 := by
  let a := -L - 1
  let b := L + 1
  have ha : a < -L := by dsimp [a]; linarith
  have hb : L < b := by dsimp [b]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hs' (k : ℕ) : Function.support (iteratedDeriv k f) ⊆ Icc (-L) L :=
    subset_closure.trans ((power_tsupport_iteratedDeriv k).trans hs)
  have hzero (x : ℝ) (hx : x ∉ Icc (-L) L) : iteratedDeriv n f x = 0 := by
    by_contra hn
    exact hx (hs' n hn)
  have hcont := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hc (n + 1))).2
  rw [← powerCompact_intervalIntegral ha hb.le (hs' (n + 1)), iteratedDeriv_succ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ((hcont.differentiable (by norm_num)) x).hasDerivAt)
      (hcont.continuous_deriv_one.intervalIntegrable a b),
    hzero a (fun h => ha.not_ge h.1), hzero b (fun h => hb.not_ge h.2), sub_zero]

section Kernel

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
variable (a : Smooth Q.route)

private theorem power_radius_pos (h : R ≥ A.first) : 0 < R := (zero_lt_one.trans A.floor).trans_le h

private theorem power_period_pos (hR : 0 < R) : 0 < τ₀ d * R := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  unfold τ₀
  positivity

private theorem poweredKernel_contDiff (l : Q.timing.Port) (n : ℕ) :
    ContDiff ℝ n (Canonical.BH.Driven.K (Q := Q) a l) := by
  unfold Canonical.BH.Driven.K
  exact ((guideKernel_contDiff Q.route l (power_radius_pos h) n).mul
    ((a.edges.2.1 n).comp (contDiff_id.div_const _))).div_const _

private theorem poweredKernel_tsupport (l : Q.timing.Port) :
    tsupport (Canonical.BH.Driven.K (Q := Q) a l) ⊆ Icc (-Lw d R) (Lw d R) := by
  have hs : Function.support (Canonical.BH.Driven.K (Q := Q) a l) ⊆ tsupport (windowedGuide a l) := by
    intro x hx
    apply subset_closure
    change windowedGuide a l x ≠ 0
    intro hz
    exact hx (by
      change windowedGuide a l x / (∫ s, windowedGuide a l s) = 0
      rw [hz, zero_div])
  exact (closure_minimal hs (isClosed_tsupport _)).trans
    (windowedGuide_tsupport a l (power_radius_pos h))

private theorem poweredKernel_normalized (l : Q.timing.Port)
    (hg : ∀ v, 0 ≤ Q.route.g v) (hzero : 0 < Q.route.g 0) :
    ∫ v, Canonical.BH.Driven.K (Q := Q) a l v = 1 := by
  have hpos := windowedGuide_integral_pos a l (power_radius_pos h) hg hzero
  change (∫ v, windowedGuide a l v / (∫ s, windowedGuide a l s)) = 1
  rw [integral_div, div_self hpos.ne']

private theorem poweredKernel_variation_integrable (l : Q.timing.Port) (n : ℕ) :
    Integrable (fun v => |iteratedDeriv (n + 1) (Canonical.BH.Driven.K (Q := Q) a l) v|) := by
  have hc := (poweredKernel_contDiff a l (n + 1)).continuous_iteratedDeriv' (n + 1)
  have hs := (power_tsupport_iteratedDeriv (f := Canonical.BH.Driven.K (Q := Q) a l) (n + 1)).trans
    (poweredKernel_tsupport a l)
  have hcompact : HasCompactSupport
      (iteratedDeriv (n + 1) (Canonical.BH.Driven.K (Q := Q) a l)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  exact hc.abs.integrable_of_hasCompactSupport hcompact.abs

private theorem poweredKernel_round_eq (r₀ r₁ : Fin Q.timing.rounds) (j : Fin Q.timing.slots) :
    Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j) =
      Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₁ j) := by
  have hp : price Q.timing (thermalRoundPort Q.timing r₀ j) =
      price Q.timing (thermalRoundPort Q.timing r₁ j) := by
    simp only [price, Schedule.freq, thermalRoundPort_index]
  have hkernel : guideKernel Q.route (thermalRoundPort Q.timing r₀ j) =
      guideKernel Q.route (thermalRoundPort Q.timing r₁ j) := by
    funext v
    simp only [guideKernel, hp]
  funext v
  simp only [Canonical.BH.Driven.K, hkernel]

/-- On the actual slot calendar, each power jet is a translate of the same
normalized kernel. Its lattice mass is one at order zero and zero at
positive order, up to the period times variation. -/
theorem poweredKernel_slot_quadrature (r₀ : Fin Q.timing.rounds)
    (j : Fin Q.timing.slots) (u : ℝ) (n : ℕ)
    (hg : ∀ v, 0 ≤ Q.route.g v) (hzero : 0 < Q.route.g 0)
    (hbegin : loadTime R + 3 + τ₀ d * R + 4 * Lw d R ≤ u)
    (hend : u < Q.timing.endDate * R ^ 3 + 3 + 2 * Lw d R) :
    |(τ₀ d * R) * (∑ r' : Fin Q.timing.rounds,
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r' j)) u) -
      (if n = 0 then 1 else 0)| ≤
      (τ₀ d * R) *
        ∫ v, |iteratedDeriv (n + 1) (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v| := by
  let g := Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)
  have hR := power_radius_pos h
  have hT := power_period_pos (d := d) hR
  have hgc (k : ℕ) : ContDiff ℝ k g := poweredKernel_contDiff a _ k
  have hg₁ := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hgc (n + 1))).2
  have hsup : tsupport g ⊆ Icc (-Lw d R) (Lw d R) := poweredKernel_tsupport a _
  have hsup' : Function.support (iteratedDeriv n g) ⊆ Icc (-Lw d R) (Lw d R) :=
    subset_closure.trans ((power_tsupport_iteratedDeriv n).trans hsup)
  have hint : (∫ v, iteratedDeriv n g v) = if n = 0 then 1 else 0 := by
    cases n with
    | zero =>
      simpa only [iteratedDeriv_zero, ↓reduceIte] using poweredKernel_normalized a _ hg hzero
    | succ n =>
      simpa only [Nat.succ_ne_zero, ↓reduceIte] using
        power_integral_iteratedDeriv_succ hgc (Real.rpow_nonneg hR.le _) hsup n
  have hd : Integrable (fun v => |deriv (iteratedDeriv n g) v|) := by
    rw [← iteratedDeriv_succ]
    exact poweredKernel_variation_integrable a _ n
  have hleft : Lw d R ≤ u - powerSlotEpoch Q.timing j := by
    linarith [powerSlotEpoch_le Q.timing hT.le j]
  have hright : u - (powerSlotEpoch Q.timing j + (Q.timing.rounds : ℝ) * (τ₀ d * R)) <
      -Lw d R := by
    linarith [powerSlotEnd_ge Q.timing hR j]
  have he := powerLattice_reflected_quadrature hg₁ hT.le (powerSlotEpoch Q.timing j)
    u (Lw d R) Q.timing.rounds hleft hright hsup' hd
  rw [hint, ← iteratedDeriv_succ] at he
  have hterm (r' : Fin Q.timing.rounds) :
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r' j)) u =
        iteratedDeriv n g (u - (powerSlotEpoch Q.timing j + (r'.val : ℝ) * (τ₀ d * R))) := by
    unfold shiftedPaymentKernel
    rw [poweredKernel_round_eq a r' r₀ j, retTime_thermalRoundPort,
      iteratedDeriv_comp_sub_const]
  simpa only [hterm] using he

/-- Physical thermal payment at a frozen normalized mass, on the actual port. -/
def frozenPowerPayment (t : Schedule F d R s₀) (y : ℝ) (l : t.Port) : ℝ :=
  -frozenThermalContact t y l / R

private theorem frozenPowerPayment_round_eq (t : Schedule F d R s₀) (y : ℝ)
    (r₀ r₁ : Fin t.rounds) (j : Fin t.slots) :
    frozenPowerPayment t y (thermalRoundPort t r₀ j) =
      frozenPowerPayment t y (thermalRoundPort t r₁ j) := by
  simp only [frozenPowerPayment, frozenThermalContact, Schedule.freq, Schedule.lineAt,
    thermalRoundPort_index]

private theorem frozenPowerPayment_sum (t : Schedule F d R s₀)
    (r₀ : Fin t.rounds) (y : ℝ) (hR : 0 < R) :
    ((∑ j : Fin t.slots, frozenPowerPayment t y (thermalRoundPort t r₀ j)) / (τ₀ d * R)) =
      frozenRoundDrift d F R y / R ^ 2 := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  have hτ : 0 < τ₀ d := by unfold τ₀; positivity
  unfold frozenPowerPayment
  rw [← Finset.sum_div, Finset.sum_neg_distrib, frozenThermalRound_eq]
  simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
  unfold frozenRoundDrift
  field_simp

private theorem abs_sum_mul_sub_le {I : Type*} [Fintype I] (a b k : I → ℝ) :
    |(∑ i, a i * k i) - ∑ i, b i * k i| ≤ ∑ i, |a i - b i| * |k i| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← sub_mul, abs_mul]

private theorem poweredKernel_shifted_smooth (l : Q.timing.Port) (n : ℕ) :
    ContDiff ℝ n (shiftedPaymentKernel Q a l) :=
  (poweredKernel_contDiff a l n).comp (contDiff_id.sub contDiff_const)

private theorem historyPower_jet_as_sum (n : ℕ) (u : ℝ) :
    iteratedDeriv n (clockHistoryLatePower Q r a) u =
      ∑ l, clockHistoryPortPayment Q r l *
        iteratedDeriv n (shiftedPaymentKernel Q a l) u := by
  have he : clockHistoryLatePower Q r a = ∑ l,
      (fun v => shiftedPaymentKernel Q a l v * clockHistoryPortPayment Q r l) := by
    funext v
    simp only [clockHistoryLatePower, weightedHistoryPayment, Finset.sum_apply]
  rw [he, iteratedDeriv_sum (fun l _ =>
    ((poweredKernel_shifted_smooth a l n).mul contDiff_const).contDiffAt)]
  exact Finset.sum_congr rfl fun l _ => by
    rw [iteratedDeriv_mul_const_field, mul_comm]

/-- Finite powered-clock jet comparison with the frozen thermal round.
The first sum contains the local payment discrepancy and the second sum
contains only guide variation and frozen prices. -/
theorem clockHistoryLatePower_frozen_error (r₀ : Fin Q.timing.rounds)
    (u y : ℝ) (n : ℕ) (hg : ∀ v, 0 ≤ Q.route.g v) (hzero : 0 < Q.route.g 0)
    (hbegin : loadTime R + 3 + τ₀ d * R + 4 * Lw d R ≤ u)
    (hend : u < Q.timing.endDate * R ^ 3 + 3 + 2 * Lw d R) :
    |iteratedDeriv n (clockHistoryLatePower Q r a) u -
      (if n = 0 then frozenRoundDrift d F R y / R ^ 2 else 0)| ≤
      (∑ l, |clockHistoryPortPayment Q r l - frozenPowerPayment Q.timing y l| *
        |iteratedDeriv n (shiftedPaymentKernel Q a l) u|) +
      ∑ j : Fin Q.timing.slots,
        |frozenPowerPayment Q.timing y (thermalRoundPort Q.timing r₀ j)| *
        ∫ v, |iteratedDeriv (n + 1)
          (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v| := by
  let T := τ₀ d * R
  let k (l : Q.timing.Port) := iteratedDeriv n (shiftedPaymentKernel Q a l) u
  let P := frozenPowerPayment Q.timing y
  let ref := if n = 0 then (1 : ℝ) else 0
  have hR := power_radius_pos h
  have hT : 0 < T := power_period_pos (d := d) hR
  have hslot (j : Fin Q.timing.slots) :
      |(∑ r' : Fin Q.timing.rounds, k (thermalRoundPort Q.timing r' j)) - ref / T| ≤
        ∫ v, |iteratedDeriv (n + 1)
          (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v| := by
    have he := poweredKernel_slot_quadrature a r₀ j u n hg hzero hbegin hend
    change |T * (∑ r', k (thermalRoundPort Q.timing r' j)) - ref| ≤ _ at he
    have hfactor : T * |(∑ r' : Fin Q.timing.rounds, k (thermalRoundPort Q.timing r' j)) -
        ref / T| = |T * (∑ r', k (thermalRoundPort Q.timing r' j)) - ref| := by
      calc
        _ = |T * ((∑ r', k (thermalRoundPort Q.timing r' j)) - ref / T)| := by
          rw [abs_mul, abs_of_pos hT]
        _ = _ := by rw [mul_sub, mul_div_cancel₀ _ hT.ne']
    exact le_of_mul_le_mul_left (hfactor.trans_le he) hT
  have htarget : (if n = 0 then frozenRoundDrift d F R y / R ^ 2 else 0) =
      ∑ j : Fin Q.timing.slots, P (thermalRoundPort Q.timing r₀ j) * (ref / T) := by
    by_cases hn : n = 0
    · simp only [ref, hn, ↓reduceIte, one_div, ← div_eq_mul_inv, ← Finset.sum_div]
      exact (frozenPowerPayment_sum Q.timing r₀ y hR).symm
    · simp [ref, hn]
  have hfrozen : (∑ l, P l * k l) = ∑ j : Fin Q.timing.slots,
      P (thermalRoundPort Q.timing r₀ j) * ∑ r' : Fin Q.timing.rounds,
        k (thermalRoundPort Q.timing r' j) := by
    rw [powerPorts_sum_by_slot Q.timing]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r' _ => by
      dsimp only [P]
      rw [frozenPowerPayment_round_eq Q.timing y r' r₀ j]
  have he : |(∑ l, P l * k l) -
      (if n = 0 then frozenRoundDrift d F R y / R ^ 2 else 0)| ≤
      ∑ j : Fin Q.timing.slots, |P (thermalRoundPort Q.timing r₀ j)| *
        ∫ v, |iteratedDeriv (n + 1)
          (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v| := by
    rw [hfrozen, htarget, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hslot j) (abs_nonneg _)
  rw [historyPower_jet_as_sum]
  exact (abs_sub_le _ (∑ l, P l * k l) _).trans
    (add_le_add (abs_sum_mul_sub_le _ _ _) he)

variable (V : Run Q r)

/-- One installed channel charge, the local weighted clock-payment error,
guide quadrature, and the thermal rate error bound the scaled power jet. -/
theorem installedLatePower_scaled_error (r₀ : Fin Q.timing.rounds)
    (u y p₀ : ℝ) (n : ℕ) (hg : ∀ v, 0 ≤ Q.route.g v) (hzero : 0 < Q.route.g 0)
    (hbegin : loadTime R + 3 + τ₀ d * R + 4 * Lw d R ≤ u)
    (hend : u < Q.timing.endDate * R ^ 3 + 3 + 2 * Lw d R)
    (W : Canonical.GuideOffset.Window Q.radiation ε)
    (D : Channel Letters Q.tape.H) (hD : offsetAverage V.inverse Q.dial D.pull)
    {e E G bpay bquad brate : ℝ} (he : ErrorLE V.read.record.pull D.pull e)
    (hE : 0 < E) (hG : 0 < G) (hstart : massLevel d R Q.start ≤ E)
    (hcap : ∀ s : Q.tape.String,
      ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re ≠ 0 →
      (∑ l, payment Q l s) ≤ E)
    (hweight : ∀ l, |iteratedDeriv n (shiftedPaymentKernel Q a l) u| ≤ G)
    (hpay : (∑ l, |clockHistoryPortPayment Q r l - frozenPowerPayment Q.timing y l| *
        |iteratedDeriv n (shiftedPaymentKernel Q a l) u|) ≤ bpay)
    (hquad : (∑ j : Fin Q.timing.slots,
        |frozenPowerPayment Q.timing y (thermalRoundPort Q.timing r₀ j)| *
        ∫ v, |iteratedDeriv (n + 1)
          (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v|) ≤ bquad)
    (hrate : |frozenRoundDrift d F R y - p₀| ≤ brate) :
    |R ^ 2 * iteratedDeriv n (latePower V a) u - (if n = 0 then p₀ else 0)| ≤
      R ^ 2 * (G * E * e + bpay + bquad) + (if n = 0 then brate else 0) := by
  have hclock := (clockHistoryLatePower_frozen_error (r := r) a r₀ u y n
    hg hzero hbegin hend).trans (add_le_add hpay hquad)
  have hchannel := latePower_jet_history_error V a W D hD he hE hstart hcap n u hG hweight
  let ref := if n = 0 then frozenRoundDrift d F R y / R ^ 2 else 0
  have he₁ : |iteratedDeriv n (latePower V a) u - ref| ≤ G * E * e + (bpay + bquad) :=
    (abs_sub_le _ (iteratedDeriv n (clockHistoryLatePower Q r a) u) _).trans
      (add_le_add hchannel hclock)
  have hR := power_radius_pos h
  have href : R ^ 2 * ref = if n = 0 then frozenRoundDrift d F R y else 0 := by
    by_cases hn : n = 0
    · simp only [ref, hn, ↓reduceIte, mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne')]
    · simp [ref, hn]
  have hscaled : |R ^ 2 * iteratedDeriv n (latePower V a) u - R ^ 2 * ref| ≤
      R ^ 2 * (G * E * e + bpay + bquad) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg R), add_assoc]
    exact mul_le_mul_of_nonneg_left he₁ (sq_nonneg R)
  refine (abs_sub_le _ (R ^ 2 * ref) _).trans (add_le_add hscaled ?_)
  rw [href]
  by_cases hn : n = 0
  · simpa only [hn, ↓reduceIte] using hrate
  · simp [hn]

/-- The scaled order-zero estimate implies strict physical power whenever
its error is below a positive lower bound for the reference. -/
theorem latePower_pos_of_scaled_error {u α z zmax err : ℝ}
    (hα : 0 < α) (hz : 0 < z) (hzmax : z ≤ zmax)
    (herr : err < α / zmax ^ 2)
    (hpow : |R ^ 2 * latePower V a u - α / z ^ 2| ≤ err) :
    0 < latePower V a u := by
  have hmono : α / zmax ^ 2 ≤ α / z ^ 2 :=
    div_le_div_of_nonneg_left hα.le (sq_pos_of_pos hz)
      (pow_le_pow_left₀ hz.le hzmax 2)
  have hscaled : 0 < R ^ 2 * latePower V a u := by
    linarith only [herr, hmono, (abs_le.mp hpow).1]
  exact pos_of_mul_pos_right hscaled (sq_nonneg R)

end Kernel

/-- The two finite-calendar support margins hold on every compact scaled
interval strictly after 120 and contained in the live schedule. -/
theorem poweredInteriorCalendar_eventually (d : Mesh) {X Y : ℝ} (hX : 120 < X) :
    ∀ᶠ R : ℝ in atTop, ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀),
      Y ≤ t.endDate → ∀ y ∈ Icc X Y,
        loadTime R + 3 + τ₀ d * R + 4 * Lw d R ≤ y * R ^ 3 ∧
        y * R ^ 3 < t.endDate * R ^ 3 + 3 + 2 * Lw d R := by
  have h₁ : Tendsto (fun R : ℝ => (3 : ℝ) / R ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have h₂ : Tendsto (fun R : ℝ => τ₀ d / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have h₃ : Tendsto (fun R : ℝ => (4 : ℝ) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl : Tendsto (fun R : ℝ => 3 / R ^ 3 + τ₀ d / R ^ 2 + 4 / R) atTop (𝓝 0) := by
    simpa only [add_zero] using (h₁.add h₂).add h₃
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hl.eventually (gt_mem_nhds (sub_pos.mpr hX))] with R hR hs F s₀ t ht y hy
  have hpos := zero_lt_one.trans_le hR
  have hL : Lw d R ≤ R ^ 2 := by
    have hζ := d.positive.2.2.1.2
    unfold Lw
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR (by push_cast; linarith only [hζ])
  constructor
  · have hc : (3 / R ^ 3 + τ₀ d / R ^ 2 + 4 / R) * R ^ 3 =
        3 + τ₀ d * R + 4 * R ^ 2 := by field_simp
    have he := mul_le_mul_of_nonneg_right (le_of_lt hs) (pow_nonneg hpos.le 3)
    have hxy := mul_le_mul_of_nonneg_right hy.1 (pow_nonneg hpos.le 3)
    rw [hc] at he
    unfold loadTime
    linarith only [he, hxy, hL]
  · have he := mul_le_mul_of_nonneg_right (hy.2.trans ht) (pow_nonneg hpos.le 3)
    have hL₀ : 0 ≤ Lw d R := Real.rpow_nonneg hpos.le _
    linarith only [he, hL₀]

section GuideEnvelope

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀}

/-- The actual frequency amplitude, translated by the port price before
taking its Fourier transform. -/
def powerCenteredGuide (L : Route t) (l : t.Port) (p : ℝ) : ℂ :=
  ((Real.sqrt ((p + price t l) / price t l) * Real.sqrt (guideWidth d R) *
    L.g (guideWidth d R * p)) : ℝ)

private theorem power_cis_add (u v : ℝ) : cis (u + v) = cis u * cis v := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Removing the carrier phase preserves the squared guide amplitude exactly. -/
theorem guideKernel_eq_centered (L : Route t) (l : t.Port) (v : ℝ) :
    guideKernel L l v = ‖Bplus (powerCenteredGuide L l) (-v)‖ ^ 2 := by
  let q := price t l
  let f : ℝ → ℂ := fun p => (Real.sqrt (p / q) : ℂ) * (Real.sqrt (guideWidth d R) : ℂ) *
    (L.g (guideWidth d R * (p - q)) : ℂ)
  change ‖Bplus f (-v)‖ ^ 2 = _
  have hshift : Bplus f (-v) = cis (-v * q) * Bplus (powerCenteredGuide L l) (-v) := by
    unfold Bplus
    rw [← integral_add_right_eq_self (fun p => cis (-v * p) * f p) q, ← mul_div_assoc,
      ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      dsimp only
      rw [mul_add, power_cis_add, mul_comm (cis (-v * p)), mul_assoc]
      simp only [f, add_sub_cancel_right, powerCenteredGuide, q, Complex.ofReal_mul]
  rw [hshift, norm_mul, show ‖cis (-v * q)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]

private theorem powerCenteredGuide_support (L : Route t) (l : t.Port) (hR : 0 < R) :
    tsupport (powerCenteredGuide L l) ⊆ Icc (-(guideWidth d R)⁻¹) (guideWidth d R)⁻¹ := by
  have hW : 0 < guideWidth d R := Real.rpow_pos_of_pos hR _
  refine closure_minimal ?_ isClosed_Icc
  intro p hp
  have hne : L.g (guideWidth d R * p) ≠ 0 := by
    intro hz
    exact hp (by simp [powerCenteredGuide, hz])
  have hp' := L.guide.2.2.2 (subset_closure hne)
  rw [← one_div]
  exact ⟨by rw [← neg_div, div_le_iff₀ hW, mul_comm]; exact hp'.1.le,
    by rw [le_div_iff₀ hW, mul_comm]; exact hp'.2.le⟩

private theorem powerCenteredGuide_contDiff (L : Route t) (l : t.Port) (hR : 0 < R)
    (hprice : 1 < guideWidth d R * price t l) :
    ContDiff ℝ ∞ (powerCenteredGuide L l) := by
  let q := price t l
  let W := guideWidth d R
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hq : 0 < q := pos_of_mul_pos_right (zero_lt_one.trans hprice) hW.le
  have hmargin : W⁻¹ < q := by
    rw [← one_div, div_lt_iff₀ hW, mul_comm]
    exact hprice
  have hg : ContDiff ℝ ∞ (fun p : ℝ => L.g (W * p)) := by
    have hinfty : ContDiff ℝ ∞ L.g := contDiff_infty.mpr L.guide.1
    exact hinfty.comp (contDiff_const.mul contDiff_id)
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : -q < p
  · have hs : ContDiffAt ℝ ∞ (fun x : ℝ => Real.sqrt ((x + q) / q)) p :=
      ((contDiff_id.add contDiff_const).div_const q).contDiffAt.sqrt
        (ne_of_gt (div_pos (by simpa only [id_eq] using (neg_lt_iff_pos_add.mp hp)) hq))
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p ((hs.mul contDiffAt_const).mul hg.contDiffAt)
  · have hnear : Iio (-W⁻¹) ∈ 𝓝 p := Iio_mem_nhds ((le_of_not_gt hp).trans_lt (neg_lt_neg hmargin))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with x hx
    by_contra hne
    have hx' : x ∈ tsupport (powerCenteredGuide L l) := subset_closure hne
    exact (not_lt_of_ge (powerCenteredGuide_support L l hR hx').1) hx

private theorem powerBplus_eq_fourier (f : ℝ → ℂ) :
    Bplus f = fun x => 𝓕 f (-x / (2 * Real.pi)) / Real.sqrt (2 * Real.pi) := by
  funext x
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold Bplus
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [smul_eq_mul]
  congr 1
  unfold cis
  apply congrArg Complex.exp
  have ha : -2 * Real.pi * p * (-x / (2 * Real.pi)) = x * p := by
    field_simp [Real.pi_ne_zero]
  rw [ha, mul_comm]

private theorem powerBplus_plancherel {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun v => ‖Bplus f (-v)‖ ^ 2) ∧
      (∫ v, ‖Bplus f (-v)‖ ^ 2) = ∫ p, ‖f p‖ ^ 2 := by
  let H := hc.toSchwartzMap hf
  let τ := 2 * Real.pi
  have hτ : 0 < τ := by unfold τ; positivity
  have hrepr : (fun v => ‖Bplus f (-v)‖ ^ 2) =
      fun v => ‖𝓕 H (τ⁻¹ * v)‖ ^ 2 / τ := by
    funext v
    rw [powerBplus_eq_fourier]
    dsimp only
    rw [neg_neg, div_eq_inv_mul v, norm_div, div_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hτ.le]
    rw [SchwartzMap.fourier_coe]
    rfl
  have hI : Integrable (fun v => ‖𝓕 H v‖ ^ 2) := by
    exact (memLp_two_iff_integrable_sq (𝓕 H).continuous.norm.aestronglyMeasurable).mp
      ((𝓕 H).memLp 2 volume).norm
  rw [hrepr]
  refine ⟨(hI.comp_smul (inv_ne_zero hτ.ne')).div_const τ, ?_⟩
  rw [integral_div, Measure.integral_comp_mul_left (fun y => ‖𝓕 H y‖ ^ 2), inv_inv, abs_of_pos hτ, smul_eq_mul,
    mul_comm τ, mul_div_cancel_right₀ _ hτ.ne']
  exact SchwartzMap.integral_norm_sq_fourier H

private theorem powerBplus_hasDerivAt {f : ℝ → ℂ} (hi : Integrable f)
    (hm : Integrable (fun p : ℝ => p • f p)) (v : ℝ) :
    HasDerivAt (fun u => Bplus f (-u))
      (Bplus (fun p : ℝ => (-Complex.I * (p : ℂ)) * f p) (-v)) v := by
  let τ := 2 * Real.pi
  have hτ : 0 < τ := by unfold τ; positivity
  have hscale : HasDerivAt (fun x : ℝ => x / τ) τ⁻¹ v := by
    simpa only [one_div, id_eq] using (hasDerivAt_id v).div_const τ
  have hd := ((Real.hasDerivAt_fourier hi hm (v / τ)).scomp v hscale).div_const
    (Real.sqrt τ : ℂ)
  simp only [Function.comp_def, powerBplus_eq_fourier, neg_neg] at hd ⊢
  convert hd using 1
  congr 1
  rw [Complex.real_smul, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only
  simp only [smul_eq_mul, Complex.ofReal_inv, τ, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem powerBplus_sq_deriv_le {f : ℝ → ℂ} (hi : Integrable f)
    (hm : Integrable (fun p : ℝ => p • f p)) (v : ℝ) :
    |deriv (fun u => ‖Bplus f (-u)‖ ^ 2) v| ≤
      2 * ‖Bplus f (-v)‖ * ‖Bplus (fun p : ℝ => (-Complex.I * (p : ℂ)) * f p) (-v)‖ := by
  let z := Bplus f (-v)
  let dz := Bplus (fun p : ℝ => (-Complex.I * (p : ℂ)) * f p) (-v)
  have hD := powerBplus_hasDerivAt hi hm v
  have hRe := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt v hD)
  have hIm := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt v hD)
  have h := (hRe.mul hRe).add (hIm.mul hIm)
  have he : (fun u => ‖Bplus f (-u)‖ ^ 2) =
      fun u => (Complex.reCLM (Bplus f (-u))) * (Complex.reCLM (Bplus f (-u))) +
        (Complex.imCLM (Bplus f (-u))) * (Complex.imCLM (Bplus f (-u))) := by
    funext u
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  have hh := h.deriv
  change deriv (fun u => (Complex.reCLM (Bplus f (-u))) * (Complex.reCLM (Bplus f (-u))) +
    (Complex.imCLM (Bplus f (-u))) * (Complex.imCLM (Bplus f (-u)))) v = _ at hh
  rw [he, hh]
  change |dz.re * z.re + z.re * dz.re + (dz.im * z.im + z.im * dz.im)| ≤ 2 * ‖z‖ * ‖dz‖
  have he' : dz.re * z.re + z.re * dz.re + (dz.im * z.im + z.im * dz.im) =
      2 * (z * (star dz)).re := by simp [Complex.mul_re]; ring
  rw [he', abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star]))
    (by norm_num)

private theorem powerIntegrable_sq {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun p => ‖f p‖ ^ (2 : ℕ)) := by
  have hc : Continuous (fun p => ‖f p‖ ^ (2 : ℕ)) := hf.norm.pow 2
  have hcomp : HasCompactSupport (fun p => ‖f p‖ ^ (2 : ℕ)) :=
    hs.mono fun p hp hzero => hp (by simp [hzero])
  exact hc.integrable_of_hasCompactSupport hcomp

set_option maxHeartbeats 800000 in
private theorem powerCenteredGuide_weighted_energy (L : Route t) (l : t.Port) (hR : 0 < R)
    (hprice : 1 < guideWidth d R * price t l) :
    let W := guideWidth d R
    let f := powerCenteredGuide L l
    (∫ p : ℝ, ‖(-Complex.I * (p : ℂ)) * f p‖ ^ 2) ≤
      W⁻¹ ^ 2 * ∫ p, ‖f p‖ ^ 2 := by
  let W := guideWidth d R
  let f := powerCenteredGuide L l
  change (∫ p : ℝ, ‖(-Complex.I * (p : ℂ)) * f p‖ ^ 2) ≤ W⁻¹ ^ 2 * ∫ p, ‖f p‖ ^ 2
  have hsup := powerCenteredGuide_support L l hR
  have hcf := (powerCenteredGuide_contDiff L l hR hprice).continuous
  have hcomp : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsup
  have hI : Integrable (fun p => ‖f p‖ ^ 2) :=
    powerIntegrable_sq hcf hcomp
  have hM : Integrable (fun p : ℝ => ‖(-Complex.I * (p : ℂ)) * f p‖ ^ 2) := by
    have hc : Continuous (fun p : ℝ => (-Complex.I * (p : ℂ)) * f p) :=
      (continuous_const.mul Complex.continuous_ofReal).mul hcf
    have hs : HasCompactSupport (fun p : ℝ => (-Complex.I * (p : ℂ)) * f p) :=
      hcomp.mul_left
    exact powerIntegrable_sq hc hs
  rw [← integral_const_mul]
  refine integral_mono hM (hI.const_mul _) fun p => ?_
  by_cases hp : f p = 0
  · simp [hp]
  · have hmem := hsup (subset_closure hp)
    have habs : |p| ≤ W⁻¹ := abs_le.mpr hmem
    simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      one_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)

/-- An L¹ variation bound for the unnormalized actual guide pulse. The
carrier has been removed and the variation is controlled by the reciprocal
guide width, together with the cutoff derivative. -/
theorem windowedGuide_deriv_integral_le {L : Route t} (a : Smooth L) (l : t.Port)
    (hR : 0 < R) (hprice : 1 < guideWidth d R * price t l) {Dχ : ℝ}
    (hχ : ∀ s, |deriv a.χ s| ≤ Dχ) :
    (∫ v, |deriv (windowedGuide a l) v|) ≤
      (2 / guideWidth d R + Dχ / Lw d R) * ∫ p, ‖powerCenteredGuide L l p‖ ^ 2 := by
  let W := guideWidth d R
  let L₀ := Lw d R
  let f := powerCenteredGuide L l
  let m (p : ℝ) := (-Complex.I * (p : ℂ)) * f p
  let S (v : ℝ) := ‖Bplus f (-v)‖
  let U (v : ℝ) := ‖Bplus m (-v)‖
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hL : 0 < L₀ := Real.rpow_pos_of_pos hR _
  have hs := powerCenteredGuide_support L l hR
  have hcf := powerCenteredGuide_contDiff L l hR hprice
  have hcs : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  have hm : ContDiff ℝ ∞ m :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul hcf
  obtain ⟨hSI, hS⟩ := powerBplus_plancherel hcf hcs
  obtain ⟨hUI, hU⟩ := powerBplus_plancherel hm hcs.mul_left
  have hfI : Integrable f := hcf.continuous.integrable_of_hasCompactSupport hcs
  have hfm : Integrable (fun p : ℝ => p • f p) :=
    (continuous_id.smul hcf.continuous).integrable_of_hasCompactSupport hcs.smul_left
  have hcd (v : ℝ) :
      |deriv (guideKernel L l) v| ≤ 2 * S v * U v := by
    have he : guideKernel L l = fun u => ‖Bplus f (-u)‖ ^ 2 :=
      funext (guideKernel_eq_centered L l)
    rw [he]
    exact powerBplus_sq_deriv_le hfI hfm v
  have hu (v : ℝ) : guideKernel L l v = S v ^ 2 := guideKernel_eq_centered L l v
  have hcont : ContDiff ℝ 1 (windowedGuide a l) :=
    (guideKernel_contDiff L l hR 1).mul ((a.edges.2.1 1).comp (contDiff_id.div_const _))
  have hcomp : HasCompactSupport (windowedGuide a l) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (windowedGuide_tsupport a l hR)
  have hdcomp : HasCompactSupport (deriv (windowedGuide a l)) :=
    hcomp.of_isClosed_subset (isClosed_tsupport _) tsupport_deriv_subset
  have hDi : Integrable (fun v => |deriv (windowedGuide a l) v|) :=
    hcont.continuous_deriv_one.abs.integrable_of_hasCompactSupport hdcomp.abs
  have hpoint (v : ℝ) : |deriv (windowedGuide a l) v| ≤
      (W⁻¹ + Dχ / L₀) * S v ^ 2 + W * U v ^ 2 := by
    have hχd := (((a.edges.2.1 1).differentiable one_ne_zero (v / L₀)).hasDerivAt.comp v
      ((hasDerivAt_id v).div_const L₀)).deriv
    have hκ := (guideKernel_contDiff L l hR 1).differentiable one_ne_zero v
    have hχdiff : DifferentiableAt ℝ (fun v => a.χ (v / L₀)) v :=
      ((a.edges.2.1 1).differentiable one_ne_zero (v / L₀)).comp v
        ((differentiableAt_id : DifferentiableAt ℝ id v).div_const L₀)
    have hcχ := a.edges.2.2.1 (v / L₀)
    have habsχ : |a.χ (v / L₀)| ≤ 1 := by rw [abs_of_nonneg hcχ.1]; exact hcχ.2
    have habsχd : |deriv (fun v => a.χ (v / L₀)) v| ≤ Dχ / L₀ := by
      change deriv (fun v => a.χ (v / L₀)) v = _ at hχd
      rw [hχd, one_div, ← div_eq_mul_inv, abs_div, abs_of_pos hL]
      exact div_le_div_of_nonneg_right (hχ _) hL.le
    change |deriv (fun v => guideKernel L l v * a.χ (v / L₀)) v| ≤ _
    rw [deriv_fun_mul hκ hχdiff, hu]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (S v))]
    have hfirst := mul_le_mul (hcd v) habsχ (abs_nonneg _) (by positivity : 0 ≤ 2 * S v * U v)
    have hsecond := mul_le_mul_of_nonneg_left habsχd (sq_nonneg (S v))
    have hcross : 2 * S v * U v ≤ W⁻¹ * S v ^ 2 + W * U v ^ 2 := by
      have he : W * (W⁻¹ * S v ^ 2 + W * U v ^ 2) - W * (2 * S v * U v) =
          (S v - W * U v) ^ 2 := by field_simp; ring
      exact le_of_mul_le_mul_left (sub_nonneg.mp (he.symm ▸ sq_nonneg _)) hW
    nlinarith only [hfirst, hsecond, hcross]
  have hB := (integral_mono hDi ((hSI.const_mul (W⁻¹ + Dχ / L₀)).add (hUI.const_mul W))
    hpoint)
  change _ ≤ (∫ v, (W⁻¹ + Dχ / L₀) * ‖Bplus f (-v)‖ ^ 2 + W * ‖Bplus m (-v)‖ ^ 2) at hB
  rw [integral_add (hSI.const_mul _) (hUI.const_mul _), integral_const_mul, integral_const_mul,
    hS, hU] at hB
  have hB' := mul_le_mul_of_nonneg_left (powerCenteredGuide_weighted_energy L l hR hprice) hW.le
  refine hB.trans ((add_le_add le_rfl hB').trans_eq ?_)
  change (W⁻¹ + Dχ / L₀) * (∫ p, ‖f p‖ ^ 2) +
    W * (W⁻¹ ^ 2 * ∫ p, ‖f p‖ ^ 2) = (2 / W + Dχ / L₀) * ∫ p, ‖f p‖ ^ 2
  field_simp
  ring

private theorem powerGuide_hcompact (L : Route t) : HasCompactSupport L.g :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (L.guide.2.2.2.trans Ioo_subset_Icc_self)

set_option maxHeartbeats 800000 in
private theorem powerCenteredGuide_energy_le (L : Route t) (l : t.Port) (hR : 0 < R)
    (hprice : 1 < guideWidth d R * price t l) :
    (∫ p, ‖powerCenteredGuide L l p‖ ^ 2) ≤ 2 := by
  let W := guideWidth d R
  let q := price t l
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hq : 0 < q := pos_of_mul_pos_right (zero_lt_one.trans hprice) hW.le
  have hWq : W⁻¹ < q := by rw [← one_div, div_lt_iff₀ hW, mul_comm]; exact hprice
  have hcomp : HasCompactSupport (powerCenteredGuide L l) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (powerCenteredGuide_support L l hR)
  have hf : Integrable (fun p => ‖powerCenteredGuide L l p‖ ^ 2) :=
    powerIntegrable_sq (powerCenteredGuide_contDiff L l hR hprice).continuous hcomp
  have hgcont : Continuous (fun p => L.g p ^ (2 : ℕ)) := (L.guide.1 0).continuous.pow 2
  have hgcomp : HasCompactSupport (fun p => L.g p ^ (2 : ℕ)) :=
    (powerGuide_hcompact L).mono fun p hp hzero => hp (by simp [hzero])
  have hg : Integrable (fun p => L.g p ^ (2 : ℕ)) :=
    hgcont.integrable_of_hasCompactSupport hgcomp
  have hgW := hg.comp_smul hW.ne'
  have hpoint (p : ℝ) : ‖powerCenteredGuide L l p‖ ^ 2 ≤ (2 * W) * L.g (W * p) ^ 2 := by
    by_cases hg₀ : L.g (W * p) = 0
    · simp [powerCenteredGuide, ← show W = guideWidth d R from rfl, hg₀]
    have hp := L.guide.2.2.2 (subset_closure hg₀)
    have hpabs : |p| ≤ W⁻¹ := by
      rw [← one_div, le_div_iff₀ hW, ← abs_of_pos hW, ← abs_mul]
      simpa only [mul_comm W p] using (abs_lt.mpr hp).le
    have hqr₀ : 0 ≤ (p + q) / q := by
      have hp' := (abs_le.mp hpabs).1
      exact div_nonneg (by linarith only [hp', hWq]) hq.le
    have hqr₂ : (p + q) / q ≤ 2 := by
      have hp' := (abs_le.mp hpabs).2
      rw [div_le_iff₀ hq]
      linarith only [hp', hWq]
    change ‖((Real.sqrt ((p + q) / q) * Real.sqrt W * L.g (W * p) : ℝ) : ℂ)‖ ^ 2 ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hqr₀,
      Real.sq_sqrt hW.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqr₂ hW.le) (sq_nonneg _)
  have he := integral_mono hf (hgW.const_mul (2 * W)) hpoint
  rw [integral_const_mul] at he
  change _ ≤ (2 * W) * (∫ p : ℝ, L.g (W * p) ^ 2) at he
  rw [Measure.integral_comp_mul_left (fun p => L.g p ^ 2),
    abs_of_pos (inv_pos.mpr hW), smul_eq_mul, L.guide.2.2.1, mul_one,
    mul_assoc, mul_inv_cancel₀ hW.ne', mul_one] at he
  exact he

/-- The normalization of the retarded guide window has a scale-independent
strict lower bound for a fixed nonnegative guide. -/
theorem windowedGuide_integral_lower {L : Route t} (a : Smooth L) (l : t.Port)
    (hR : 0 < R) (hprice : 2 ≤ guideWidth d R * price t l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ L.g p) :
    (∫ p, L.g p) ^ 2 / (32 * Real.pi) ≤ ∫ v, windowedGuide a l v := by
  let W := guideWidth d R
  let q := price t l
  let c := ∫ p, L.g p
  let B := Real.sqrt (2 * Real.pi)
  let f := powerCenteredGuide L l
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hq : 0 < q := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hprice) hW.le
  have hB : 0 < B := Real.sqrt_pos_of_pos (by positivity)
  have hWq : 2 * W⁻¹ ≤ q := by
    rw [← div_eq_mul_inv, div_le_iff₀ hW, mul_comm]
    exact hprice
  have hc : 0 ≤ c := integral_nonneg hg
  have hgI : Integrable L.g :=
    (L.guide.1 0).continuous.integrable_of_hasCompactSupport (powerGuide_hcompact L)
  have hcf := powerCenteredGuide_contDiff L l hR (lt_of_lt_of_le (by norm_num) hprice)
  have hfc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (powerCenteredGuide_support L l hR)
  have hfI : Integrable f := hcf.continuous.integrable_of_hasCompactSupport hfc
  have hslow (v : ℝ) (hv : |v| ≤ W / 2) :
      c / (4 * Real.sqrt W * B) ≤ (Bplus f (-v)).re := by
    let g (p : ℝ) := (Real.sqrt W / 4) * L.g (W * p)
    have hg' : Integrable g := (hgI.comp_smul hW.ne').const_mul _
    have hc' : (∫ p, g p) = c / (4 * Real.sqrt W) := by
      unfold g
      rw [integral_const_mul, Measure.integral_comp_mul_left L.g, abs_of_pos (inv_pos.mpr hW),
        smul_eq_mul]
      have hWs := Real.sq_sqrt hW.le
      change Real.sqrt W / 4 * (W⁻¹ * c) = _
      field_simp
      rw [hWs]
    have hφ : Continuous (fun p : ℝ => cis (-v * p) * f p) := by
      apply Continuous.mul _ hcf.continuous
      unfold cis
      fun_prop
    have hφI : Integrable (fun p : ℝ => cis (-v * p) * f p) :=
      hφ.integrable_of_hasCompactSupport hfc.mul_left
    have hbetter (p : ℝ) : g p ≤ (cis (-v * p) * f p).re := by
      by_cases hpg : L.g (W * p) = 0
      · simp [g, f, powerCenteredGuide, ← show W = guideWidth d R from rfl, hpg]
      have hp := L.guide.2.2.2 (subset_closure hpg)
      have hpabs : |p| ≤ W⁻¹ := by
        rw [← one_div, le_div_iff₀ hW, ← abs_of_pos hW, ← abs_mul]
        simpa only [mul_comm W p] using (abs_lt.mpr hp).le
      have hqr : (1 : ℝ) / 2 ≤ (p + q) / q := by
        rw [le_div_iff₀ hq]
        linarith only [(abs_le.mp hpabs).1, hWq]
      have hsqrt : (1 : ℝ) / 2 ≤ Real.sqrt ((p + q) / q) := by
        rw [Real.le_sqrt (by norm_num) (by linarith : 0 ≤ (p + q) / q)]
        linarith only [hqr]
      have hvp : |-v * p| ≤ (1 : ℝ) / 2 := by
        rw [abs_mul, abs_neg]
        refine (mul_le_mul hv hpabs (abs_nonneg _) (by positivity)).trans_eq ?_
        field_simp
      have hcos : (1 : ℝ) / 2 ≤ Real.cos (-v * p) := by
        have he := Real.abs_cos_sub_cos_le (-v * p) 0
        rw [Real.cos_zero, sub_zero] at he
        linarith only [(abs_le.mp (he.trans hvp)).1]
      change g p ≤ (cis (-v * p) *
        ((Real.sqrt ((p + q) / q) * Real.sqrt W * L.g (W * p) : ℝ) : ℂ)).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        cis, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have ht := mul_le_mul hcos hsqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by linarith : 0 ≤ Real.cos (-v * p))
      dsimp only [g]
      calc
        _ = (1 / 2 * (1 / 2)) * (Real.sqrt W * L.g (W * p)) := by ring
        _ ≤ (Real.cos (-v * p) * Real.sqrt ((p + q) / q)) *
              (Real.sqrt W * L.g (W * p)) :=
          mul_le_mul_of_nonneg_right ht (mul_nonneg (Real.sqrt_nonneg _) (hg _))
        _ = _ := by ring
    have he := integral_mono hg' (hφI.re) hbetter
    rw [hc', integral_re hφI] at he
    rw [Bplus, Complex.div_ofReal_re, ← div_div]
    exact div_le_div_of_nonneg_right he hB.le
  have hbound (v : ℝ) (hv : v ∈ Icc (-W / 2) (W / 2)) :
      c ^ 2 / (32 * Real.pi * W) ≤ windowedGuide a l v := by
    have hv' : |v| ≤ W / 2 := abs_le.mpr ⟨by simpa only [neg_div] using hv.1, hv.2⟩
    have hψ : a.χ (v / Lw d R) = 1 := by
      apply a.edges.2.2.2.1
      have hLp : 0 < Lw d R := Real.rpow_pos_of_pos hR _
      exact ⟨(le_div_iff₀ hLp).mpr (by linarith only [hv.1, hwidth]),
        (div_le_iff₀ hLp).mpr (by linarith only [hv.2, hwidth])⟩
    rw [windowedGuide, hψ, mul_one, guideKernel_eq_centered]
    have hce : c ^ 2 / (32 * Real.pi * W) = (c / (4 * Real.sqrt W * B)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hW.le]
      change c ^ 2 / (32 * Real.pi * W) = c ^ 2 / (4 ^ 2 * W * (Real.sqrt (2 * Real.pi)) ^ 2)
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
      ring_nf
    rw [hce]
    exact pow_le_pow_left₀ (by positivity) ((hslow v hv').trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))) 2
  have hI := windowedGuide_integrable a l hR
  have hI₀ (v : ℝ) : 0 ≤ windowedGuide a l v := by
    unfold windowedGuide guideKernel
    exact mul_nonneg (sq_nonneg _) (a.edges.2.2.1 _).1
  have hconst : IntegrableOn (fun _ : ℝ => c ^ 2 / (32 * Real.pi * W))
      (Icc (-W / 2) (W / 2)) := integrableOn_const (by simp [Real.volume_Icc])
  have hstep := setIntegral_mono_on hconst hI.integrableOn measurableSet_Icc hbound
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hW]),
    smul_eq_mul] at hstep
  refine (le_of_eq ?_).trans (hstep.trans (setIntegral_le_integral hI (ae_of_all _ hI₀)))
  change c ^ 2 / (32 * Real.pi) = (W / 2 - -W / 2) * (c ^ 2 / (32 * Real.pi * W))
  field_simp
  ring

private theorem powerBplus_norm_le {f : ℝ → ℂ} (v : ℝ) :
    ‖Bplus f v‖ ≤ (∫ p, ‖f p‖) / Real.sqrt (2 * Real.pi) := by
  unfold Bplus
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun p => by
    dsimp only
    rw [norm_mul, show ‖cis (v * p)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul])

private theorem powerCenteredGuide_L1_le (L : Route t) (l : t.Port) (hR : 0 < R)
    (hprice : 1 < guideWidth d R * price t l) (hg : ∀ p, 0 ≤ L.g p) :
    (∫ p, ‖powerCenteredGuide L l p‖) ≤ (2 / Real.sqrt (guideWidth d R)) * ∫ p, L.g p := by
  let W := guideWidth d R
  let q := price t l
  let c := ∫ p, L.g p
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hq : 0 < q := pos_of_mul_pos_right (zero_lt_one.trans hprice) hW.le
  have hWq : W⁻¹ < q := by rw [← one_div, div_lt_iff₀ hW, mul_comm]; exact hprice
  have hcomp : HasCompactSupport (powerCenteredGuide L l) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (powerCenteredGuide_support L l hR)
  have hf : Integrable (fun p => ‖powerCenteredGuide L l p‖) :=
    ((powerCenteredGuide_contDiff L l hR hprice).continuous.norm).integrable_of_hasCompactSupport
      (hcomp.comp_left norm_zero)
  have hgI : Integrable L.g :=
    (L.guide.1 0).continuous.integrable_of_hasCompactSupport (powerGuide_hcompact L)
  have hgW := hgI.comp_smul hW.ne'
  have hpoint (p : ℝ) : ‖powerCenteredGuide L l p‖ ≤ (2 * Real.sqrt W) * L.g (W * p) := by
    by_cases hg₀ : L.g (W * p) = 0
    · simp [powerCenteredGuide, ← show W = guideWidth d R from rfl, hg₀]
    have hp := L.guide.2.2.2 (subset_closure hg₀)
    have hpabs : |p| ≤ W⁻¹ := by
      rw [← one_div, le_div_iff₀ hW, ← abs_of_pos hW, ← abs_mul]
      simpa only [mul_comm W p] using (abs_lt.mpr hp).le
    have hqr₂ : (p + q) / q ≤ 4 := by
      have hp' := (abs_le.mp hpabs).2
      rw [div_le_iff₀ hq]
      linarith only [hp', hWq, hq]
    have hsr : Real.sqrt ((p + q) / q) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hqr₂⟩
    change ‖((Real.sqrt ((p + q) / q) * Real.sqrt W * L.g (W * p) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hg _))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg _)) (hg _)
  have he := integral_mono hf (hgW.const_mul _) hpoint
  rw [integral_const_mul] at he
  change _ ≤ 2 * Real.sqrt W * (∫ p : ℝ, L.g (W * p)) at he
  rw [Measure.integral_comp_mul_left L.g, abs_of_pos (inv_pos.mpr hW), smul_eq_mul] at he
  refine he.trans_eq ?_
  change 2 * Real.sqrt W * (W⁻¹ * c) = (2 / Real.sqrt W) * c
  field_simp
  ring_nf
  rw [Real.sq_sqrt hW.le]
  ring

/-- The normalized physical guide is nonnegative and bounded by a constant
times the reciprocal guide width. The guide integral cancels in this bound. -/
theorem normalizedWindowedGuide_le {L : Route t} (a : Smooth L) (l : t.Port) (v : ℝ)
    (hR : 0 < R) (hprice : 2 ≤ guideWidth d R * price t l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ L.g p) (hg₀ : 0 < L.g 0) :
    |windowedGuide a l v / (∫ s, windowedGuide a l s)| ≤ 64 / guideWidth d R := by
  let W := guideWidth d R
  let c := ∫ p, L.g p
  let I := ∫ s, windowedGuide a l s
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hB : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos_of_pos (by positivity)
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero (L.guide.1 0).continuous
    ((L.guide.1 0).continuous.integrable_of_hasCompactSupport (powerGuide_hcompact L)) hg hg₀.ne'
  have hI := windowedGuide_integral_lower a l hR hprice hwidth hg
  have hIpos : 0 < I := (show 0 < c ^ 2 / (32 * Real.pi) by positivity).trans_le hI
  have hφ := (powerBplus_norm_le (f := powerCenteredGuide L l) (-v)).trans
    (div_le_div_of_nonneg_right
      (powerCenteredGuide_L1_le L l hR (lt_of_lt_of_le (by norm_num) hprice) hg) hB.le)
  have hG : guideKernel L l v ≤ 4 * c ^ 2 / (W * (2 * Real.pi)) := by
    rw [guideKernel_eq_centered]
    refine (pow_le_pow_left₀ (norm_nonneg _) hφ 2).trans_eq ?_
    change ((2 / Real.sqrt W) * c / Real.sqrt (2 * Real.pi)) ^ 2 = _
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hW.le,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    ring
  have hw : 0 ≤ windowedGuide a l v :=
    mul_nonneg (by unfold guideKernel; positivity) (a.edges.2.2.1 _).1
  rw [abs_of_nonneg (div_nonneg hw hIpos.le), div_le_iff₀ hIpos]
  calc
    windowedGuide a l v ≤ guideKernel L l v :=
      mul_le_of_le_one_right (by unfold guideKernel; positivity) (a.edges.2.2.1 _).2
    _ ≤ 4 * c ^ 2 / (W * (2 * Real.pi)) := hG
    _ = (64 / W) * (c ^ 2 / (32 * Real.pi)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hI (by positivity)

/-- The normalized window has L¹ variation bounded at the reciprocal
guide-width scale. The displayed constant depends only on the fixed
guide integral and the dimensionless cutoff derivative. -/
theorem normalizedWindowedGuide_variation_le {L : Route t} (a : Smooth L) (l : t.Port)
    (hR : 0 < R) (hprice : 2 ≤ guideWidth d R * price t l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ L.g p) (hg₀ : 0 < L.g 0)
    {Dχ : ℝ} (hχ : ∀ s, |deriv a.χ s| ≤ Dχ) :
    (∫ v, |deriv (fun q => windowedGuide a l q / (∫ s, windowedGuide a l s)) v|) ≤
      (64 * Real.pi / (∫ p, L.g p) ^ 2) * (2 / guideWidth d R + Dχ / Lw d R) := by
  let c := ∫ p, L.g p
  let I := ∫ s, windowedGuide a l s
  let pref := 2 / guideWidth d R + Dχ / Lw d R
  have hW : 0 < guideWidth d R := Real.rpow_pos_of_pos hR _
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hDχ : 0 ≤ Dχ := (abs_nonneg _).trans (hχ 0)
  have hpref : 0 ≤ pref := by dsimp [pref]; positivity
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero (L.guide.1 0).continuous
    ((L.guide.1 0).continuous.integrable_of_hasCompactSupport (powerGuide_hcompact L)) hg hg₀.ne'
  have hI := windowedGuide_integral_lower a l hR hprice hwidth hg
  have hsmall : 0 < c ^ 2 / (32 * Real.pi) := by positivity
  have hIpos : 0 < I := hsmall.trans_le hI
  have hvar := (windowedGuide_deriv_integral_le a l hR
    (lt_of_lt_of_le (by norm_num) hprice) hχ).trans
    (mul_le_mul_of_nonneg_left
      (powerCenteredGuide_energy_le L l hR (lt_of_lt_of_le (by norm_num) hprice)) hpref)
  change (∫ v, |deriv (fun q => windowedGuide a l q / I) v|) ≤ _
  simp_rw [deriv_div_const, abs_div, abs_of_pos hIpos]
  rw [integral_div]
  calc
    _ ≤ (pref * 2) / I := div_le_div_of_nonneg_right hvar hIpos.le
    _ ≤ (pref * 2) / (c ^ 2 / (32 * Real.pi)) :=
      div_le_div_of_nonneg_left (by positivity) hsmall hI
    _ = _ := by
      change (pref * 2) / (c ^ 2 / (32 * Real.pi)) = (64 * Real.pi / c ^ 2) * pref
      rw [div_div_eq_mul_div]
      ring

private def powerGuideMoment (n : ℕ) (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  (-Complex.I * (p : ℂ)) ^ n * f p

private theorem powerGuideMoment_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (powerGuideMoment n f) := by
  unfold powerGuideMoment
  exact (((contDiff_const.mul Complex.ofRealCLM.contDiff).pow n).mul hf)

private theorem powerGuideMoment_compact {f : ℝ → ℂ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (powerGuideMoment n f) :=
  hf.mono fun p hp hfzero => hp (by simp [powerGuideMoment, hfzero])

private theorem powerBplus_moment_hasDerivAt {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (n : ℕ) (v : ℝ) :
    HasDerivAt (fun v => Bplus (powerGuideMoment n f) (-v))
      (Bplus (powerGuideMoment (n + 1) f) (-v)) v := by
  let g := powerGuideMoment n f
  have hc : Continuous g := (powerGuideMoment_contDiff hf n).continuous
  have hcompact := powerGuideMoment_compact hs n
  have hi : Integrable g := hc.integrable_of_hasCompactSupport hcompact
  have hm : Integrable (fun p : ℝ => p • g p) :=
    (continuous_id.smul hc).integrable_of_hasCompactSupport
      (hcompact.mono fun p hp hz => hp (by
        change p • g p = 0
        rw [show g p = 0 from hz, smul_zero]))
  have he : (fun p : ℝ => (-Complex.I * (p : ℂ)) * g p) = powerGuideMoment (n+1) f := by
    funext p
    simp only [g, powerGuideMoment, pow_succ]
    ring
  simpa only [he] using powerBplus_hasDerivAt hi hm v

private theorem powerBplus_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (n : ℕ) :
    iteratedDeriv n (fun v => Bplus f (-v)) = fun v => Bplus (powerGuideMoment n f) (-v) := by
  induction n with
  | zero =>
    have hz : powerGuideMoment 0 f = f := by funext p; simp [powerGuideMoment]
    rw [iteratedDeriv_zero, hz]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext v
    exact (powerBplus_moment_hasDerivAt hf hs n v).deriv

private theorem powerBplus_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : ContDiff ℝ ∞ (fun v => Bplus f (-v)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [powerBplus_iteratedDeriv hf hs]
  exact fun v => (powerBplus_moment_hasDerivAt hf hs n v).differentiableAt

private theorem power_iteratedDeriv_clm {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun v => L (f v)) = fun v => L (iteratedDeriv n f v) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext v
    have hh : ContDiff ℝ (n + 1 : ℕ) f := hf.of_le (by exact_mod_cast le_top)
    have hd := hh.differentiable_iteratedDeriv' n v
    exact (L.hasFDerivAt.comp_hasDerivAt v hd.hasDerivAt).deriv

private theorem powerGuideMoment_norm_le {f : ℝ → ℂ} {W : ℝ}
    (hs : Function.support f ⊆ Icc (-W⁻¹) W⁻¹) (n : ℕ) (p : ℝ) :
    ‖powerGuideMoment n f p‖ ≤ W⁻¹ ^ n * ‖f p‖ := by
  by_cases hp : f p = 0
  · simp [powerGuideMoment, hp]
  have hp' := hs hp
  have habs : |p| ≤ W⁻¹ := abs_le.mpr hp'
  rw [powerGuideMoment, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs n) (norm_nonneg _)

private theorem powerBplus_centered_moment_sup (L : Route t) (l : t.Port) (v : ℝ) (n : ℕ)
    (hR : 0 < R) (hprice : 1 < guideWidth d R * price t l) (hg : ∀ p, 0 ≤ L.g p) :
    ‖Bplus (powerGuideMoment n (powerCenteredGuide L l)) v‖ ≤
      (2 * (∫ p, L.g p) / (Real.sqrt (guideWidth d R) * Real.sqrt (2 * Real.pi))) *
        (guideWidth d R)⁻¹ ^ n := by
  let W := guideWidth d R
  let f := powerCenteredGuide L l
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hB : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hf := powerCenteredGuide_contDiff L l hR hprice
  have hsf := powerCenteredGuide_support L l hR
  have hc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsf
  have hI₁ : Integrable (fun p => ‖f p‖) := hf.continuous.norm.integrable_of_hasCompactSupport
    (hc.comp_left norm_zero)
  have hIₙ : Integrable (fun p => ‖powerGuideMoment n f p‖) :=
    (powerGuideMoment_contDiff hf n).continuous.norm.integrable_of_hasCompactSupport
      ((powerGuideMoment_compact hc n).comp_left norm_zero)
  have hM := integral_mono hIₙ (hI₁.const_mul (W⁻¹ ^ n))
    (powerGuideMoment_norm_le (subset_closure.trans hsf) n)
  rw [integral_const_mul] at hM
  have hL₁ := powerCenteredGuide_L1_le L l hR hprice hg
  refine (powerBplus_norm_le v).trans ((div_le_div_of_nonneg_right
    (hM.trans (mul_le_mul_of_nonneg_left hL₁ (pow_nonneg (inv_nonneg.mpr hW.le) n))) hB.le).trans_eq ?_)
  change (W⁻¹ ^ n * (2 / Real.sqrt W * (∫ p, L.g p))) / Real.sqrt (2 * Real.pi) = _
  ring

private theorem powerBplus_centered_moment_energy (L : Route t) (l : t.Port) (n : ℕ)
    (hR : 0 < R) (hprice : 1 < guideWidth d R * price t l) :
    let W := guideWidth d R
    let f := powerCenteredGuide L l
    Integrable (fun v => ‖Bplus (powerGuideMoment n f) (-v)‖ ^ 2) ∧
      (∫ v, ‖Bplus (powerGuideMoment n f) (-v)‖ ^ 2) ≤ 2 * (W⁻¹ ^ n) ^ 2 := by
  dsimp only
  let W := guideWidth d R
  let f := powerCenteredGuide L l
  have hf := powerCenteredGuide_contDiff L l hR hprice
  have hsf := powerCenteredGuide_support L l hR
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsf
  have hM := powerGuideMoment_contDiff hf n
  have hMc := powerGuideMoment_compact hc n
  obtain ⟨hi, he⟩ := powerBplus_plancherel hM hMc
  refine ⟨hi, ?_⟩
  rw [he]
  have hF := powerIntegrable_sq hf.continuous hc
  have hG := powerIntegrable_sq hM.continuous hMc
  have hb (p : ℝ) : ‖powerGuideMoment n f p‖ ^ 2 ≤ (W⁻¹ ^ n) ^ 2 * ‖f p‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (powerGuideMoment_norm_le (subset_closure.trans hsf) n p) 2
  have horder := integral_mono hG (hF.const_mul ((W⁻¹ ^ n) ^ 2)) hb
  rw [integral_const_mul] at horder
  exact horder.trans ((mul_le_mul_of_nonneg_left (powerCenteredGuide_energy_le L l hR hprice)
    (sq_nonneg _)).trans_eq (mul_comm _ _))

private theorem centeredGuideKernel_jet_formula (L : Route t) (l : t.Port) (n : ℕ) (v : ℝ)
    (hR : 0 < R) (hprice : 1 < guideWidth d R * price t l) :
    iteratedDeriv n (guideKernel L l) v =
      (∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) *
        Bplus (powerGuideMoment j (powerCenteredGuide L l)) (-v) *
          conj (Bplus (powerGuideMoment (n-j) (powerCenteredGuide L l)) (-v))).re := by
  let f := powerCenteredGuide L l
  let A (v : ℝ) := Bplus f (-v)
  let J := Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap
  have hf := powerCenteredGuide_contDiff L l hR hprice
  have hsf := powerCenteredGuide_support L l hR
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsf
  have hA : ContDiff ℝ ∞ A := powerBplus_contDiff hf hc
  have hQ : ContDiff ℝ ∞ (fun v => A v * J (A v)) :=
    hA.mul (J.contDiff.comp hA)
  have he : guideKernel L l = fun v => Complex.reCLM (A v * J (A v)) := by
    funext v
    rw [guideKernel_eq_centered L l]
    change ‖A v‖ ^ 2 = (A v * conj (A v)).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [he, power_iteratedDeriv_clm Complex.reCLM hQ]
  have hA' : ContDiff ℝ n A := hA.of_le (by exact_mod_cast le_top)
  have hJ : ContDiff ℝ n (fun v => J (A v)) := J.contDiff.comp hA'
  dsimp only
  rw [iteratedDeriv_fun_mul hA'.contDiffAt hJ.contDiffAt]
  change (∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) * iteratedDeriv j A v *
    iteratedDeriv (n-j) (fun v => J (A v)) v).re = _
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun j _ => ?_
  have hAj (k : ℕ) : iteratedDeriv k A v = Bplus (powerGuideMoment k f) (-v) :=
    congrFun (powerBplus_iteratedDeriv (f := f) hf hc k) v
  have hJj := congrFun (power_iteratedDeriv_clm J hA (n-j)) v
  rw [hAj j, hJj, hAj (n-j)]
  rfl

private theorem centeredGuideKernel_jet_sup (L : Route t) (l : t.Port) (n : ℕ) (v : ℝ)
    (hR : 0 < R) (hprice : 1 < guideWidth d R * price t l) (hg : ∀ p, 0 ≤ L.g p) :
    |iteratedDeriv n (guideKernel L l) v| ≤
      (2 : ℝ) ^ n * (2 * (∫ p, L.g p) ^ 2 / (Real.pi * guideWidth d R)) *
        (guideWidth d R)⁻¹ ^ n := by
  let W := guideWidth d R
  let c := ∫ p, L.g p
  let f := powerCenteredGuide L l
  let B := 2 * c / (Real.sqrt W * Real.sqrt (2 * Real.pi))
  let D (j : ℕ) := Bplus (powerGuideMoment j f) (-v)
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hc₀ : 0 ≤ c := integral_nonneg hg
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD (j : ℕ) : ‖D j‖ ≤ B * W⁻¹ ^ j := powerBplus_centered_moment_sup L l (-v) j hR hprice hg
  have hB₂ : B ^ 2 = 2 * c ^ 2 / (Real.pi * W) := by
    unfold B
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hW.le,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    ring_nf
  rw [centeredGuideKernel_jet_formula L l n v hR hprice]
  change |(∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) * D j * conj (D (n-j))).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (B ^ 2 * W⁻¹ ^ n) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine (mul_le_mul (hD _) (hD _) (norm_nonneg _) (by positivity)).trans_eq ?_
      have hnj : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show (B * W⁻¹ ^ j) * (B * W⁻¹ ^ (n-j)) = B ^ 2 * (W⁻¹ ^ j * W⁻¹ ^ (n-j)) by ring,
        ← pow_add, Nat.add_sub_of_le hnj]
    _ = (2 : ℝ) ^ n * (2 * c ^ 2 / (Real.pi * W)) * W⁻¹ ^ n := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, hB₂]
      ring

/-- Any fixed jet of the normalized temporal kernel is bounded by the
corresponding inverse power of the physical guide width. The cutoff norms
are taken before dilation. -/
theorem normalizedWindowedGuide_jet_sup {L : Route t} (a : Smooth L) (l : t.Port)
    (v : ℝ) (n : ℕ) (Dχ : ℕ → ℝ) (hR : 0 < R) (hprice : 2 ≤ guideWidth d R * price t l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ L.g p) (hg₀ : 0 < L.g 0)
    (hχ : ∀ j s, |iteratedDeriv j a.χ s| ≤ Dχ j) :
    |iteratedDeriv n (fun v => windowedGuide a l v / (∫ s, windowedGuide a l s)) v| ≤
      64 * (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j)) /
        guideWidth d R ^ (n+1) := by
  let W := guideWidth d R
  let L₀ := Lw d R
  let c := ∫ p, L.g p
  let I := ∫ s, windowedGuide a l s
  let cutoff (v : ℝ) := a.χ (v / L₀)
  let C := ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j)
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero (L.guide.1 0).continuous
    ((L.guide.1 0).continuous.integrable_of_hasCompactSupport (powerGuide_hcompact L)) hg hg₀.ne'
  have hI : c ^ 2 / (32 * Real.pi) ≤ I := windowedGuide_integral_lower a l hR hprice hwidth hg
  have hI₀ : 0 < I := (show 0 < c ^ 2 / (32 * Real.pi) by positivity).trans_le hI
  have hp₁ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hprice
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hL₀ : 0 < L₀ := Real.rpow_pos_of_pos hR _
  have hDχ (j : ℕ) : 0 ≤ Dχ j := (abs_nonneg _).trans (hχ j 0)
  have hcut : ContDiff ℝ n cutoff := (a.edges.2.1 n).comp (contDiff_id.div_const _)
  have hcut' (j : ℕ) : |iteratedDeriv j cutoff v| ≤ Dχ j * W⁻¹ ^ j := by
    have he : cutoff = fun v => a.χ (L₀⁻¹ * v) := by funext v; dsimp only [cutoff]; rw [div_eq_inv_mul]
    rw [he, iteratedDeriv_comp_const_mul (a.edges.2.1 j), abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hL₀.le) j)]
    have hw := pow_le_pow_left₀ (inv_nonneg.mpr hL₀.le) ((inv_le_inv₀ hL₀ hW).mpr hwidth) j
    exact (mul_le_mul hw (hχ _ _) (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hW.le) j)).trans_eq
      (mul_comm _ _)
  have hwin : (fun v => windowedGuide a l v / I) =
      fun v => (guideKernel L l v * cutoff v) * I⁻¹ := by
    funext v
    rw [windowedGuide, div_eq_mul_inv]
  change |iteratedDeriv n (fun v => windowedGuide a l v / I) v| ≤ 64 * C / W ^ (n+1)
  rw [hwin, iteratedDeriv_mul_const_field, abs_mul, abs_of_pos (inv_pos.mpr hI₀),
    iteratedDeriv_fun_mul (guideKernel_contDiff L l hR n).contDiffAt hcut.contDiffAt]
  have hbound : |∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * iteratedDeriv j (guideKernel L l) v * iteratedDeriv (n-j) cutoff v| ≤
      C * (2 * c ^ 2 / (Real.pi * W) * W⁻¹ ^ n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (centeredGuideKernel_jet_sup L l j v hR hp₁ hg)
      (hcut' (n-j)) (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)).trans_eq ?_
    change (n.choose j : ℝ) * (((2 : ℝ) ^ j * (2 * c ^ 2 / (Real.pi * W)) * W⁻¹ ^ j) *
      (Dχ (n-j) * W⁻¹ ^ (n-j))) = _
    calc
      _ = (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j) *
          (2 * c ^ 2 / (Real.pi * W) * (W⁻¹ ^ j * W⁻¹ ^ (n-j))) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj']
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (hDχ _)
  refine (mul_le_mul hbound ((inv_le_inv₀ hI₀ (by positivity)).mpr hI)
    (inv_nonneg.mpr hI₀.le) (by positivity)).trans_eq ?_
  rw [inv_pow, pow_succ]
  field_simp
  ring

private theorem centeredGuideMoment_product_L1 (L : Route t) (l : t.Port) (i j : ℕ)
    (hR : 0 < R) (hprice : 1 < guideWidth d R * price t l) :
    let W := guideWidth d R
    let f := powerCenteredGuide L l
    let D (n : ℕ) (v : ℝ) := ‖Bplus (powerGuideMoment n f) (-v)‖
    Integrable (fun v => D i v * D j v) ∧
      (∫ v, D i v * D j v) ≤ 2 * W⁻¹ ^ (i+j) := by
  dsimp only
  let W := guideWidth d R
  let f := powerCenteredGuide L l
  let D (n : ℕ) (v : ℝ) := ‖Bplus (powerGuideMoment n f) (-v)‖
  let p := W⁻¹ ^ i
  let q := W⁻¹ ^ j
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hp : 0 < p := pow_pos (inv_pos.mpr hW) _
  have hq : 0 < q := pow_pos (inv_pos.mpr hW) _
  obtain ⟨hi, hEi⟩ := powerBplus_centered_moment_energy L l i hR hprice
  obtain ⟨hj, hEj⟩ := powerBplus_centered_moment_energy L l j hR hprice
  have hG : Integrable (fun v => (q / p * D i v ^ 2 + p / q * D j v ^ 2) / 2) :=
    (((hi.const_mul (q / p)).add (hj.const_mul (p / q))).div_const 2)
  have hpoint (v : ℝ) : D i v * D j v ≤ (q / p * D i v ^ 2 + p / q * D j v ^ 2) / 2 := by
    have he : (2 * p * q) * ((q / p * D i v ^ 2 + p / q * D j v ^ 2) / 2 - D i v * D j v) =
        (q * D i v - p * D j v) ^ 2 := by field_simp; ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ sq_nonneg _) (by positivity))
  have hD (n : ℕ) : Continuous (D n) :=
    (powerBplus_contDiff (powerGuideMoment_contDiff (powerCenteredGuide_contDiff L l hR hprice) n)
      (powerGuideMoment_compact (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        (powerCenteredGuide_support L l hR)) n)).continuous.norm
  have hP : Integrable (fun v => D i v * D j v) := hG.mono'
    ((hD i).mul (hD j)).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hpoint v)
  refine ⟨hP, ?_⟩
  have he := integral_mono hP hG hpoint
  rw [integral_div, integral_add (hi.const_mul _) (hj.const_mul _),
    integral_const_mul, integral_const_mul] at he
  have hh := add_le_add (mul_le_mul_of_nonneg_left hEi (div_nonneg hq.le hp.le))
    (mul_le_mul_of_nonneg_left hEj (div_nonneg hp.le hq.le))
  refine he.trans ((div_le_div_of_nonneg_right hh (by norm_num)).trans_eq ?_)
  change (q / p * (2 * p ^ 2) + p / q * (2 * q ^ 2)) / 2 = 2 * W⁻¹ ^ (i+j)
  rw [pow_add]
  change _ = 2 * (p * q)
  field_simp
  ring

private theorem centeredGuideKernel_jet_L1 (L : Route t) (l : t.Port) (n : ℕ)
    (hR : 0 < R) (hprice : 1 < guideWidth d R * price t l) :
    Integrable (fun v => |iteratedDeriv n (guideKernel L l) v|) ∧
      (∫ v, |iteratedDeriv n (guideKernel L l) v|) ≤ 2 * (2 : ℝ) ^ n * (guideWidth d R)⁻¹ ^ n := by
  let D (j : ℕ) (v : ℝ) := ‖Bplus (powerGuideMoment j (powerCenteredGuide L l)) (-v)‖
  let G (j : ℕ) (v : ℝ) := (n.choose j : ℝ) * (D j v * D (n-j) v)
  let H (v : ℝ) := ∑ j ∈ Finset.range (n+1), G j v
  have hG (j : ℕ) : Integrable (G j) :=
    ((centeredGuideMoment_product_L1 L l j (n-j) hR hprice).1).const_mul _
  have hH : Integrable H := integrable_finsetSum _ fun j _ => hG j
  have hpoint (v : ℝ) : |iteratedDeriv n (guideKernel L l) v| ≤ H v := by
    rw [centeredGuideKernel_jet_formula L l n v hR hprice]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast, mul_assoc]
  have hi : Integrable (fun v => |iteratedDeriv n (guideKernel L l) v|) :=
    hH.mono' ((guideKernel_contDiff L l hR n).continuous_iteratedDeriv' n).abs.aestronglyMeasurable
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs, abs_abs] using hpoint v)
  refine ⟨hi, (integral_mono hi hH hpoint).trans ?_⟩
  unfold H
  rw [integral_finsetSum _ (fun j _ => hG j)]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 * (guideWidth d R)⁻¹ ^ n) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      unfold G
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [D, Nat.add_sub_of_le hj'] using
        (centeredGuideMoment_product_L1 L l j (n-j) hR hprice).2
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- Each normalized guide jet is integrable with the matching inverse-width
power. The first derivative is the variation bound for the kernel itself. -/
theorem normalizedWindowedGuide_jet_L1 {L : Route t} (a : Smooth L) (l : t.Port)
    (n : ℕ) (Dχ : ℕ → ℝ) (hR : 0 < R) (hprice : 2 ≤ guideWidth d R * price t l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ L.g p) (hg₀ : 0 < L.g 0)
    (hχ : ∀ j s, |iteratedDeriv j a.χ s| ≤ Dχ j) :
    let f (v : ℝ) := windowedGuide a l v / (∫ s, windowedGuide a l s)
    Integrable (fun v => |iteratedDeriv n f v|) ∧
      (∫ v, |iteratedDeriv n f v|) ≤
        (64 * Real.pi / (∫ p, L.g p) ^ 2) *
          (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j)) /
            guideWidth d R ^ n := by
  dsimp only
  let W := guideWidth d R
  let L₀ := Lw d R
  let c := ∫ p, L.g p
  let I := ∫ s, windowedGuide a l s
  let cutoff (v : ℝ) := a.χ (v / L₀)
  let C := ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j)
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero (L.guide.1 0).continuous
    ((L.guide.1 0).continuous.integrable_of_hasCompactSupport (powerGuide_hcompact L)) hg hg₀.ne'
  have hI : c ^ 2 / (32 * Real.pi) ≤ I := windowedGuide_integral_lower a l hR hprice hwidth hg
  have hI₀ : 0 < I := (show 0 < c ^ 2 / (32 * Real.pi) by positivity).trans_le hI
  have hp₁ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hprice
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hL₀ : 0 < L₀ := Real.rpow_pos_of_pos hR _
  have hDχ (j : ℕ) : 0 ≤ Dχ j := (abs_nonneg _).trans (hχ j 0)
  have hcut : ContDiff ℝ n cutoff := (a.edges.2.1 n).comp (contDiff_id.div_const _)
  have hcut' (j : ℕ) (v : ℝ) : |iteratedDeriv j cutoff v| ≤ Dχ j * W⁻¹ ^ j := by
    have he : cutoff = fun v => a.χ (L₀⁻¹ * v) := by funext v; dsimp only [cutoff]; rw [div_eq_inv_mul]
    rw [he, iteratedDeriv_comp_const_mul (a.edges.2.1 j), abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hL₀.le) j)]
    have hw := pow_le_pow_left₀ (inv_nonneg.mpr hL₀.le) ((inv_le_inv₀ hL₀ hW).mpr hwidth) j
    exact (mul_le_mul hw (hχ _ _) (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hW.le) j)).trans_eq
      (mul_comm _ _)
  let G (j : ℕ) (v : ℝ) := ((n.choose j : ℝ) * (Dχ (n-j) * W⁻¹ ^ (n-j))) *
    |iteratedDeriv j (guideKernel L l) v|
  let U (v : ℝ) := (∑ j ∈ Finset.range (n+1), G j v) * I⁻¹
  let f (v : ℝ) := windowedGuide a l v / I
  have he : f = fun v => (guideKernel L l v * cutoff v) * I⁻¹ := by
    funext v
    simp only [f, windowedGuide, cutoff, L₀, div_eq_mul_inv]
  have hG (j : ℕ) : Integrable (G j) :=
    ((centeredGuideKernel_jet_L1 L l j hR hp₁).1).const_mul _
  have hU : Integrable U := (integrable_finsetSum _ fun j _ => hG j).mul_const _
  have hpoint (v : ℝ) : |iteratedDeriv n f v| ≤ U v := by
    rw [he, iteratedDeriv_mul_const_field, abs_mul, abs_of_pos (inv_pos.mpr hI₀),
      iteratedDeriv_fun_mul (guideKernel_contDiff L l hR n).contDiffAt hcut.contDiffAt]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hI₀.le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, mul_comm |iteratedDeriv j _ v|,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcut' _ _) (Nat.cast_nonneg _))
      (abs_nonneg _)
  have hf : ContDiff ℝ n f := by rw [he]; exact ((guideKernel_contDiff L l hR n).mul hcut).mul contDiff_const
  have hi : Integrable (fun v => |iteratedDeriv n f v|) :=
    hU.mono' (hf.continuous_iteratedDeriv' n).abs.aestronglyMeasurable
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs, abs_abs] using hpoint v)
  refine ⟨hi, (integral_mono hi hU hpoint).trans ?_⟩
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (hDχ _)
  have hsum : (∫ v, ∑ j ∈ Finset.range (n+1), G j v) ≤ C * (2 * W⁻¹ ^ n) := by
    rw [integral_finsetSum _ (fun j _ => hG j), Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold G
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (centeredGuideKernel_jet_L1 L l j hR hp₁).2
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hDχ _) (pow_nonneg (inv_nonneg.mpr hW.le) _)))).trans_eq ?_
    change (n.choose j : ℝ) * (Dχ (n-j) * W⁻¹ ^ (n-j)) * (2 * (2 : ℝ) ^ j * W⁻¹ ^ j) = _
    calc
      _ = (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j) *
          (2 * (W⁻¹ ^ j * W⁻¹ ^ (n-j))) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj']
  unfold U
  rw [integral_mul_const]
  refine (mul_le_mul hsum ((inv_le_inv₀ hI₀ (by positivity)).mpr hI)
    (inv_nonneg.mpr hI₀.le) (by positivity)).trans_eq ?_
  change C * (2 * W⁻¹ ^ n) * (c ^ 2 / (32 * Real.pi))⁻¹ = (64 * Real.pi / c ^ 2) * C / W ^ n
  rw [inv_pow]
  field_simp
  ring

set_option maxHeartbeats 800000 in
private theorem powerBplus_time_energy {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Integrable (fun v => (|v| * ‖Bplus f (-v)‖) ^ 2) ∧
      (∫ v, (|v| * ‖Bplus f (-v)‖) ^ 2) = ∫ p, ‖deriv f p‖ ^ 2 := by
  let τ := 2 * Real.pi
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hds : HasCompactSupport (deriv f) :=
    hs.of_isClosed_subset (isClosed_tsupport (deriv f)) (tsupport_deriv_subset (f := f))
  have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  have hdfI : Integrable (deriv f) := hdf.continuous.integrable_of_hasCompactSupport hds
  have he (v : ℝ) : Bplus (deriv f) (-v) = (Complex.I * (v : ℂ)) * Bplus f (-v) := by
    simp only [powerBplus_eq_fourier, neg_neg, Real.fourier_deriv hfI
      (hf.differentiable (by simp)) hdfI, smul_eq_mul]
    change (2 * (Real.pi : ℂ) * Complex.I * ↑(v / τ) * (𝓕 f) (v / τ)) / (Real.sqrt τ : ℂ) =
      _ * ((𝓕 f) (v / τ) / (Real.sqrt τ : ℂ))
    have hr : (2 * Real.pi) * (v / τ) = v := by
      change τ * (v / τ) = v
      rw [mul_comm, div_mul_cancel₀ _ hτ.ne']
    have hc : (2 * (Real.pi : ℂ)) * ↑(v / τ) = (v : ℂ) := by exact_mod_cast hr
    rw [mul_comm (2 * (Real.pi : ℂ)) Complex.I, mul_assoc Complex.I, hc, mul_div_assoc]
  have hn (v : ℝ) : ‖Bplus (deriv f) (-v)‖ ^ 2 = (|v| * ‖Bplus f (-v)‖) ^ 2 := by
    rw [he, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [hn] using powerBplus_plancherel hdf hds

set_option maxHeartbeats 800000 in
private theorem powerCenteredGuide_deriv_norm_le (L : Route t) (l : t.Port)
    (hR : 0 < R) (hprice : 2 ≤ guideWidth d R * price t l)
    (G₀ G₁ : ℝ) (hG₀ : ∀ p, |L.g p| ≤ G₀) (hG₁ : ∀ p, |deriv L.g p| ≤ G₁)
    {p : ℝ} (hp : p ∈ Icc (-(guideWidth d R)⁻¹) (guideWidth d R)⁻¹) :
    ‖deriv (powerCenteredGuide L l) p‖ ≤
      Real.sqrt (guideWidth d R) * guideWidth d R * (G₀ + 2 * G₁) := by
  let W := guideWidth d R
  let q := price t l
  let z := (p + q) / q
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hq : 0 < q := pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 2).trans_le hprice) hW.le
  have hWq : 2 * W⁻¹ ≤ q := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hW).mpr (by rwa [mul_comm])
  have hp' := abs_le.mpr hp
  have hz₀ : 1 / 2 ≤ z := by
    apply (le_div_iff₀ hq).mpr
    linarith only [hp.1, hWq]
  have hz₁ : z ≤ 2 := by
    apply (div_le_iff₀ hq).mpr
    linarith only [hp.2, hWq, (inv_pos.mpr hW).le]
  have hz : 0 < z := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hz₀
  have hsq : Real.sqrt z ≤ 2 := (Real.sqrt_le_sqrt hz₁).trans (by norm_num)
  have hsq₀ : 1 ≤ 2 * Real.sqrt z := by
    have he : (1 / 2 : ℝ) ≤ Real.sqrt z := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)]
      exact Real.sqrt_le_sqrt (by linarith only [hz₀])
    linarith only [he]
  have hqinv : q⁻¹ ≤ W := by
    rw [← one_div, div_le_iff₀ hq, mul_comm]
    exact (by norm_num : (1 : ℝ) ≤ 2).trans (by simpa only [mul_comm q W] using hprice)
  have hD₀ : 0 ≤ q⁻¹ / (2 * Real.sqrt z) :=
    div_nonneg (inv_nonneg.mpr hq.le) (by positivity)
  have hD₁ : q⁻¹ / (2 * Real.sqrt z) ≤ W :=
    (div_le_self (inv_nonneg.mpr hq.le) hsq₀).trans hqinv
  have hD : HasDerivAt (fun s : ℝ => Real.sqrt ((s + q) / q))
      (q⁻¹ / (2 * Real.sqrt z)) p := by
    have hlin : HasDerivAt (fun s : ℝ => (s + q) / q) q⁻¹ p := by
      simpa only [id_eq, one_div] using (((hasDerivAt_id p).add_const q).div_const q)
    exact hlin.sqrt hz.ne'
  have hgs : ContDiff ℝ ∞ L.g := contDiff_infty.mpr L.guide.1
  have hdg : HasDerivAt (fun s : ℝ => L.g (W * s)) (deriv L.g (W*p) * W) p := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hgs.differentiable (by simp) (W * p)).hasDerivAt.comp p ((hasDerivAt_id p).const_mul W)
  have hder := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p
    ((hD.mul_const (Real.sqrt W)).mul hdg)).deriv
  have he : deriv (powerCenteredGuide L l) p =
      (↑(Real.sqrt z * Real.sqrt W * (deriv L.g (W*p) * W) +
        (q⁻¹ / (2 * Real.sqrt z) * Real.sqrt W) * L.g (W*p) : ℝ) : ℂ) := by
    rw [add_comm]
    exact hder
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg hW.le, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg hD₀]
  have hG₁₀ : 0 ≤ G₁ := (abs_nonneg _).trans (hG₁ (W*p))
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg W))
    (mul_le_mul_of_nonneg_right (hG₁ (W*p)) hW.le)
    (mul_nonneg (abs_nonneg _) hW.le) (mul_nonneg (by norm_num) (Real.sqrt_nonneg W))
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right hD₁ (Real.sqrt_nonneg W)) (hG₀ (W*p))
    (abs_nonneg _) (mul_nonneg hW.le (Real.sqrt_nonneg W))
  exact (add_le_add h₁ h₂).trans_eq (by change _ = Real.sqrt W * W * _; ring)

set_option maxHeartbeats 800000 in
private theorem centeredGuideMoment_frequency_deriv_energy (L : Route t) (l : t.Port) (n : ℕ)
    (hR : 0 < R) (hprice : 2 ≤ guideWidth d R * price t l)
    (G₀ G₁ : ℝ) (hG₀ : ∀ p, |L.g p| ≤ G₀) (hG₁ : ∀ p, |deriv L.g p| ≤ G₁) :
    let W := guideWidth d R
    let D := 2 * ((2 * (n : ℝ) + 1) * G₀ + 2 * G₁)
    (∫ p, ‖deriv (powerGuideMoment n (powerCenteredGuide L l)) p‖ ^ 2) ≤
      (D * W * W⁻¹ ^ n) ^ 2 := by
  dsimp only
  let W := guideWidth d R
  let q := price t l
  let f := powerCenteredGuide L l
  let S := Icc (-W⁻¹) W⁻¹
  let H := (2 * (n : ℝ) + 1) * G₀ + 2 * G₁
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hG₀' : 0 ≤ G₀ := (abs_nonneg _).trans (hG₀ 0)
  have hG₁' : 0 ≤ G₁ := (abs_nonneg _).trans (hG₁ 0)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hp₁ : 1 < W * q := (by norm_num : (1 : ℝ) < 2).trans_le hprice
  have hfc := powerCenteredGuide_contDiff L l hR hp₁
  have hfs := powerCenteredGuide_support L l hR
  have hdc := (contDiff_infty_iff_deriv.mp (powerGuideMoment_contDiff hfc n)).2.continuous
  have hsupport : tsupport (deriv (powerGuideMoment n f)) ⊆ S := by
    refine tsupport_deriv_subset.trans (closure_minimal ?_ isClosed_Icc)
    intro p hp
    apply hfs
    apply subset_closure
    intro hz
    exact hp (by simp [powerGuideMoment, f, hz])
  have hfB (p : ℝ) (hp : p ∈ S) : ‖f p‖ ≤ 2 * Real.sqrt W * G₀ := by
    have hq : 0 < q := pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 1).trans hp₁) hW.le
    have hmargin : W⁻¹ ≤ q := by
      rw [← one_div, div_le_iff₀ hW, mul_comm]
      exact hp₁.le
    have hz : (p + q) / q ≤ 2 := (div_le_iff₀ hq).mpr (by linarith only [hp.2, hmargin])
    have hs : Real.sqrt ((p + q) / q) ≤ 2 := (Real.sqrt_le_sqrt hz).trans (by norm_num)
    change ‖((↑(Real.sqrt ((p+q)/q) * Real.sqrt W * L.g (W*p) : ℝ)) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg W)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg W)) (hG₀ (W*p))
      (abs_nonneg _) (by positivity)
  have hpoint (p : ℝ) (hp : p ∈ S) :
      ‖deriv (powerGuideMoment n f) p‖ ≤ Real.sqrt W * W * W⁻¹ ^ n * H := by
    let b (p : ℝ) : ℂ := -Complex.I * (p : ℂ)
    have hb : HasDerivAt b (-Complex.I) p := by
      have he := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p (hasDerivAt_id p)).const_mul
        (-Complex.I)
      simpa only [b, Function.comp_def, id_eq, Complex.ofRealCLM_apply, Complex.ofReal_one,
        mul_one] using he
    have hbp : ‖b p‖ ≤ W⁻¹ := by
      simp only [b, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr hp
    have hfD := (hfc.differentiable (by simp) p).hasDerivAt
    have he : deriv (powerGuideMoment n f) p =
        ((n : ℂ) * b p ^ (n-1) * (-Complex.I)) * f p + b p ^ n * deriv f p :=
      ((hb.pow n).mul hfD).deriv
    have hfdB : ‖deriv f p‖ ≤ Real.sqrt W * W * (G₀ + 2 * G₁) :=
      powerCenteredGuide_deriv_norm_le L l hR hprice G₀ G₁ hG₀ hG₁ hp
    rw [he]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_natCast, norm_pow, norm_neg, Complex.norm_I, mul_one]
    have hp₀ : 0 ≤ W⁻¹ := (inv_nonneg.mpr hW.le)
    have hterm₀ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbp (n-1)) (Nat.cast_nonneg n))
      (hfB p hp) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ _))
    have hterm₁ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbp n) hfdB
      (norm_nonneg _) (pow_nonneg hp₀ _)
    refine (add_le_add hterm₀ hterm₁).trans_eq ?_
    have hn : (n : ℝ) * W⁻¹ ^ (n - 1) = (n : ℝ) * (W * W⁻¹ ^ n) := by
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_one_sub_one, pow_succ, ← mul_assoc W, mul_comm W (W⁻¹ ^ n)]
        rw [mul_assoc, mul_inv_cancel₀ hW.ne', mul_one]
    rw [hn]
    dsimp only [H]
    ring
  let A := Real.sqrt W * W * W⁻¹ ^ n * H
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcomp : HasCompactSupport (deriv (powerGuideMoment n f)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupport
  have hi : Integrable (fun p => ‖deriv (powerGuideMoment n f) p‖ ^ 2) :=
    powerIntegrable_sq hdc hcomp
  have hfin : volume S < ⊤ := isCompact_Icc.measure_lt_top
  have hconst : IntegrableOn (fun _ : ℝ => A ^ 2) S :=
    integrableOn_const hfin.ne
  have hInd : Integrable (S.indicator (fun _ => A ^ 2)) :=
    hconst.integrable_indicator measurableSet_Icc
  change (∫ p, ‖deriv (powerGuideMoment n f) p‖ ^ 2) ≤ (2 * H * W * W⁻¹ ^ n) ^ 2
  calc
    _ ≤ ∫ p, S.indicator (fun _ => A ^ 2) p := by
      apply integral_mono hi hInd
      intro p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
        exact pow_le_pow_left₀ (norm_nonneg _) (hpoint p hp) 2
      · rw [Set.indicator_of_notMem hp]
        have hz : deriv (powerGuideMoment n f) p = 0 := by
          by_contra hne
          exact hp (hsupport (subset_closure hne))
        simp [hz]
    _ = (2 * W⁻¹) * A ^ 2 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (neg_le_self (inv_nonneg.mpr hW.le))]
      ring
    _ = 2 * (H * W * W⁻¹ ^ n) ^ 2 := by
      dsimp only [A]
      rw [show (Real.sqrt W * W * W⁻¹ ^ n * H) ^ 2 =
        (Real.sqrt W) ^ 2 * (W * W⁻¹ ^ n * H) ^ 2 by ring, Real.sq_sqrt hW.le]
      field_simp
    _ ≤ _ := by nlinarith only [sq_nonneg (H * W * W⁻¹ ^ n), show
      (2 * H * W * W⁻¹ ^ n) ^ 2 = 4 * (H * W * W⁻¹ ^ n) ^ 2 by ring]

private theorem power_weightedProduct_integral {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hf₀ : ∀ v, 0 ≤ f v) (hg₀ : ∀ v, 0 ≤ g v)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hIf : Integrable (fun v => f v ^ 2)) (hIg : Integrable (fun v => g v ^ 2))
    (hEf : (∫ v, f v ^ 2) ≤ a ^ 2) (hEg : (∫ v, g v ^ 2) ≤ b ^ 2) :
    Integrable (fun v => f v * g v) ∧ (∫ v, f v * g v) ≤ a * b := by
  let e (v : ℝ) := ((b / a) * f v ^ 2 + (a / b) * g v ^ 2) / 2
  have hI : Integrable e := ((hIf.const_mul _).add (hIg.const_mul _)).div_const _
  have hbound (v : ℝ) : f v * g v ≤ e v := by
    have he : (2 * a * b) * (e v - f v * g v) = (b * f v - a * g v) ^ 2 := by
      dsimp only [e]
      field_simp
      ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ sq_nonneg _) (by positivity))
  have hfg : Integrable (fun v => f v * g v) := hI.mono'
    (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf₀ _) (hg₀ _))]
      exact hbound v)
  refine ⟨hfg, (integral_mono hfg hI hbound).trans ?_⟩
  unfold e
  rw [integral_div, integral_add (hIf.const_mul _) (hIg.const_mul _), integral_const_mul,
    integral_const_mul]
  have he := add_le_add (mul_le_mul_of_nonneg_left hEf (div_nonneg hb.le ha.le))
    (mul_le_mul_of_nonneg_left hEg (div_nonneg ha.le hb.le))
  refine (div_le_div_of_nonneg_right he (by norm_num)).trans_eq ?_
  field_simp
  ring

private theorem centeredGuideMoment_weighted_product_L1 (L : Route t) (l : t.Port) (i j : ℕ)
    (hR : 0 < R) (hprice : 1 < guideWidth d R * price t l)
    {D : ℝ} (hD : 0 < D)
    (hfreq : (∫ p, ‖deriv (powerGuideMoment i (powerCenteredGuide L l)) p‖ ^ 2) ≤
      (D * guideWidth d R * (guideWidth d R)⁻¹ ^ i) ^ 2) :
    let W := guideWidth d R
    let f := powerCenteredGuide L l
    let G (n : ℕ) (v : ℝ) := ‖Bplus (powerGuideMoment n f) (-v)‖
    Integrable (fun v => |v| * (G i v * G j v)) ∧
      (∫ v, |v| * (G i v * G j v)) ≤ 2 * D * W * W⁻¹ ^ (i+j) := by
  dsimp only
  let W := guideWidth d R
  let f := powerCenteredGuide L l
  let G (n : ℕ) (v : ℝ) := ‖Bplus (powerGuideMoment n f) (-v)‖
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hcf := powerCenteredGuide_contDiff L l hR hprice
  have hcompact : HasCompactSupport f := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) (powerCenteredGuide_support L l hR)
  have hc (n : ℕ) : Continuous (G n) :=
    (powerBplus_contDiff (powerGuideMoment_contDiff hcf n)
      (powerGuideMoment_compact hcompact n)).continuous.norm
  obtain ⟨hi, he⟩ := powerBplus_time_energy (powerGuideMoment_contDiff hcf i)
    (powerGuideMoment_compact hcompact i)
  obtain ⟨hj, hEj⟩ := powerBplus_centered_moment_energy L l j hR hprice
  have hiB : (∫ v, (|v| * G i v) ^ 2) ≤ (D * W * W⁻¹ ^ i) ^ 2 := by
    change (∫ v, (|v| * ‖Bplus (powerGuideMoment i f) (-v)‖) ^ 2) ≤ _
    rw [he]
    exact hfreq
  have hjB : (∫ v, G j v ^ 2) ≤ (2 * W⁻¹ ^ j) ^ 2 :=
    hEj.trans (by nlinarith only [sq_nonneg (W⁻¹ ^ j)])
  have ha : 0 < D * W * W⁻¹ ^ i := by positivity
  have hb : 0 < 2 * W⁻¹ ^ j := by positivity
  have hprod := power_weightedProduct_integral (continuous_abs.mul (hc i)) (hc j)
    (fun v => mul_nonneg (abs_nonneg _) (norm_nonneg _)) (fun _ => norm_nonneg _)
    ha hb hi hj hiB hjB
  refine ⟨by simpa only [Pi.mul_apply, G, mul_assoc] using hprod.1, ?_⟩
  calc
    _ ≤ (D * W * W⁻¹ ^ i) * (2 * W⁻¹ ^ j) := by simpa only [Pi.mul_apply, G, mul_assoc] using hprod.2
    _ = _ := by rw [pow_add]; ring

private theorem centeredGuideKernel_jet_weighted_L1 (L : Route t) (l : t.Port) (n : ℕ)
    (hR : 0 < R) (hprice : 1 < guideWidth d R * price t l) {D : ℝ} (hD : 0 < D)
    (hfreq : ∀ i ≤ n, (∫ p, ‖deriv (powerGuideMoment i (powerCenteredGuide L l)) p‖ ^ 2) ≤
      (D * guideWidth d R * (guideWidth d R)⁻¹ ^ i) ^ 2) :
    Integrable (fun v => |v| * |iteratedDeriv n (guideKernel L l) v|) ∧
      (∫ v, |v| * |iteratedDeriv n (guideKernel L l) v|) ≤
        2 * D * guideWidth d R * (2 : ℝ) ^ n * (guideWidth d R)⁻¹ ^ n := by
  let W := guideWidth d R
  let B (j : ℕ) (v : ℝ) := ‖Bplus (powerGuideMoment j (powerCenteredGuide L l)) (-v)‖
  let G (j : ℕ) (v : ℝ) := (n.choose j : ℝ) * (|v| * (B j v * B (n-j) v))
  let H (v : ℝ) := ∑ j ∈ Finset.range (n+1), G j v
  have hG (j : ℕ) (hj : j ∈ Finset.range (n+1)) : Integrable (G j) :=
    ((centeredGuideMoment_weighted_product_L1 L l j (n-j) hR hprice hD
      (hfreq j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).1).const_mul _
  have hH : Integrable H := integrable_finsetSum _ hG
  have hpoint (v : ℝ) : |v| * |iteratedDeriv n (guideKernel L l) v| ≤ H v := by
    rw [centeredGuideKernel_jet_formula L l n v hR hprice]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _))
      (abs_nonneg _)).trans_eq ?_
    unfold H
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast, mul_assoc]
    unfold G B
    ring
  have hi : Integrable (fun v => |v| * |iteratedDeriv n (guideKernel L l) v|) := by
    apply hH.mono' (continuous_abs.mul
      ((guideKernel_contDiff L l hR n).continuous_iteratedDeriv' n).abs).aestronglyMeasurable
    exact ae_of_all _ (fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hpoint v)
  refine ⟨hi, (integral_mono hi hH hpoint).trans ?_⟩
  unfold H
  rw [integral_finsetSum _ hG]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 * D * W * W⁻¹ ^ n) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      unfold G
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [B, Nat.add_sub_of_le hj'] using
        (centeredGuideMoment_weighted_product_L1 L l j (n-j) hR hprice hD (hfreq j hj')).2
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      change _ = 2 * D * W * (2 : ℝ) ^ n * W⁻¹ ^ n
      ring

/-- A uniform spectral derivative energy bound gives the physical first
absolute time moment of each normalized guide derivative. -/
private theorem normalizedWindowedGuide_jet_weighted_L1_of_frequency_energy {L : Route t} (a : Smooth L) (l : t.Port)
    (n : ℕ) (Dχ : ℕ → ℝ) (hR : 0 < R) (hprice : 2 ≤ guideWidth d R * price t l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ L.g p) (hg₀ : 0 < L.g 0)
    (hχ : ∀ j s, |iteratedDeriv j a.χ s| ≤ Dχ j) {D : ℝ} (hD : 0 < D)
    (hfreq : ∀ i ≤ n, (∫ p, ‖deriv (powerGuideMoment i (powerCenteredGuide L l)) p‖ ^ 2) ≤
      (D * guideWidth d R * (guideWidth d R)⁻¹ ^ i) ^ 2) :
    let f (v : ℝ) := windowedGuide a l v / (∫ s, windowedGuide a l s)
    Integrable (fun v => |v * iteratedDeriv n f v|) ∧
      (∫ v, |v * iteratedDeriv n f v|) ≤
        (64 * Real.pi / (∫ p, L.g p) ^ 2) * D * guideWidth d R *
          (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j)) /
            guideWidth d R ^ n := by
  dsimp only
  let W := guideWidth d R
  let L₀ := Lw d R
  let c := ∫ p, L.g p
  let I := ∫ s, windowedGuide a l s
  let cutoff (v : ℝ) := a.χ (v / L₀)
  let C := ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j)
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero (L.guide.1 0).continuous
    ((L.guide.1 0).continuous.integrable_of_hasCompactSupport (powerGuide_hcompact L)) hg hg₀.ne'
  have hI : c ^ 2 / (32 * Real.pi) ≤ I := windowedGuide_integral_lower a l hR hprice hwidth hg
  have hI₀ : 0 < I := (show 0 < c ^ 2 / (32 * Real.pi) by positivity).trans_le hI
  have hp₁ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hprice
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hL₀ : 0 < L₀ := Real.rpow_pos_of_pos hR _
  have hDχ (j : ℕ) : 0 ≤ Dχ j := (abs_nonneg _).trans (hχ j 0)
  have hcut : ContDiff ℝ n cutoff := (a.edges.2.1 n).comp (contDiff_id.div_const _)
  have hcut' (j : ℕ) (v : ℝ) : |iteratedDeriv j cutoff v| ≤ Dχ j * W⁻¹ ^ j := by
    have he : cutoff = fun v => a.χ (L₀⁻¹ * v) := by funext v; dsimp only [cutoff]; rw [div_eq_inv_mul]
    rw [he, iteratedDeriv_comp_const_mul (a.edges.2.1 j), abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hL₀.le) j)]
    have hw := pow_le_pow_left₀ (inv_nonneg.mpr hL₀.le) ((inv_le_inv₀ hL₀ hW).mpr hwidth) j
    exact (mul_le_mul hw (hχ _ _) (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hW.le) j)).trans_eq
      (mul_comm _ _)
  let G (j : ℕ) (v : ℝ) := ((n.choose j : ℝ) * (Dχ (n-j) * W⁻¹ ^ (n-j))) *
    (|v| * |iteratedDeriv j (guideKernel L l) v|)
  let U (v : ℝ) := (∑ j ∈ Finset.range (n+1), G j v) * I⁻¹
  let f (v : ℝ) := windowedGuide a l v / I
  have he : f = fun v => (guideKernel L l v * cutoff v) * I⁻¹ := by
    funext v
    simp only [f, windowedGuide, cutoff, L₀, div_eq_mul_inv]
  have hG (j : ℕ) (hj : j ∈ Finset.range (n+1)) : Integrable (G j) :=
    ((centeredGuideKernel_jet_weighted_L1 L l j hR hp₁ hD fun i hi =>
      hfreq i (hi.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).1).const_mul _
  have hU : Integrable U := (integrable_finsetSum _ hG).mul_const _
  have hpoint (v : ℝ) : |v * iteratedDeriv n f v| ≤ U v := by
    rw [abs_mul, he, iteratedDeriv_mul_const_field, abs_mul, abs_of_pos (inv_pos.mpr hI₀),
      iteratedDeriv_fun_mul (guideKernel_contDiff L l hR n).contDiffAt hcut.contDiffAt,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hI₀.le)
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (n.choose j) : (0 : ℝ) ≤ (n.choose j : ℝ))]
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hcut' (n-j) v) (abs_nonneg (iteratedDeriv j (guideKernel L l) v)))
      (mul_nonneg (abs_nonneg v) (Nat.cast_nonneg (n.choose j)))
    unfold G
    calc
      _ = (|v| * (n.choose j : ℝ)) *
          (|iteratedDeriv j (guideKernel L l) v| * |iteratedDeriv (n-j) cutoff v|) := by ring
      _ ≤ _ := hm.trans_eq (by ring)
  have hf : ContDiff ℝ n f := by
    rw [he]
    exact ((guideKernel_contDiff L l hR n).mul hcut).mul contDiff_const
  have hi : Integrable (fun v => |v * iteratedDeriv n f v|) :=
    hU.mono' (continuous_id.mul (hf.continuous_iteratedDeriv' n)).abs.aestronglyMeasurable
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs, abs_abs] using hpoint v)
  refine ⟨hi, (integral_mono hi hU hpoint).trans ?_⟩
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (hDχ _)
  have hsum : (∫ v, ∑ j ∈ Finset.range (n+1), G j v) ≤ C * (2 * D * W * W⁻¹ ^ n) := by
    rw [integral_finsetSum _ hG, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold G
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left
      (centeredGuideKernel_jet_weighted_L1 L l j hR hp₁ hD fun i hi => hfreq i (hi.trans hj')).2
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hDχ _) (pow_nonneg (inv_nonneg.mpr hW.le) _)))).trans_eq ?_
    change (n.choose j : ℝ) * (Dχ (n-j) * W⁻¹ ^ (n-j)) *
        (2 * D * W * (2 : ℝ) ^ j * W⁻¹ ^ j) = _
    calc
      _ = (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j) *
          (2 * D * W * (W⁻¹ ^ j * W⁻¹ ^ (n-j))) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj']
  unfold U
  rw [integral_mul_const]
  refine (mul_le_mul hsum ((inv_le_inv₀ hI₀ (by positivity)).mpr hI)
    (inv_nonneg.mpr hI₀.le) (by positivity)).trans_eq ?_
  change C * (2 * D * W * W⁻¹ ^ n) * (c ^ 2 / (32 * Real.pi))⁻¹ =
    (64 * Real.pi / c ^ 2) * D * W * C / W ^ n
  rw [inv_pow]
  field_simp
  ring

/-- For a fixed guide and cutoff, all physical normalized guide jets have
a first absolute time moment at the guide width. -/
theorem normalizedWindowedGuide_jet_weighted_L1 {L : Route t} (a : Smooth L) (l : t.Port)
    (n : ℕ) (Dχ : ℕ → ℝ) (hR : 0 < R) (hprice : 2 ≤ guideWidth d R * price t l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ L.g p) (hg₀ : 0 < L.g 0)
    (hχ : ∀ j s, |iteratedDeriv j a.χ s| ≤ Dχ j) (G₀ G₁ : ℝ)
    (hG₀ : ∀ p, |L.g p| ≤ G₀) (hG₁ : ∀ p, |deriv L.g p| ≤ G₁) :
    let f (v : ℝ) := windowedGuide a l v / (∫ s, windowedGuide a l s)
    let D := 1 + 2 * ((2 * (n : ℝ) + 1) * G₀ + 2 * G₁)
    Integrable (fun v => |v * iteratedDeriv n f v|) ∧
      (∫ v, |v * iteratedDeriv n f v|) ≤
        (64 * Real.pi / (∫ p, L.g p) ^ 2) * D * guideWidth d R *
          (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j)) /
            guideWidth d R ^ n := by
  let W := guideWidth d R
  let D := 1 + 2 * ((2 * (n : ℝ) + 1) * G₀ + 2 * G₁)
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hG₀' : 0 ≤ G₀ := (abs_nonneg _).trans (hG₀ 0)
  have hG₁' : 0 ≤ G₁ := (abs_nonneg _).trans (hG₁ 0)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine normalizedWindowedGuide_jet_weighted_L1_of_frequency_energy
    a l n Dχ hR hprice hwidth hg hg₀ hχ hD ?_
  intro i hi
  have hDi : 2 * ((2 * (i : ℝ) + 1) * G₀ + 2 * G₁) ≤ D := by
    have hic : (i : ℝ) ≤ n := Nat.cast_le.mpr hi
    have hm := mul_le_mul_of_nonneg_right (show 2 * (i : ℝ) + 1 ≤ 2 * n + 1 by linarith) hG₀'
    dsimp only [D]
    linarith only [hm]
  refine (centeredGuideMoment_frequency_deriv_energy L l i hR hprice G₀ G₁ hG₀ hG₁).trans ?_
  gcongr

end GuideEnvelope

/-- With fixed mesh, the guide bandwidth is eventually smaller than the
lowest port price by a factor of at least two, uniformly on the schedule. -/
theorem poweredGuide_scales_eventually (d : Mesh) :
    ∀ᶠ R : ℝ in atTop, guideWidth d R ≤ Lw d R ∧
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀) (l : t.Port),
        2 ≤ guideWidth d R * price t l := by
  have hδ := d.positive.2.1
  have hζ := d.positive.2.2.1.1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (half_pos hζ)).eventually (eventually_ge_atTop (2 / d.δ))]
    with R hR hlarge
  have hRpos := zero_lt_one.trans_le hR
  have hgp : 2 ≤ guideWidth d R * gap d R := by
    rw [guideWidth, gap, Real.rpow_add hRpos, Real.rpow_one,
      show R * R ^ (d.ζ / 2) * (d.δ / R) = d.δ * R ^ (d.ζ / 2) by
        field_simp]
    rw [div_le_iff₀ hδ] at hlarge
    exact hlarge.trans_eq (mul_comm _ _)
  refine ⟨Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hζ]), ?_⟩
  intro F s₀ t l
  have hj : (1 : ℝ) ≤ t.freq l := by
    have hm := t.whole.mapsTo (Set.mem_univ (t.index l))
    exact_mod_cast hm.2.1
  have hgap : 0 ≤ gap d R := div_nonneg hδ.le hRpos.le
  exact hgp.trans (mul_le_mul_of_nonneg_left
    (by unfold price massLevel; simpa only [one_mul] using mul_le_mul_of_nonneg_right hj hgap)
    (Real.rpow_nonneg hRpos.le _))

/-- The physical slot period times the normalized window variation scale
tends to zero for every fixed mesh and cutoff derivative bound. -/
theorem poweredGuide_variation_scale_tendsto (d : Mesh) (Dχ : ℝ) :
    Tendsto (fun R : ℝ => (τ₀ d * R) *
      (2 / guideWidth d R + Dχ / Lw d R)) atTop (𝓝 0) := by
  have hζ := d.positive.2.2.1.1
  have h₁ := (tendsto_rpow_neg_atTop (half_pos hζ)).const_mul (τ₀ d * 2)
  have h₂ := (tendsto_rpow_neg_atTop hζ).const_mul (τ₀ d * Dχ)
  have hlim : Tendsto (fun R : ℝ =>
      (τ₀ d * 2) * R ^ (-(d.ζ / 2)) + (τ₀ d * Dχ) * R ^ (-d.ζ)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using h₁.add h₂
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hpow (s : ℝ) : R ^ (-s) = R / R ^ (1 + s) := by
    rw [show -s = 1 - (1 + s) by ring, Real.rpow_sub hR, Real.rpow_one]
  rw [hpow, hpow]
  unfold guideWidth Lw
  ring

/-- Every real power is beaten by some fixed power of calendar spacing
relative to guide width, for each fixed positive mesh exponent. -/
theorem poweredGuide_poisson_scale_rapid (d : Mesh) (p : ℝ) :
    ∃ k : ℕ, 2 ≤ k ∧ Tendsto (fun R : ℝ => R ^ p * ((τ₀ d * R) / guideWidth d R) ^ k)
      atTop (𝓝 0) := by
  have hζ := half_pos d.positive.2.2.1.1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (p / (d.ζ / 2))
  let k := max 2 k₀
  have hk : 2 ≤ k := le_max_left _ _
  have hk' : p / (d.ζ / 2) < (k : ℝ) := hk₀.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have hp := (div_lt_iff₀ hζ).mp hk'
  have hn : 0 < (k : ℝ) * (d.ζ / 2) - p := sub_pos.mpr hp
  refine ⟨k, hk, ?_⟩
  have hlim := (tendsto_rpow_neg_atTop hn).const_mul (τ₀ d ^ k)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hscale : (τ₀ d * R) / guideWidth d R = τ₀ d * R ^ (-(d.ζ / 2)) := by
    rw [mul_div_assoc, guideWidth, show -(d.ζ / 2) = 1 - (1 + d.ζ / 2) by ring,
      Real.rpow_sub hR, Real.rpow_one]
  rw [hscale, mul_pow, ← Real.rpow_natCast (R ^ (-(d.ζ / 2))) k, ← Real.rpow_mul hR.le]
  calc
    _ = τ₀ d ^ k * R ^ (p + (-(d.ζ / 2)) * (k : ℝ)) := by congr 1; ring
    _ = _ := by rw [Real.rpow_add hR]; ring

section InstalledGuide

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ}
variable (a : Smooth Q.route)

/-- The order-zero supremum for the translated guide entering the installed
channel comparison. -/
theorem shiftedPaymentKernel_abs_le (l : Q.timing.Port) (u : ℝ)
    (hprice : 2 ≤ guideWidth d R * price Q.timing l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ Q.route.g p) (hg₀ : 0 < Q.route.g 0) :
    |shiftedPaymentKernel Q a l u| ≤ 64 / guideWidth d R :=
  normalizedWindowedGuide_le a l _ (power_radius_pos h) hprice hwidth hg hg₀

/-- The order-zero guide error in scaled power is bounded by the period
times the normalized variation, multiplied by the actual frozen drift. -/
theorem poweredKernel_scaled_slot_variation_le (r₀ : Fin Q.timing.rounds)
    {y Dχ : ℝ} (hy : 0 < y)
    (hprice : ∀ l, 2 ≤ guideWidth d R * price Q.timing l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ Q.route.g p) (hg₀ : 0 < Q.route.g 0)
    (hχ : ∀ s, |deriv a.χ s| ≤ Dχ) :
    R ^ 2 * (∑ j : Fin Q.timing.slots,
      |frozenPowerPayment Q.timing y (thermalRoundPort Q.timing r₀ j)| *
      ∫ v, |deriv (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v|) ≤
      (τ₀ d * R) * frozenRoundDrift d F R y *
        ((64 * Real.pi / (∫ p, Q.route.g p) ^ 2) *
          (2 / guideWidth d R + Dχ / Lw d R)) := by
  have hR := power_radius_pos h
  let T := τ₀ d * R
  have hT : 0 < T := power_period_pos (d := d) hR
  let P (j : Fin Q.timing.slots) := frozenPowerPayment Q.timing y (thermalRoundPort Q.timing r₀ j)
  let vbound := (64 * Real.pi / (∫ p, Q.route.g p) ^ 2) *
    (2 / guideWidth d R + Dχ / Lw d R)
  have hP (j : Fin Q.timing.slots) : 0 ≤ P j := by
    unfold P frozenPowerPayment frozenThermalContact
    rw [neg_mul, neg_neg]
    have hn := nThermal_pos d F hy
      (Q.timing.lineAt (thermalRoundPort Q.timing r₀ j))
      (Q.timing.freq (thermalRoundPort Q.timing r₀ j) - 1)
    have hδ := d.positive.2.1
    positivity
  have hV (j : Fin Q.timing.slots) :
      (∫ v, |deriv (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v|) ≤ vbound :=
    normalizedWindowedGuide_variation_le a _ hR (hprice _) hwidth hg hg₀ hχ
  have hsum : R ^ 2 * (∑ j, P j) = T * frozenRoundDrift d F R y := by
    have he := frozenPowerPayment_sum Q.timing r₀ y hR
    change (∑ j, P j) / T = frozenRoundDrift d F R y / R ^ 2 at he
    have he' := (div_eq_div_iff hT.ne' (pow_ne_zero 2 hR.ne')).mp he
    simpa only [mul_comm] using he'
  calc
    _ ≤ R ^ 2 * ∑ j : Fin Q.timing.slots, P j * vbound := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
      apply Finset.sum_le_sum
      intro j _
      change |P j| * _ ≤ _
      rw [abs_of_nonneg (hP j)]
      exact mul_le_mul_of_nonneg_left (hV j) (hP j)
    _ = T * frozenRoundDrift d F R y * vbound := by
      rw [← Finset.sum_mul, ← mul_assoc, hsum]

/-- A nonzero temporal jet uses only ports that have already completed; its
contact prefix lies within one slot step and four flight widths of the
scaled date. -/
theorem shiftedPaymentJet_support (l : Q.timing.Port) (u : ℝ) (n : ℕ)
    (hk : iteratedDeriv n (shiftedPaymentKernel Q a l) u ≠ 0) :
    l.val < poweredDatePrefix Q.timing u ∧
      thermalPrefixDate Q.timing l.val ≤ u / R ^ 3 ∧
      u / R ^ 3 - thermalPrefixDate Q.timing l.val ≤
        (3 + 4 * Lw d R) / R ^ 3 + τ₀ d / R ^ 2 := by
  have hR := power_radius_pos h
  have hR₃ := pow_pos hR 3
  have hL : 0 ≤ Lw d R := Real.rpow_nonneg hR.le _
  unfold shiftedPaymentKernel at hk
  rw [iteratedDeriv_comp_sub_const] at hk
  have hm := ((power_tsupport_iteratedDeriv n).trans (poweredKernel_tsupport a l)) (subset_closure hk)
  have hport : Q.timing.date l = 3 + thermalPrefixDate Q.timing (l.val+1) * R ^ 3 := by
    rw [thermalPrefixDate_port Q.timing hR, loadTime]
    ring
  have htime : retTime Q.timing l = Q.timing.date l + 3 * Lw d R := by
    unfold retTime portTime
    ring
  change -(Lw d R) ≤ u - retTime Q.timing l ∧ u - retTime Q.timing l ≤ Lw d R at hm
  rw [htime] at hm
  have hdate : Q.timing.date l ≤ u := by linarith only [hm.1, hL]
  refine ⟨(poweredDatePrefix_port_iff Q.timing hR l u).mp hdate, ?_, ?_⟩
  · refine (thermalPrefixDate_monotone Q.timing hR (Nat.le_succ _)).trans ?_
    apply (le_div_iff₀ hR₃).mpr
    linarith only [hport, hdate]
  · have hp : thermalPrefixDate Q.timing (l.val+1) =
        thermalPrefixDate Q.timing l.val + thermalSlotStep Q.timing := by
      rw [thermalPrefixDate_eq_slotStep, thermalPrefixDate_eq_slotStep, Nat.cast_add, Nat.cast_one]
      ring
    have he : u / R ^ 3 - thermalPrefixDate Q.timing (l.val + 1) ≤ (3 + 4 * Lw d R) / R ^ 3 := by
      rw [sub_le_iff_le_add, ← mul_div_cancel_right₀ (thermalPrefixDate Q.timing (l.val+1)) hR₃.ne',
        ← add_div]
      apply div_le_div_of_nonneg_right _ hR₃.le
      linarith only [hport, hm.2]
    linarith only [he, hp, poweredDatePrefix_slot_le Q.timing hR]

/-- Every jet vanishes on the suffix beyond the associated sharp date. -/
theorem shiftedPaymentJet_zero_of_suffix (l : Q.timing.Port) (u : ℝ) (n : ℕ)
    (hl : poweredDatePrefix Q.timing u ≤ l.val) :
    iteratedDeriv n (shiftedPaymentKernel Q a l) u = 0 := by
  by_contra hne
  exact (Nat.not_lt_of_ge hl) (shiftedPaymentJet_support a l u n hne).1

/-- Absolute mass of any jet on a complete physical slot lattice. -/
theorem poweredKernel_slot_abs_quadrature (r₀ : Fin Q.timing.rounds)
    (j : Fin Q.timing.slots) (u : ℝ) (n : ℕ)
    (hbegin : loadTime R + 3 + τ₀ d * R + 4 * Lw d R ≤ u)
    (hend : u < Q.timing.endDate * R ^ 3 + 3 + 2 * Lw d R) :
    (τ₀ d * R) * (∑ r : Fin Q.timing.rounds,
      |iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u|) ≤
      (∫ v, |iteratedDeriv n (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v|) +
        (τ₀ d * R) * ∫ v,
          |iteratedDeriv (n+1) (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v| := by
  let g := Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)
  have hR := power_radius_pos h
  have hT := power_period_pos (d := d) hR
  have hgc (k : ℕ) : ContDiff ℝ k g := poweredKernel_contDiff a _ k
  have hg₁ := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hgc (n+1))).2
  have hsup : tsupport g ⊆ Icc (-Lw d R) (Lw d R) := poweredKernel_tsupport a _
  have hsup' : Function.support (iteratedDeriv n g) ⊆ Icc (-Lw d R) (Lw d R) :=
    subset_closure.trans ((power_tsupport_iteratedDeriv n).trans hsup)
  have hd : Integrable (fun v => |deriv (iteratedDeriv n g) v|) := by
    rw [← iteratedDeriv_succ]
    exact poweredKernel_variation_integrable a _ n
  have hleft : Lw d R ≤ u - powerSlotEpoch Q.timing j := by
    linarith [powerSlotEpoch_le Q.timing hT.le j]
  have hright : u - (powerSlotEpoch Q.timing j + (Q.timing.rounds : ℝ) * (τ₀ d * R)) <
      -Lw d R := by
    linarith [powerSlotEnd_ge Q.timing hR j]
  have he := powerLattice_reflected_abs_quadrature hg₁ hT.le (powerSlotEpoch Q.timing j)
    u (Lw d R) Q.timing.rounds hleft hright hsup' hd
  rw [← iteratedDeriv_succ] at he
  have hterm (r : Fin Q.timing.rounds) :
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u =
        iteratedDeriv n g (u - (powerSlotEpoch Q.timing j + (r.val : ℝ) * (τ₀ d * R))) := by
    unfold shiftedPaymentKernel
    rw [poweredKernel_round_eq a r r₀ j, retTime_thermalRoundPort, iteratedDeriv_comp_sub_const]
  simpa only [hterm] using he

/-- The normalized guide jet bound translated to the physical retarded date. -/
theorem shiftedPaymentKernel_jet_abs_le (l : Q.timing.Port) (u : ℝ) (n : ℕ) (Dχ : ℕ → ℝ)
    (hprice : 2 ≤ guideWidth d R * price Q.timing l) (hwidth : guideWidth d R ≤ Lw d R)
    (hg : ∀ p, 0 ≤ Q.route.g p) (hg₀ : 0 < Q.route.g 0)
    (hχ : ∀ j s, |iteratedDeriv j a.χ s| ≤ Dχ j) :
    |iteratedDeriv n (shiftedPaymentKernel Q a l) u| ≤
      64 * (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n-j)) /
        guideWidth d R ^ (n+1) := by
  unfold shiftedPaymentKernel
  rw [iteratedDeriv_comp_sub_const]
  exact normalizedWindowedGuide_jet_sup a l _ n Dχ (power_radius_pos h) hprice hwidth hg hg₀ hχ

/-- Every frozen physical slot jet has a Poisson remainder of arbitrary
order, in terms of the higher normalized guide derivative. -/
theorem poweredKernel_slot_poisson (r₀ : Fin Q.timing.rounds)
    (j : Fin Q.timing.slots) (u : ℝ) (n k : ℕ) (hk : 2 ≤ k)
    (hg : ∀ v, 0 ≤ Q.route.g v) (hzero : 0 < Q.route.g 0)
    (hbegin : loadTime R + 3 + τ₀ d * R + 4 * Lw d R ≤ u)
    (hend : u < Q.timing.endDate * R ^ 3 + 3 + 2 * Lw d R) :
    |(τ₀ d * R) * (∑ r : Fin Q.timing.rounds,
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u) -
        (if n = 0 then 1 else 0)| ≤
      (∑' z : ℤ, |(z : ℝ)|⁻¹ ^ k) * (τ₀ d * R) ^ k * ∫ v,
        |iteratedDeriv (n+k) (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v| := by
  let g := Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)
  let f (v : ℝ) := ((iteratedDeriv n g v : ℝ) : ℂ)
  have hR := power_radius_pos h
  have hT := power_period_pos (d := d) hR
  have hsup : tsupport g ⊆ Icc (-Lw d R) (Lw d R) := poweredKernel_tsupport a _
  have hsup' : Function.support (iteratedDeriv n g) ⊆ Icc (-Lw d R) (Lw d R) :=
    subset_closure.trans ((power_tsupport_iteratedDeriv n).trans hsup)
  have hfs : Function.support f ⊆ Icc (-Lw d R) (Lw d R) := by
    intro v hv
    apply hsup'
    exact fun he => hv (by simp [f, he])
  have hleft : Lw d R ≤ u - powerSlotEpoch Q.timing j := by
    linarith [powerSlotEpoch_le Q.timing hT.le j]
  have hright : u - (powerSlotEpoch Q.timing j + (Q.timing.rounds : ℝ) * (τ₀ d * R)) <
      -Lw d R := by
    linarith [powerSlotEnd_ge Q.timing hR j]
  have hgc (m : ℕ) : ContDiff ℝ m g := poweredKernel_contDiff a _ m
  have hdiff : ContDiff ℝ ∞ (iteratedDeriv n g) := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro m _
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact (hgc (m+n+1)).differentiable_iteratedDeriv' (m+n)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hdiff
  have he := powerReflectedPoisson_error hf hT (powerSlotEpoch Q.timing j) u (Lw d R)
    Q.timing.rounds k hk hleft hright hfs
  have hint : (∫ v, iteratedDeriv n g v) = if n = 0 then 1 else 0 := by
    cases n with
    | zero => simpa only [iteratedDeriv_zero, ↓reduceIte] using poweredKernel_normalized a _ hg hzero
    | succ n =>
      simpa only [Nat.succ_ne_zero, ↓reduceIte] using
        power_integral_iteratedDeriv_succ hgc (Real.rpow_nonneg hR.le _) hsup n
  have hterm (r : Fin Q.timing.rounds) :
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u =
        iteratedDeriv n g (u - (powerSlotEpoch Q.timing j + (r.val : ℝ) * (τ₀ d * R))) := by
    unfold shiftedPaymentKernel
    rw [poweredKernel_round_eq a r r₀ j, retTime_thermalRoundPort, iteratedDeriv_comp_sub_const]
  have hfk : iteratedDeriv k f = fun v => ((iteratedDeriv (n+k) g v : ℝ) : ℂ) := by
    change iteratedDeriv k (fun v => Complex.ofRealCLM (iteratedDeriv n g v)) = _
    rw [power_iteratedDeriv_clm Complex.ofRealCLM hdiff, iteratedDeriv_eq_iterate,
      iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate, Nat.add_comm k n]
    rfl
  have hi : (∫ v, f v) = (((∫ v, iteratedDeriv n g v) : ℝ) : ℂ) := integral_ofReal
  simp only [hfk, Complex.norm_real, Real.norm_eq_abs, hi, hint] at he
  rw [← Complex.ofReal_sum, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at he
  simpa only [hterm] using he

/-- Summing frozen payments across the actual ports preserves the full
higher-order Poisson gain at every positive derivative order. -/
theorem poweredKernel_frozen_jet_poisson (r₀ : Fin Q.timing.rounds)
    (u y : ℝ) (n k : ℕ) (hn : n ≠ 0) (hk : 2 ≤ k) (hy : 0 < y)
    (hg : ∀ v, 0 ≤ Q.route.g v) (hzero : 0 < Q.route.g 0)
    (hbegin : loadTime R + 3 + τ₀ d * R + 4 * Lw d R ≤ u)
    (hend : u < Q.timing.endDate * R ^ 3 + 3 + 2 * Lw d R) {E : ℝ}
    (hE : ∀ j : Fin Q.timing.slots, (∫ v,
      |iteratedDeriv (n+k) (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v|) ≤ E) :
    R ^ 2 * |∑ l, frozenPowerPayment Q.timing y l * iteratedDeriv n (shiftedPaymentKernel Q a l) u| ≤
      (∑' z : ℤ, |(z : ℝ)|⁻¹ ^ k) * (τ₀ d * R) ^ k * E * frozenRoundDrift d F R y := by
  have hR := power_radius_pos h
  let T := τ₀ d * R
  have hT : 0 < T := power_period_pos (d := d) hR
  let C := (∑' z : ℤ, |(z : ℝ)|⁻¹ ^ k) * T ^ k
  let P (j : Fin Q.timing.slots) := frozenPowerPayment Q.timing y (thermalRoundPort Q.timing r₀ j)
  let V (j : Fin Q.timing.slots) := ∑ r : Fin Q.timing.rounds,
    iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u
  have hC : 0 ≤ C := mul_nonneg (tsum_nonneg fun _ => pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _)
    (pow_nonneg hT.le _)
  have hP (j : Fin Q.timing.slots) : 0 ≤ P j := by
    unfold P frozenPowerPayment frozenThermalContact
    rw [neg_mul, neg_neg]
    have hn := nThermal_pos d F hy
      (Q.timing.lineAt (thermalRoundPort Q.timing r₀ j))
      (Q.timing.freq (thermalRoundPort Q.timing r₀ j) - 1)
    have hδ := d.positive.2.1
    positivity
  have hV (j : Fin Q.timing.slots) : |V j| ≤ C * E / T := by
    have he := poweredKernel_slot_poisson a r₀ j u n k hk hg hzero hbegin hend
    rw [ite_eq_right hn, sub_zero, abs_mul, abs_of_pos hT] at he
    exact (le_div_iff₀ hT).mpr (by
      rw [mul_comm |V j| T]
      exact he.trans (mul_le_mul_of_nonneg_left (hE j) hC))
  have hsum : R ^ 2 * (∑ j, P j) = T * frozenRoundDrift d F R y := by
    have he := frozenPowerPayment_sum Q.timing r₀ y hR
    change (∑ j, P j) / T = frozenRoundDrift d F R y / R ^ 2 at he
    have he' := (div_eq_div_iff hT.ne' (pow_ne_zero 2 hR.ne')).mp he
    simpa only [mul_comm] using he'
  have he : (∑ l, frozenPowerPayment Q.timing y l * iteratedDeriv n (shiftedPaymentKernel Q a l) u) =
      ∑ j, P j * V j := by
    rw [powerPorts_sum_by_slot Q.timing]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show V j = ∑ r : Fin Q.timing.rounds,
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u from rfl,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => congrArg (· * _) (frozenPowerPayment_round_eq Q.timing y r r₀ j)
  rw [he]
  calc
    _ ≤ R ^ 2 * ∑ j, P j * (C * E / T) := by
      apply mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_))
        (sq_nonneg R)
      intro j _
      rw [abs_mul, abs_of_nonneg (hP j)]
      exact mul_le_mul_of_nonneg_left (hV j) (hP j)
    _ = C * E * frozenRoundDrift d F R y := by
      rw [← Finset.sum_mul, ← mul_assoc, hsum]
      field_simp

/-- Use the first absolute kernel moment to control the round-index
distance about the reference translate. -/
theorem powerLattice_reflected_moment_quadrature
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {T : ℝ} (hT : 0 < T)
    (c u L : ℝ) {N : ℕ} (r₀ : Fin N)
    (hleft : L ≤ u - c) (hright : u - (c + (N : ℝ) * T) < -L)
    (hsupp : Function.support f ⊆ Icc (-L) L)
    (hf' : Integrable (fun v => |deriv f v|))
    (hfv' : Integrable (fun v => |v * deriv f v|)) :
    T ^ 2 * (∑ r : Fin N, |(r.val : ℝ) - (r₀.val : ℝ)| *
      |f (u - (c + (r.val : ℝ) * T))|) ≤
      (∫ v, |v * f v|) +
        T * ((∫ v, |f v|) + ∫ v, |v * deriv f v|) +
        |u - (c + (r₀.val : ℝ) * T)| *
          ((∫ v, |f v|) + T * ∫ v, |deriv f v|) := by
  let g (v : ℝ) := v * f v
  have hg : ContDiff ℝ 1 g := contDiff_id.mul hf
  have hsupg : Function.support g ⊆ Icc (-L) L := by
    intro v hv
    apply hsupp
    intro hz
    exact hv (by simp [g, hz])
  have hD (v : ℝ) : deriv g v = f v + v * deriv f v := by
    simpa only [g, Pi.mul_def, id_eq, one_mul] using
      ((hasDerivAt_id v).mul (hf.differentiable (by norm_num) v).hasDerivAt).deriv
  have hF : Integrable (fun v => |f v|) := by
    apply hf.continuous.abs.integrable_of_hasCompactSupport
    have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hsupp isClosed_Icc)
    exact hc.comp_left abs_zero
  have hG : Integrable (fun v => |deriv g v|) := by
    simp_rw [hD]
    exact (hF.add hfv').mono'
      ((hf.continuous.add (continuous_id.mul hf.continuous_deriv_one)).abs.aestronglyMeasurable)
      (ae_of_all _ fun v => by
        simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
        exact abs_add_le _ _)
  have hDint : (∫ v, |deriv g v|) ≤ (∫ v, |f v|) + ∫ v, |v * deriv f v| := by
    rw [← integral_add hF hfv']
    exact integral_mono hG (hF.add hfv') (fun v => by rw [hD]; exact abs_add_le _ _)
  have hfL := powerLattice_reflected_abs_quadrature hf hT.le c u L N hleft hright hsupp hf'
  have hgL := powerLattice_reflected_abs_quadrature hg hT.le c u L N hleft hright hsupg hG
  let x (r : Fin N) := u - (c + (r.val : ℝ) * T)
  have hterm (r : Fin N) :
      T * (|(r.val : ℝ) - (r₀.val : ℝ)| * |f (x r)|) ≤
        |g (x r)| + |x r₀| * |f (x r)| := by
    have he : x r₀ - x r = T * ((r.val : ℝ) - (r₀.val : ℝ)) := by
      dsimp only [x]
      ring
    rw [← mul_assoc, ← abs_of_pos hT, ← abs_mul, ← he, abs_sub_comm]
    have hb := mul_le_mul_of_nonneg_right (abs_sub (x r) (x r₀)) (abs_nonneg (f (x r)))
    simpa only [add_mul, g, abs_mul] using hb
  change T ^ 2 * (∑ r : Fin N, |(r.val : ℝ) - (r₀.val : ℝ)| * |f (x r)|) ≤ _
  rw [pow_two, mul_assoc, Finset.mul_sum]
  calc
    _ ≤ T * ∑ r : Fin N, (|g (x r)| + |x r₀| * |f (x r)|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hterm r) hT.le
    _ = T * (∑ r, |g (x r)|) + |x r₀| * (T * ∑ r, |f (x r)|) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_left_comm T]
    _ ≤ _ := by
      apply add_le_add
      · exact hgL.trans (add_le_add_right (mul_le_mul_of_nonneg_left hDint hT.le) _)
      · exact mul_le_mul_of_nonneg_left hfL (abs_nonneg _)

/-- The round-index moment of the actual physical guide derivatives.
One application of absolute quadrature gives the exact first-moment budget. -/
theorem poweredKernel_slot_roundMoment (r₀ : Fin Q.timing.rounds)
    (j : Fin Q.timing.slots) (u : ℝ) (n : ℕ)
    (hbegin : loadTime R + 3 + τ₀ d * R + 4 * Lw d R ≤ u)
    (hend : u < Q.timing.endDate * R ^ 3 + 3 + 2 * Lw d R)
    (hweighted : Integrable (fun v => |v * iteratedDeriv (n+1)
      (Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)) v|)) :
    let g := Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)
    let T := τ₀ d * R
    T ^ 2 * (∑ r : Fin Q.timing.rounds,
      |(r.val : ℝ) - (r₀.val : ℝ)| *
        |iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u|) ≤
      (∫ v, |v * iteratedDeriv n g v|) +
        T * ((∫ v, |iteratedDeriv n g v|) + ∫ v, |v * iteratedDeriv (n+1) g v|) +
        |u - retTime Q.timing (thermalRoundPort Q.timing r₀ j)| *
          ((∫ v, |iteratedDeriv n g v|) + T * ∫ v, |iteratedDeriv (n+1) g v|) := by
  dsimp only
  let g := Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)
  have hR := power_radius_pos h
  have hT := power_period_pos (d := d) hR
  have hgc (k : ℕ) : ContDiff ℝ k g := poweredKernel_contDiff a _ k
  have hg₁ := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hgc (n+1))).2
  have hsup : tsupport g ⊆ Icc (-Lw d R) (Lw d R) := poweredKernel_tsupport a _
  have hsup' : Function.support (iteratedDeriv n g) ⊆ Icc (-Lw d R) (Lw d R) :=
    subset_closure.trans ((power_tsupport_iteratedDeriv n).trans hsup)
  have hd : Integrable (fun v => |deriv (iteratedDeriv n g) v|) := by
    rw [← iteratedDeriv_succ]
    exact poweredKernel_variation_integrable a _ n
  have hdv : Integrable (fun v => |v * deriv (iteratedDeriv n g) v|) := by
    rw [← iteratedDeriv_succ]
    exact hweighted
  have hleft : Lw d R ≤ u - powerSlotEpoch Q.timing j := by
    linarith [powerSlotEpoch_le Q.timing hT.le j]
  have hright : u - (powerSlotEpoch Q.timing j +
      (Q.timing.rounds : ℝ) * (τ₀ d * R)) < -Lw d R := by
    linarith [powerSlotEnd_ge Q.timing hR j]
  have he := powerLattice_reflected_moment_quadrature hg₁ hT
    (powerSlotEpoch Q.timing j) u (Lw d R) r₀ hleft hright hsup' hd hdv
  rw [← iteratedDeriv_succ] at he
  have hterm (r : Fin Q.timing.rounds) :
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u =
        iteratedDeriv n g (u - (powerSlotEpoch Q.timing j + (r.val : ℝ) * (τ₀ d * R))) := by
    unfold shiftedPaymentKernel
    rw [poweredKernel_round_eq a r r₀ j, retTime_thermalRoundPort, iteratedDeriv_comp_sub_const]
  simpa only [hterm, retTime_thermalRoundPort] using he

/-- Absolute, first-moment and signed lattice budgets in guide-width units.
The signed budget uses an arbitrary Poisson order with sufficient spacing
gain at the given radius. -/
theorem poweredKernel_slot_jet_scales (r₀ : Fin Q.timing.rounds)
    (j : Fin Q.timing.slots) (u : ℝ) (n k : ℕ) (hn : n ≠ 0) (hk : 2 ≤ k)
    (hg : ∀ v, 0 ≤ Q.route.g v) (hzero : 0 < Q.route.g 0)
    (hbegin : loadTime R + 3 + τ₀ d * R + 4 * Lw d R ≤ u)
    (hend : u < Q.timing.endDate * R ^ 3 + 3 + 2 * Lw d R)
    (href : |u - retTime Q.timing (thermalRoundPort Q.timing r₀ j)| ≤ τ₀ d * R)
    (hTwidth : τ₀ d * R ≤ guideWidth d R)
    (hrapid : ((τ₀ d * R) / guideWidth d R) ^ k ≤ 1 / R ^ 2)
    {A₀ A₁ B₀ B₁ E : ℝ}
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) :
    let g := Canonical.BH.Driven.K (Q := Q) a (thermalRoundPort Q.timing r₀ j)
    let W := guideWidth d R
    let T := τ₀ d * R
    (∫ v, |iteratedDeriv n g v|) ≤ A₀ / W ^ n →
    (∫ v, |iteratedDeriv (n+1) g v|) ≤ A₁ / W ^ (n+1) →
    (∫ v, |v * iteratedDeriv n g v|) ≤ B₀ * W / W ^ n →
    (∫ v, |v * iteratedDeriv (n+1) g v|) ≤ B₁ * W / W ^ (n+1) →
    Integrable (fun v => |v * iteratedDeriv (n+1) g v|) →
    (∫ v, |iteratedDeriv (n+k) g v|) ≤ E / W ^ (n+k) →
    let D (r : Fin Q.timing.rounds) :=
      iteratedDeriv n (shiftedPaymentKernel Q a (thermalRoundPort Q.timing r j)) u
    (∑ r : Fin Q.timing.rounds, |D r|) ≤ (A₀ + A₁) / (T * W ^ n) ∧
    (∑ r : Fin Q.timing.rounds, |(r.val : ℝ) - (r₀.val : ℝ)| * |D r|) ≤
      (B₀ + 2 * A₀ + B₁ + A₁) * W / (T ^ 2 * W ^ n) ∧
    |∑ r : Fin Q.timing.rounds, D r| ≤ ((∑' z : ℤ, |(z : ℝ)|⁻¹ ^ k) * E) /
      (T * R ^ 2 * W ^ n) := by
  intro g W T hI₀ hI₁ hJ₀ hJ₁ hJ₁I hEk D
  have hR := power_radius_pos h
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hT : 0 < T := power_period_pos (d := d) hR
  have hA : 0 ≤ A₀ + A₁ := add_nonneg hA₀ hA₁
  have hI : (∫ v, |iteratedDeriv n g v|) + T * ∫ v, |iteratedDeriv (n+1) g v| ≤
      (A₀ + A₁) / W ^ n := by
    refine (add_le_add hI₀ (mul_le_mul_of_nonneg_left hI₁ hT.le)).trans ?_
    have he : T * (A₁ / W ^ (n+1)) ≤ A₁ / W ^ n := by
      refine (mul_le_mul_of_nonneg_right hTwidth (div_nonneg hA₁ (pow_nonneg hW.le _))).trans_eq ?_
      rw [pow_succ]
      field_simp
      exact mul_comm _ _
    exact (add_le_add_right he _).trans_eq (by rw [add_div])
  have hDabs := (poweredKernel_slot_abs_quadrature a r₀ j u n hbegin hend).trans hI
  constructor
  · rw [mul_comm T, ← div_div, le_div_iff₀ hT, mul_comm]
    exact hDabs
  constructor
  · have hquad := poweredKernel_slot_roundMoment a r₀ j u n hbegin hend hJ₁I
    change T ^ 2 * (∑ r, |(r.val : ℝ) - (r₀.val : ℝ)| * |D r|) ≤
      (∫ v, |v * iteratedDeriv n g v|) +
        T * ((∫ v, |iteratedDeriv n g v|) + ∫ v, |v * iteratedDeriv (n+1) g v|) +
        |u - retTime Q.timing (thermalRoundPort Q.timing r₀ j)| *
          ((∫ v, |iteratedDeriv n g v|) + T * ∫ v, |iteratedDeriv (n+1) g v|) at hquad
    have hH : (∫ v, |iteratedDeriv n g v|) + (∫ v, |v * iteratedDeriv (n+1) g v|) ≤
        (A₀ + B₁) / W ^ n := by
      refine (add_le_add hI₀ hJ₁).trans_eq ?_
      rw [pow_succ]
      field_simp
    have hX : |u - retTime Q.timing (thermalRoundPort Q.timing r₀ j)| *
        ((∫ v, |iteratedDeriv n g v|) + T * ∫ v, |iteratedDeriv (n+1) g v|) ≤
        (A₀ + A₁) * W / W ^ n := by
      have hn₀ : 0 ≤ (∫ v, |iteratedDeriv n g v|) + T * ∫ v, |iteratedDeriv (n+1) g v| :=
        add_nonneg (integral_nonneg fun _ => abs_nonneg _)
          (mul_nonneg hT.le (integral_nonneg fun _ => abs_nonneg _))
      refine (mul_le_mul href hI hn₀ hT.le).trans ?_
      exact (mul_le_mul_of_nonneg_right hTwidth (div_nonneg hA (pow_nonneg hW.le _))).trans_eq
        (by ring)
    have hY : T * ((∫ v, |iteratedDeriv n g v|) + ∫ v, |v * iteratedDeriv (n+1) g v|) ≤
        (A₀ + B₁) * W / W ^ n := by
      refine (mul_le_mul_of_nonneg_left hH hT.le).trans ?_
      exact (mul_le_mul_of_nonneg_right hTwidth (by positivity)).trans_eq (by ring)
    have hb : (B₀ * W / W ^ n) + ((A₀ + B₁) * W / W ^ n) +
        ((A₀ + A₁) * W / W ^ n) = (B₀ + 2 * A₀ + B₁ + A₁) * W / W ^ n := by ring
    have hbound := (add_le_add (add_le_add hJ₀ hY) hX).trans_eq hb
    rw [mul_comm (T ^ 2)] at hquad ⊢
    rw [← div_div, le_div_iff₀ (pow_pos hT 2)]
    exact hquad.trans hbound
  · let Z := ∑' z : ℤ, |(z : ℝ)|⁻¹ ^ k
    have hZ : 0 ≤ Z := tsum_nonneg fun _ => pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _
    have hpois := poweredKernel_slot_poisson a r₀ j u n k hk hg hzero hbegin hend
    rw [ite_eq_right hn, sub_zero, abs_mul, abs_of_pos hT] at hpois
    have he : T * |∑ r, D r| ≤ (Z * E) / (R ^ 2 * W ^ n) := by
      refine hpois.trans ((mul_le_mul_of_nonneg_left hEk
        (mul_nonneg hZ (pow_nonneg hT.le _))).trans ?_)
      rw [pow_add]
      calc
        Z * T ^ k * (E / (W ^ n * W ^ k)) =
          (Z * E / W ^ n) * (T / W) ^ k := by
            rw [div_pow]
            ring
        _ ≤ (Z * E / W ^ n) * (1 / R ^ 2) :=
          mul_le_mul_of_nonneg_left hrapid (div_nonneg (mul_nonneg hZ hE) (pow_nonneg hW.le _))
        _ = _ := by ring
    rw [show T * R ^ 2 * W ^ n = R ^ 2 * W ^ n * T by ring, ← div_div, le_div_iff₀ hT, mul_comm]
    exact he

end InstalledGuide

end QG.Scalar.Records
