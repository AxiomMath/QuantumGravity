import QG.Scalar.BlackHoles.Records.Histories.PoweredClockPrefixLaw
import QG.Scalar.BlackHoles.Records.Histories.PoweredClassicalLocal

/-! Retarded support and a fixed-draw payment comparison on its exact prefix. -/

noncomputable section

open Filter Set
open scoped Classical Topology ContDiff

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.RecordTape
open ScalarModel.BH.Driven (Mesh Smooth massLevel Lw guideWidth guideKernel
  retTime portTime price τ₀)
open Canonical.BH.Driven

/-- The flight window, fixed date shift and one-slot allowance all vanish
in units of the macroscopic clock at fixed mesh. -/
theorem poweredRetardedWindow_tendsto (d : Mesh) :
    Tendsto (fun R : ℝ => (3 + 4 * Lw d R) / R ^ 3 + τ₀ d / R ^ 2) atTop (𝓝 0) := by
  have hζ : 0 < 2 - d.ζ := by
    have hζ' := d.positive.2.2.1.2
    linarith only [hζ']
  have hd : Tendsto (fun R : ℝ => (3 : ℝ) / R ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hw := (tendsto_rpow_neg_atTop hζ).const_mul (4 : ℝ)
  have hs : Tendsto (fun R : ℝ => τ₀ d / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hsum := (hd.add hw).add hs
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have he : Lw d R / R ^ 3 = R ^ (-(2 - d.ζ)) := by
    rw [Lw, ← Real.rpow_natCast, ← Real.rpow_sub hR]
    congr 1
    push_cast
    ring
  rw [add_div, mul_div_assoc, he]

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J R : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ}
variable (a : Smooth Q.route)

/-- Every derivative detects only contacts in the original retarded window. -/
theorem shiftedPaymentJet_contactWindow (l : Q.timing.Port) (u : ℝ) (n : ℕ)
    (hk : iteratedDeriv n (shiftedPaymentKernel Q a l) u ≠ 0) :
    Q.timing.date l ∈ Icc (u - 4 * Lw d R) (u - 2 * Lw d R) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let K₀ := Canonical.BH.Driven.K (Q := Q) a l
  have hs : Function.support K₀ ⊆ tsupport (windowedGuide a l) := by
    intro v hv
    apply subset_closure
    intro hz
    exact hv (by
      change windowedGuide a l v / (∫ s, windowedGuide a l s) = 0
      rw [hz, zero_div])
  have hK : tsupport K₀ ⊆ Icc (-Lw d R) (Lw d R) :=
    (closure_minimal hs (isClosed_tsupport _)).trans (windowedGuide_tsupport a l hR)
  have hjet (j : ℕ) : tsupport (iteratedDeriv j K₀) ⊆ tsupport K₀ := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using Set.Subset.rfl
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih
  unfold shiftedPaymentKernel at hk
  rw [iteratedDeriv_comp_sub_const] at hk
  have hmem := hK (hjet n (subset_closure (show
    u - retTime Q.timing l ∈ Function.support (iteratedDeriv n K₀) from hk)))
  change -(Lw d R) ≤ u - retTime Q.timing l ∧
    u - retTime Q.timing l ≤ Lw d R at hmem
  unfold retTime portTime at hmem
  exact ⟨by linarith only [hmem.2], by linarith only [hmem.1]⟩

private theorem retardedWeightedPayment_iteratedDeriv (v : Q.timing.Port → ℝ) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun s => ∑ l, shiftedPaymentKernel Q a l s * v l) u =
      ∑ l, iteratedDeriv n (shiftedPaymentKernel Q a l) u * v l := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hs (l : Q.timing.Port) : ContDiff ℝ n (shiftedPaymentKernel Q a l) := by
    unfold shiftedPaymentKernel Canonical.BH.Driven.K
    exact (((guideKernel_contDiff Q.route l hR n).mul
      ((a.edges.2.1 n).comp (contDiff_id.div_const _))).div_const _).comp
      (contDiff_id.sub contDiff_const)
  have he : (fun s => ∑ l, shiftedPaymentKernel Q a l s * v l) =
      ∑ l, fun s => shiftedPaymentKernel Q a l s * v l := by
    funext s
    simp only [Finset.sum_apply]
  rw [he, iteratedDeriv_sum (fun l _ => ((hs l).mul contDiff_const).contDiffAt)]
  exact Finset.sum_congr rfl fun l _ => iteratedDeriv_mul_const_field _ _

/-- On one installed draw, the normalized guide derivative tests the
numerical payment law only through the last date in the retarded window. -/
theorem clockHistoryLatePower_retardedPrefix_jet_bound
    (r : Q.Settings) (n : ℕ) (u : ℝ) (Dχ : ℕ → ℝ)
    {Y : ℝ} (hY : Y ∈ Icc 120 Q.timing.endDate) (hu : u / R ^ 3 ≤ Y)
    (hprice : ∀ l, Q.timing.date l ∈ Icc (u - 4 * Lw d R) (u - 2 * Lw d R) →
      2 ≤ guideWidth d R * price Q.timing l)
    (hwidth : guideWidth d R ≤ Lw d R) (hg : ∀ p, 0 ≤ Q.route.g p) (hg₀ : 0 < Q.route.g 0)
    (hχ : ∀ j s, |iteratedDeriv j a.χ s| ≤ Dχ j) :
    |iteratedDeriv n (clockHistoryLatePower Q r a) u -
      iteratedDeriv n (fun s => ∑ l, shiftedPaymentKernel Q a l s * classicalPowerPortPayment Q l) u| ≤
      (64 * (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (2 : ℝ) ^ j * Dχ (n - j)) /
        guideWidth d R ^ (n + 1)) * massLevel d R Q.start *
          matrixHistoryDiscrepancy Q.timing r (poweredClockDensity Q)
            (poweredDatePrefix Q.timing (u - 2 * Lw d R)) 0 := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hL : 0 ≤ Lw d R := Real.rpow_nonneg hR.le _
  have hdate : ((u - 2 * Lw d R) - 3) / R ^ 3 ≤ Y :=
    (div_le_div_of_nonneg_right (by linarith only [hL]) (pow_nonneg hR.le 3)).trans hu
  have hm := (poweredDatePrefix_bounds Q.timing hR hY hdate).1
  have hG₀ : 0 ≤ 64 * (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
      (2 : ℝ) ^ j * Dχ (n - j)) / guideWidth d R ^ (n + 1) := by
    have hw : 0 ≤ guideWidth d R := Real.rpow_nonneg hR.le _
    have hD (j : ℕ) : 0 ≤ Dχ j := (abs_nonneg _).trans (hχ j 0)
    have hsum : 0 ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        (2 : ℝ) ^ j * Dχ (n - j) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (hD _)
    positivity
  unfold clockHistoryLatePower weightedHistoryPayment
  rw [retardedWeightedPayment_iteratedDeriv, retardedWeightedPayment_iteratedDeriv,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine poweredClockPayment_weighted_error Q r hm _ ?_ hG₀ ?_
  · intro l hl
    by_contra hk
    exact (Nat.not_lt_of_ge hl) ((poweredDatePrefix_port_iff Q.timing hR l _).mp
      (shiftedPaymentJet_contactWindow a l u n hk).2)
  · intro l
    by_cases hk : iteratedDeriv n (shiftedPaymentKernel Q a l) u = 0
    · simpa only [hk, abs_zero] using hG₀
    · exact shiftedPaymentKernel_jet_abs_le a l u n Dχ
        (hprice l (shiftedPaymentJet_contactWindow a l u n hk)) hwidth hg hg₀ hχ

end QG.Scalar.Records
