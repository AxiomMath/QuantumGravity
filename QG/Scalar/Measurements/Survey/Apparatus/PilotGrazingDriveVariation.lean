import QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingVariation
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Variation from quantitative jets of the original endpoint compression. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Interval Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources Recognition Witness
open ScalarModel.Stations (Record)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private switchTrace_of_contDiff rimPhysicalPulse_endpoints from QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation
open private grazingScale_data grazingScale_positive grazing_bump_deriv_bound from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingVariation

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

/-- The operator-norm jets on the actual transported endpoint compressions,
in scaled time. The extension is used only to differentiate bump products. -/
structure GrazingCompressionJets (a : Arm w L) (u : ℝ → ℝ) (date : Bool → ℝ)
    (F : Bool → BumpFrame w) (C K M D : ℝ) where
  G : Bool → ℝ → Op x.H
  smooth : ∀ side, ContDiff ℝ 1 (G side)
  physical : ∀ side s, s ∈ bumpDates u (date side) →
    G side s = grazingCompression (F side).frame (F side).cut (C * a.P) ((F side).coefficients s)
  symmetric : ∀ side s, s ∈ bumpDates u (date side) → IsSelfAdjoint (G side s)
  norm_le : ∀ side s, s ∈ bumpDates u (date side) → ‖G side s‖ ≤ M * Real.sqrt a.P
  deriv_le : ∀ side s, s ∈ bumpDates u (date side) → ‖deriv (G side) s‖ ≤ D * K * Real.sqrt a.P

private def physicalBump (L : ℝ) (u : ℝ → ℝ) (d : ℝ) (t : ℝ) : ℝ :=
  u (t / L - d)

private theorem physicalBump_deriv_zero {u : ℝ → ℝ} {d t : ℝ}
    (ht : t / L ∉ bumpDates u d) :
    physicalBump L u d t = 0 ∧ deriv (physicalBump L u d) t = 0 := by
  have hComp : Continuous (fun s : ℝ => s / L) := by fun_prop
  have hSupp : tsupport (physicalBump L u d) ⊆ (fun s : ℝ => s / L) ⁻¹' bumpDates u d :=
    tsupport_comp_subset_preimage (fun s => u (s - d)) hComp
  have hn : t ∉ tsupport (physicalBump L u d) := fun hs => ht (hSupp hs)
  exact ⟨image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn⟩

private theorem grazingForce_jet_eq (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) (j : Fin (T.arms i r).P)
    {M D : ℝ} (jet : GrazingCompressionJets (T.arms i r) u date F C (T.K i) M D) :
    let a := T.arms i r
    a.H j = fun t => a.offset t • (1 : Op x.H) + (-c.hbar / L * Real.sqrt j.val) •
      (physicalBump L u (date false) t • jet.G false (t / L) -
        physicalBump L u (date true) t • jet.G true (t / L)) := by
  let a := T.arms i r
  obtain ⟨_, hPair, hDisjoint, _⟩ := grazingWindow_data T i r site
  funext t
  rw [pilotPlan_grazingForce_eq T i r site j t]
  have hpulse : grazingPulse a j t = (-c.hbar / L * Real.sqrt j.val) *
      (physicalBump L u (date false) t - physicalBump L u (date true) t) := by
    unfold grazingPulse physicalBump
    change -c.hbar / L * Real.sqrt j.val * (T.arms i r).h (t / L) = _
    rw [hPair.2.2.2.2]
  have hOp (side : Bool) (hs : t / L ∈ bumpDates u (date side)) :
      grazingActiveOperator F u date (C * a.P) L side t = jet.G side (t / L) := by
    rw [grazingActiveOperator, ite_eq_left hs, jet.physical side _ hs]
  have hOpZero (side : Bool) (hs : t / L ∉ bumpDates u (date side)) :
      grazingActiveOperator F u date (C * a.P) L side t = 0 := by
    rw [grazingActiveOperator, ite_eq_right hs]
  change a.offset t • (1 : Op x.H) +
    grazingPulse a j t • ∑ side : Bool, grazingActiveOperator F u date (C * a.P) L side t = _
  rw [hpulse, Fintype.sum_bool]
  by_cases h₀ : t/L ∈ bumpDates u (date false)
  · have h₁ : t/L ∉ bumpDates u (date true) := fun h => Set.disjoint_left.mp hDisjoint h₀ h
    simp only [hOp false h₀, hOpZero true h₁, (physicalBump_deriv_zero h₁).1,
      sub_zero, zero_smul, smul_smul, zero_add]; rfl
  · by_cases h₁ : t/L ∈ bumpDates u (date true)
    · simp only [hOpZero false h₀, hOp true h₁, (physicalBump_deriv_zero h₀).1,
        zero_smul, zero_sub, add_zero, smul_smul, mul_neg, neg_smul, smul_neg]; rfl
    · simp only [hOpZero false h₀, hOpZero true h₁, (physicalBump_deriv_zero h₀).1,
        (physicalBump_deriv_zero h₁).1, add_zero, sub_zero, zero_smul, smul_zero]; rfl

private theorem grazingBumpProduct_smooth (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) {M D : ℝ}
    (jet : GrazingCompressionJets (T.arms i r) u date F C (T.K i) M D) (side : Bool) :
    ContDiff ℝ 1 (fun t => physicalBump L u (date side) t • jet.G side (t / L)) := by
  have hu := (grazingWindow_data T i r site).2.1.2.1 1
  have hb : ContDiff ℝ 1 (physicalBump L u (date side)) := hu.comp (by fun_prop)
  exact hb.smul ((jet.smooth side).comp (by fun_prop))

/-- The two smooth matched compressed products and the exact scalar offset
supply the switch trace of the original physical Hamiltonian. -/
theorem pilotGrazing_switchTrace (hL : 0 < L) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) (j : Fin (T.arms i r).P)
    {M D : ℝ} (jet : GrazingCompressionJets (T.arms i r) u date F C (T.K i) M D) :
    let a := T.arms i r
    SwitchTrace (a.H j) (L * a.start) (L * a.stop) := by
  let a := T.arms i r
  have heq := grazingForce_jet_eq i r site j jet
  have hEnds := pilotGrazing_offset_endpoints hL i r site
  have hOrder := mul_le_mul_of_nonneg_left a.forward.le hL.le
  have hAdj (side : Bool) (t : ℝ) :
      IsSelfAdjoint (physicalBump L u (date side) t • jet.G side (t / L)) := by
    by_cases ht : t / L ∈ bumpDates u (date side)
    · simp [IsSelfAdjoint, star_smul, (jet.symmetric side _ ht).star_eq]
    · rw [(physicalBump_deriv_zero ht).1, zero_smul]
      simp [IsSelfAdjoint]
  change SwitchTrace (a.H j) (L * a.start) (L * a.stop)
  apply switchTrace_of_contDiff hOrder
  · rw [heq]
    exact ((pilotGrazing_offset_smooth i r site).smul contDiff_const).add
      ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => -c.hbar / L * Real.sqrt j.val)).smul
        ((grazingBumpProduct_smooth i r site jet false).sub
        (grazingBumpProduct_smooth i r site jet true)))
  · intro t
    rw [heq]
    have h := (hAdj false t).sub (hAdj true t)
    simp [IsSelfAdjoint, star_add, star_smul, h.star_eq]
  · have hPulse : grazingPulse a j (L * a.start) = 0 ∧ grazingPulse a j (L * a.stop) = 0 :=
      rimPhysicalPulse_endpoints hL a j
    rw [pilotPlan_grazingForce_eq T i r site j, pilotPlan_grazingForce_eq T i r site j]
    change a.offset (L * a.start) • (1 : Op x.H) + grazingPulse a j (L * a.start) • _ = 0 ∧
      a.offset (L * a.stop) • (1 : Op x.H) + grazingPulse a j (L * a.stop) • _ = 0
    have h₀ : a.offset (L * a.start) = 0 := hEnds.1
    have h₁ : a.offset (L * a.stop) = 0 := hEnds.2
    simp only [h₀, h₁, hPulse.1, hPulse.2, zero_smul, add_zero, and_self]

private theorem grazingBumpProduct_deriv_le (hL : 0 < L) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) {M D : ℝ}
    (jet : GrazingCompressionJets (T.arms i r) u date F C (T.K i) M D) (side : Bool) (s : ℝ) :
    let q := physicalBump L u (date side)
    let a := T.arms i r
    ‖deriv (fun t => q t • jet.G side (t / L)) s‖ ≤
      Real.sqrt a.P * (M * |deriv q s| + (D * T.K i / L) * |q s|) := by
  let q := physicalBump L u (date side)
  let a := T.arms i r
  have hu := (grazingWindow_data T i r site).2.1.2.1 1
  have hq : ContDiff ℝ 1 q := hu.comp (by fun_prop)
  have hq' := (hq.differentiable (by simp) s).hasDerivAt
  have hG := ((jet.smooth side).differentiable (by simp) (s / L)).hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => t / L) L⁻¹ s := by
    simpa only [id_eq, one_div] using (hasDerivAt_id s).div_const L
  have hG' := hG.scomp s ha
  have hDeriv : deriv (fun t => q t • jet.G side (t / L)) s =
      deriv q s • jet.G side (s / L) + (q s * L⁻¹) • deriv (jet.G side) (s / L) := by
    have h := (hq'.smul hG').deriv
    change deriv (fun t => q t • jet.G side (t / L)) s =
      q s • (L⁻¹ • deriv (jet.G side) (s / L)) + deriv q s • jet.G side (s / L) at h
    rw [h, smul_smul, add_comm]
  change _ ≤ Real.sqrt a.P * (M * |deriv q s| + (D * T.K i / L) * |q s|)
  rw [hDeriv]
  by_cases hs : s / L ∈ bumpDates u (date side)
  · calc
      _ ≤ ‖deriv q s • jet.G side (s / L)‖ + ‖(q s * L⁻¹) • deriv (jet.G side) (s / L)‖ :=
        norm_add_le _ _
      _ ≤ |deriv q s| * (M * Real.sqrt a.P) +
          (|q s| * L⁻¹) * (D * T.K i * Real.sqrt a.P) := by
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hL]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (jet.norm_le side _ hs) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (jet.deriv_le side _ hs) (by positivity))
      _ = _ := by ring
  · obtain ⟨hq₀, hq₁⟩ := physicalBump_deriv_zero hs
    change q s = 0 at hq₀
    change deriv q s = 0 at hq₁
    simp only [hq₀, hq₁, zero_mul, mul_zero, zero_smul, add_zero, norm_zero, abs_zero, le_refl]

private theorem physicalBump_integral_abs_le (hL : 0 < L) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) (side : Bool) {start stop : ℝ}
    (hOrder : start ≤ stop) :
    (∫ t in start..stop, |physicalBump L u (date side) t|) ≤ L := by
  have hWindow := (T.limits.2.2 i r).2.2
  unfold Window at hWindow
  rw [site] at hWindow
  rcases hWindow with ⟨_, _, _, _, _, _, _, _, hPair, _, hSupp, _⟩
  have hComp : HasCompactSupport u := by
    have hBall : Metric.ball (0 : ℝ) (C / N) ⊆ Metric.closedBall 0 (C / N) := Metric.ball_subset_closedBall
    exact (isCompact_closedBall (0 : ℝ) _).of_isClosed_subset (isClosed_tsupport _) (hSupp.trans hBall)
  have huInt : Integrable u volume := (hPair.2.1 0).continuous.integrable_of_hasCompactSupport hComp
  have hU : ∫ t, u t = 1 := hPair.2.2.2.1
  have hOrd : start / L - date side ≤ stop / L - date side := by gcongr
  calc
    _ = L * (∫ t in start / L - date side..stop / L - date side, u t) := by
      simp only [physicalBump, abs_of_nonneg (hPair.2.2.1 _)]
      exact intervalIntegral.integral_comp_div_sub u hL.ne' _
    _ ≤ L * (∫ t, u t) := by
      apply mul_le_mul_of_nonneg_left _ hL.le
      rw [intervalIntegral.integral_of_le hOrd]
      exact setIntegral_le_integral huInt (ae_of_all _ hPair.2.2.1)
    _ = L := by rw [hU, mul_one]

/-- The full variation splits into the exact scalar-offset contribution and
the two derivative mechanisms of the actual compressed grazing force. -/
theorem pilotGrazing_fullDriveVariation (hL : 0 < L) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) (j : Fin (T.arms i r).P)
    {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (jet : GrazingCompressionJets (T.arms i r) u date F C (T.K i) M D) :
    let a := T.arms i r
    let J := (N : ℝ) / T.design.width i * ∫ s, |deriv (T.design.bump i) s|
    (∫ t in (L * a.start)..(L * a.stop), ‖deriv (a.H j) t‖) ≤
      2 * (c.hbar / L * a.P) * ((T.design.offset i + M) * J + D * T.K i) := by
  let a := T.arms i r
  let s₀ := L * a.start
  let s₁ := L * a.stop
  let J := (N : ℝ) / T.design.width i * ∫ s, |deriv (T.design.bump i) s|
  let q (side : Bool) := physicalBump L u (date side)
  let Q (side : Bool) (t : ℝ) := q side t • jet.G side (t / L)
  let δ := -c.hbar / L * Real.sqrt j.val
  let E (side : Bool) (t : ℝ) := Real.sqrt a.P *
    (M * |deriv (q side) t| + (D * T.K i / L) * |q side t|)
  have hOrder : s₀ ≤ s₁ := mul_le_mul_of_nonneg_left a.forward.le hL.le
  have hWindow := (T.limits.2.2 i r).2.2
  unfold Window at hWindow
  rw [site] at hWindow
  rcases hWindow with ⟨_, _, _, _, _, _, _, _, hPair, _, _, _, _, _, _, _, _, hCarrier, _⟩
  have hK : 0 ≤ T.K i := hCarrier ▸ norm_nonneg _
  have hHbar : 0 < c.hbar := c.quantum
  have hQ (side : Bool) : ContDiff ℝ 1 (Q side) := grazingBumpProduct_smooth i r site jet side
  have hq (side : Bool) : ContDiff ℝ 1 (q side) := (hPair.2.1 1).comp (by fun_prop)
  have hqD (side : Bool) : Continuous fun t => |deriv (q side) t| :=
    ((hq side).deriv' (n := 0)).continuous.abs
  have hE (side : Bool) : Continuous (E side) :=
    continuous_const.mul ((continuous_const.mul (hqD side)).add
      (continuous_const.mul (hq side).continuous.abs))
  have hOffset := pilotGrazing_offset_smooth i r site
  have hOffsetD : Continuous fun t => |deriv a.offset t| := (hOffset.deriv' (n := 0)).continuous.abs
  have hEq : a.H j = fun t => a.offset t • (1 : Op x.H) + δ • (Q false t - Q true t) :=
    grazingForce_jet_eq i r site j jet
  have hDrive : ContDiff ℝ 1 (a.H j) := by
    rw [hEq]
    exact (hOffset.smul contDiff_const).add
      ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => δ)).smul ((hQ false).sub (hQ true)))
  have hPoint (t : ℝ) :
      ‖deriv (a.H j) t‖ ≤ |deriv a.offset t| + |δ| * (E false t + E true t) := by
    have ho := (hOffset.differentiable (by simp) t).hasDerivAt.smul_const (1 : Op x.H)
    have h₀ := ((hQ false).differentiable (by simp) t).hasDerivAt
    have h₁ := ((hQ true).differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (a.H j)
        (deriv a.offset t • (1 : Op x.H) + δ • (deriv (Q false) t - deriv (Q true) t)) t := by
      rw [hEq]
      exact ho.add ((h₀.sub h₁).const_smul δ)
    rw [hd.deriv]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine add_le_add (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le) ?_
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (grazingBumpProduct_deriv_le hL i r site jet false t)
      (grazingBumpProduct_deriv_le hL i r site jet true t))) (abs_nonneg δ)
  have hEInt (side : Bool) :
      (∫ t in s₀..s₁, E side t) ≤ Real.sqrt a.P * (M * J + D * T.K i) := by
    have hd : (∫ t in s₀..s₁, |deriv (q side) t|) ≤ J := by
      unfold q physicalBump
      rw [(grazingScale_data i r site).2.2.2]
      exact grazing_bump_deriv_bound i hL (grazingScale_positive i r site) _ _ _ hOrder
    have hqI : (∫ t in s₀..s₁, |q side t|) ≤ L :=
      physicalBump_integral_abs_le hL i r site side hOrder
    unfold E
    have hInt₀ : IntervalIntegrable (fun t => M * |deriv (q side) t|) volume s₀ s₁ :=
      (continuous_const.mul (hqD side)).intervalIntegrable _ _
    have hInt₁ : IntervalIntegrable (fun t => (D * T.K i / L) * |q side t|) volume s₀ s₁ :=
      (continuous_const.mul (hq side).continuous.abs).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hInt₀ hInt₁]
    simp_rw [intervalIntegral.integral_const_mul]
    calc
      _ ≤ Real.sqrt a.P * (M * J + (D * T.K i / L) * L) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hd hM)
          (mul_le_mul_of_nonneg_left hqI (by positivity))) (Real.sqrt_nonneg _)
      _ = _ := by rw [div_mul_cancel₀ _ hL.ne']
  have hJ : 0 ≤ J := mul_nonneg (by have := T.design.widthPositive i; positivity)
    (integral_nonneg fun _ => abs_nonneg _)
  have hLevel : Real.sqrt j.val * Real.sqrt a.P ≤ (a.P : ℝ) := by
    calc
      _ ≤ Real.sqrt a.P * Real.sqrt a.P := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast j.isLt.le)) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hδ : |δ| = c.hbar / L * Real.sqrt j.val := by
    simp [δ, abs_mul, abs_div, abs_of_pos hHbar, abs_of_pos hL, abs_of_nonneg (Real.sqrt_nonneg _)]
  let O := ∫ t in s₀..s₁, |deriv a.offset t|
  change (∫ t in s₀..s₁, ‖deriv (a.H j) t‖) ≤
    2 * (c.hbar / L * a.P) * ((T.design.offset i + M) * J + D * T.K i)
  calc
    _ ≤ ∫ t in s₀..s₁, |deriv a.offset t| + |δ| * (E false t + E true t) :=
      intervalIntegral.integral_mono_on hOrder
        ((hDrive.deriv' (n := 0)).continuous.norm.intervalIntegrable _ _)
        ((hOffsetD.add (continuous_const.mul ((hE false).add (hE true)))).intervalIntegrable _ _)
        (fun t _ => hPoint t)
    _ = O + |δ| * ((∫ t in s₀..s₁, E false t) + (∫ t in s₀..s₁, E true t)) := by
      have hI : IntervalIntegrable (fun t => |δ| * (E false t + E true t)) volume s₀ s₁ :=
        (continuous_const.mul ((hE false).add (hE true))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hOffsetD.intervalIntegrable s₀ s₁) hI,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((hE false).intervalIntegrable s₀ s₁) ((hE true).intervalIntegrable s₀ s₁)]
    _ ≤ 2 * (c.hbar / L * T.design.offset i * a.P) * J +
        |δ| * (2 * (Real.sqrt a.P * (M * J + D * T.K i))) := by
      refine add_le_add (pilotGrazing_offset_variation hL i r site) ?_
      rw [two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (hEInt false) (hEInt true)) (abs_nonneg _)
    _ = 2 * (c.hbar / L * T.design.offset i * a.P) * J +
        (2 * (c.hbar / L) * (M * J + D * T.K i)) * (Real.sqrt j.val * Real.sqrt a.P) := by
      rw [hδ]
      ring
    _ ≤ 2 * (c.hbar / L * T.design.offset i * a.P) * J +
        (2 * (c.hbar / L) * (M * J + D * T.K i)) * a.P :=
      add_le_add_right (mul_le_mul_of_nonneg_left hLevel (by positivity)) _
    _ = _ := by ring

end QG.Scalar.Laboratory.NativePilotAdmission
