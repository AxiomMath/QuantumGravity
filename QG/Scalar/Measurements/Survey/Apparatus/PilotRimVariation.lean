import QG.Scalar.Measurements.Survey.Apparatus.PilotVariationBudget
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Norm variation of the stationary saturated rim drive in physical time. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources Recognition Witness
open ScalarModel.Stations (Record levels gridScale)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

private theorem switchTrace_of_contDiff {K : Hilbert} {V : ℝ → Op K} {start stop : ℝ}
    (ordered : start ≤ stop) (smooth : ContDiff ℝ 1 V) (symmetric : ∀ t, IsSelfAdjoint (V t))
    (ends : V start = 0 ∧ V stop = 0) : SwitchTrace V start stop := by
  have hd := smooth.differentiable (by simp)
  have hc : Continuous (deriv V) := (smooth.deriv' (n := 0)).continuous
  refine ⟨ordered, ends, Eventually.of_forall hd, Eventually.of_forall fun t => ?_,
    hc.intervalIntegrable _ _, fun t _ => ?_⟩
  · have hstar := (hd t).hasDerivAt.star
    have hf : (fun s => star (V s)) = V := funext fun s => (symmetric s).star_eq
    rw [hf] at hstar
    exact hstar.deriv.symm
  · exact (intervalIntegral.integral_deriv_eq_sub (fun s _ => hd s) (hc.intervalIntegrable _ _)).symm

private theorem rimWindow_variation_data (i : Fin 6) (r : Record) {f : TT} {y p : Space3}
    (site : T.sites i r = .rim f y p) :
    let a := T.arms i r
    let τ := a.stop - a.start
    i.val < 2 ∧ a.P = levels N i (T.K i) ∧ (∀ t, a.cut t = 1) ∧
      a.h = (fun t => T.h₀ ((t-a.start)/τ)/τ) ∧
      T.K i * τ = T.design.rimX (decide (i ≠ 0)) * gridScale N ∧
      (∀ t, a.generator t = a.generator a.start) := by
  have h := (T.limits.2.2 i r).2.2
  unfold Window at h
  rw [site] at h
  rcases h with ⟨hP, _, _, _, _, hi, hc, _, _, hh, hK, hGen, _, _, _, _, _, _, _, hAxis, _⟩
  refine ⟨hi, hP, hc, hh, hK, fun t => ?_⟩
  rw [hGen t, hGen (T.arms i r).start, hAxis t, hAxis (T.arms i r).start]

/-- The installed rim rounding and time schedule give the exact upper bound
on levels per unit scaled switch duration. -/
theorem pilotRim_levels_per_duration (i : Fin 6) (r : Record) {f : TT} {y p : Space3}
    (site : T.sites i r = .rim f y p) :
    let a := T.arms i r
    (a.P : ℝ) / (a.stop - a.start) ≤ (N : ℝ) ^ 4 / T.design.rimX (decide (i ≠ 0)) := by
  let a := T.arms i r
  let τ := a.stop - a.start
  let X := T.design.rimX (decide (i ≠ 0))
  obtain ⟨hi, hP, _, _, hScale, _⟩ := rimWindow_variation_data i r site
  have hτ : 0 < τ := sub_pos.mpr a.forward
  have hX : 0 < X := T.design.rimXPositive _
  have hP' : a.P = ⌊(N : ℝ) ^ 4 * gridScale N / T.K i⌋₊ := by
    simpa only [levels, ite_eq_left hi] using hP
  have hf : 0 < (N : ℝ) ^ 4 * gridScale N / T.K i :=
    lt_of_lt_of_le zero_lt_one (Nat.floor_pos.mp (hP' ▸ a.levels_positive))
  have hz : 0 < gridScale N := by
    have hz0 : 0 ≤ gridScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
    apply lt_of_le_of_ne hz0
    intro hz
    rw [← hz, mul_zero, zero_div] at hf
    exact lt_irrefl _ hf
  have hK : 0 < T.K i := pos_of_mul_pos_left (hScale.symm ▸ mul_pos hX hz) hτ.le
  have hFloor : (a.P : ℝ) ≤ (N : ℝ) ^ 4 * gridScale N / T.K i :=
    hP'.symm ▸ Nat.floor_le hf.le
  have hscale' : gridScale N / T.K i = τ / X := by
    apply (div_eq_div_iff hK.ne' hX.ne').mpr
    simpa only [mul_comm] using hScale.symm
  calc
    (a.P : ℝ) / τ ≤ ((N : ℝ) ^ 4 * gridScale N / T.K i) / τ :=
      div_le_div_of_nonneg_right hFloor hτ.le
    _ = (N : ℝ) ^ 4 / X := by
      rw [mul_div_assoc, hscale']
      field_simp

private def rimPhysicalPulse (a : Arm w L) (j : Fin a.P) (t : ℝ) : ℝ :=
  -c.hbar / L * Real.sqrt j.val * a.h (t / L)

private theorem rimPhysicalPulse_smooth (a : Arm w L) (j : Fin a.P) :
    ContDiff ℝ 1 (rimPhysicalPulse a j) :=
  contDiff_const.mul ((a.valid.1 1).comp (by fun_prop))

private theorem rimForce (i : Fin 6) (r : Record) {f : TT} {y p : Space3}
    (site : T.sites i r = .rim f y p) (j : Fin (T.arms i r).P) :
    let a := T.arms i r
    a.H j = fun t => a.offset t • (1 : Op x.H) + rimPhysicalPulse a j t • a.generator a.start := by
  obtain ⟨_, _, hCut, _, _, hGen⟩ := rimWindow_variation_data i r site
  funext t
  rw [((T.arms i r).force j t).1, hCut, one_mul, mul_one, hGen]
  rfl

private theorem rimGenerator_norm_symmetric (i : Fin 6) (r : Record) {f : TT} {y p : Space3}
    (site : T.sites i r = .rim f y p) {M : ℝ} (hM : ∀ s, |T.design.saturation s| ≤ M) :
    let a := T.arms i r
    ‖a.generator a.start‖ ≤ Real.sqrt a.P * M ∧ IsSelfAdjoint (a.generator a.start) := by
  let a := T.arms i r
  have h := (T.limits.2.2 i r).2.2
  unfold Window at h
  rw [site] at h
  have hGen := h.2.2.2.2.2.2.2.2.2.2.2.1
  let F (s : ℝ) : ℂ := ↑(Real.sqrt a.P * T.design.saturation (s / Real.sqrt a.P))
  have hFC : Continuous F := Complex.continuous_ofReal.comp
    (continuous_const.mul ((T.design.saturationSmooth 0).continuous.comp (by fun_prop)))
  have hFB (s : ℝ) : ‖F s‖ ≤ Real.sqrt a.P * M := by
    simp only [F, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hM _) (Real.sqrt_nonneg _)
  have hBB : IsBoundedBorel F := ⟨hFC.measurable, _, hFB⟩
  change ‖a.generator a.start‖ ≤ _ ∧ IsSelfAdjoint (a.generator a.start)
  rw [hGen a.start]
  change ‖(w.Φ (dilate L (a.axis a.start))).bounded F‖ ≤ _ ∧
    IsSelfAdjoint ((w.Φ (dilate L (a.axis a.start))).bounded F)
  refine ⟨boundedNorm _ hBB ((norm_nonneg _).trans (hFB 0)) hFB, ?_⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff', boundedAdj _ hBB]
  congr 1
  funext s
  exact Complex.conj_ofReal _

private theorem rimPhysicalPulse_endpoints (hL : 0 < L) (a : Arm w L) (j : Fin a.P) :
    rimPhysicalPulse a j (L * a.start) = 0 ∧ rimPhysicalPulse a j (L * a.stop) = 0 := by
  have hs : Function.support a.h ⊆ Ioo a.start a.stop := by
    rw [← interior_Icc]
    exact interior_maximal (subset_closure.trans a.valid.2.1) (a.valid.1 0).continuous.isOpen_support
  have hstart : a.h a.start = 0 := by
    by_contra h
    exact (lt_irrefl _ (hs h).1)
  have hstop : a.h a.stop = 0 := by
    by_contra h
    exact (lt_irrefl _ (hs h).2)
  simp [rimPhysicalPulse, hL.ne', hstart, hstop]

/-- A rim offset with the physical switch regularity and zero endpoints
produces the switch trace of the actual saturated Hamiltonian. -/
theorem pilotRim_switchTrace (hL : 0 < L) (i : Fin 6) (r : Record) {f : TT} {y p : Space3}
    (site : T.sites i r = .rim f y p) (j : Fin (T.arms i r).P)
    (offsetSmooth : ContDiff ℝ 1 (T.arms i r).offset)
    (offsetEnds : let a := T.arms i r; a.offset (L * a.start) = 0 ∧ a.offset (L * a.stop) = 0) :
    let a := T.arms i r
    SwitchTrace (a.H j) (L * a.start) (L * a.stop) := by
  let a := T.arms i r
  have heq := rimForce i r site j
  obtain ⟨M, hM⟩ := T.design.saturationCompact.exists_bound_of_continuous
    (T.design.saturationSmooth 0).continuous
  have hGen := (rimGenerator_norm_symmetric i r site (M := M)
    (by simpa only [Real.norm_eq_abs] using hM)).2
  dsimp only at heq ⊢
  rw [heq]
  apply switchTrace_of_contDiff (mul_le_mul_of_nonneg_left a.forward.le hL.le)
  · exact (offsetSmooth.smul contDiff_const).add ((rimPhysicalPulse_smooth a j).smul contDiff_const)
  · intro t
    simp [IsSelfAdjoint, star_add, star_smul, hGen.star_eq]
  · obtain ⟨hStart, hStop⟩ := rimPhysicalPulse_endpoints hL a j
    change (a.offset (L * a.start) • (1 : Op x.H) +
      rimPhysicalPulse a j (L * a.start) • a.generator a.start = 0) ∧
      (a.offset (L * a.stop) • (1 : Op x.H) +
        rimPhysicalPulse a j (L * a.stop) • a.generator a.start = 0)
    have hOStart : a.offset (L * a.start) = 0 := offsetEnds.1
    have hOStop : a.offset (L * a.stop) = 0 := offsetEnds.2
    simp only [hOStart, hOStop, hStart, hStop, zero_smul, add_zero, and_self]

private theorem integral_abs_deriv_affine {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (k s δ : ℝ) (hδ : 0 < δ) :
    (∫ t in s..(s + δ), |deriv (fun u => k * f ((u - s) / δ)) t|) =
      |k| * ∫ u in (0 : ℝ)..1, |deriv f u| := by
  have hDiff (t : ℝ) : deriv (fun u => k * f ((u - s) / δ)) t =
      k * (deriv f ((t - s) / δ) / δ) := by
    have ht := (((hasDerivAt_id t).sub_const s).div_const δ)
    have hc := (hf.differentiable (by simp) ((t - s) / δ)).hasDerivAt
    simpa only [Function.comp_def, id_eq, mul_one_div] using ((hc.comp t ht).const_mul k).deriv
  simp_rw [hDiff, abs_mul, abs_div, abs_of_pos hδ,
    show ∀ z : ℝ, |k| * (z / δ) = (|k| / δ) * z from fun z => by ring]
  rw [intervalIntegral.integral_const_mul]
  have hChange : (∫ t in s..(s + δ), |deriv f ((t - s) / δ)|) =
      δ * ∫ u in (0 : ℝ)..1, |deriv f u| := by
    calc
      _ = ∫ t in (0 : ℝ)..δ, |deriv f (t / δ)| := by
        simpa only [sub_self, add_sub_cancel_left] using
          intervalIntegral.integral_comp_sub_right
            (a := s) (b := s + δ) (f := fun z => |deriv f (z / δ)|) s
      _ = _ := by
        simpa only [zero_div, div_self hδ.ne', smul_eq_mul] using
          intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := δ)
            (fun z => |deriv f z|) hδ.ne'
  rw [hChange]
  field_simp

private theorem rimPhysicalPulse_variation (hL : 0 < L) (i : Fin 6) (r : Record)
    {f : TT} {y p : Space3} (site : T.sites i r = .rim f y p) (j : Fin (T.arms i r).P) :
    let a := T.arms i r
    (∫ t in (L * a.start)..(L * a.stop), |deriv (rimPhysicalPulse a j) t|) =
      (c.hbar / L * Real.sqrt j.val / (a.stop - a.start)) *
        ∫ u in (0 : ℝ)..1, |deriv T.h₀ u| := by
  let a := T.arms i r
  let τ := a.stop - a.start
  have hτ : 0 < τ := sub_pos.mpr a.forward
  have hh := (rimWindow_variation_data i r site).2.2.2.1
  have hExtend : L * a.stop = L * a.start + L * τ := by dsimp [τ]; ring
  have hShape : rimPhysicalPulse a j = fun t =>
      (-c.hbar / L * Real.sqrt j.val / τ) * T.h₀ ((t - L * a.start) / (L * τ)) := by
    funext t
    unfold rimPhysicalPulse
    change -c.hbar / L * Real.sqrt j.val * a.h (t / L) = _
    rw [hh]
    have hArg : (t / L - a.start) / τ = (t - L * a.start) / (L * τ) := by
      field_simp [hL.ne', hτ.ne']
    change -c.hbar / L * Real.sqrt j.val * (T.h₀ ((t / L - a.start) / τ) / τ) = _
    rw [hArg]
    ring
  dsimp only
  change (∫ t in (L * a.start)..(L * a.stop), |deriv (rimPhysicalPulse a j) t|) =
    c.hbar / L * Real.sqrt j.val / τ * (∫ u in (0 : ℝ)..1, |deriv T.h₀ u|)
  rw [hShape, hExtend, integral_abs_deriv_affine (T.shape.1 1) _ _ _ (mul_pos hL hτ)]
  simp [abs_div, abs_mul, abs_of_pos hτ, abs_of_pos hL, abs_of_pos c.quantum,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The actual complete rim drive variation is bounded by the literal
offset variation and the scaled stationary saturated contribution. -/
theorem pilotRim_fullDriveVariation (hL : 0 < L) (i : Fin 6) (r : Record)
    {f : TT} {y p : Space3} (site : T.sites i r = .rim f y p) (j : Fin (T.arms i r).P)
    (offsetSmooth : ContDiff ℝ 1 (T.arms i r).offset)
    {M : ℝ} (hM : ∀ s, |T.design.saturation s| ≤ M) :
    let a := T.arms i r
    (∫ t in (L * a.start)..(L * a.stop), ‖deriv (a.H j) t‖) ≤
      (∫ t in (L * a.start)..(L * a.stop), |deriv a.offset t|) +
        (c.hbar / L * M * (∫ u in (0 : ℝ)..1, |deriv T.h₀ u|)) *
        ((N : ℝ) ^ 4 / T.design.rimX (decide (i ≠ 0))) := by
  let a := T.arms i r
  let τ := a.stop - a.start
  let D := ∫ u in (0 : ℝ)..1, |deriv T.h₀ u|
  let G := a.generator a.start
  let η := rimPhysicalPulse a j
  have horder := mul_le_mul_of_nonneg_left a.forward.le hL.le
  have hτ : 0 < τ := sub_pos.mpr a.forward
  have hη := rimPhysicalPulse_smooth a j
  have ho : Continuous (fun t => |deriv a.offset t|) :=
    (offsetSmooth.deriv' (n := 0)).continuous.abs
  have hp : Continuous (fun t => |deriv η t|) := (hη.deriv' (n := 0)).continuous.abs
  have heq := rimForce i r site j
  have hDrive : ContDiff ℝ 1 (a.H j) := by
    dsimp only at heq
    rw [heq]
    exact (offsetSmooth.smul contDiff_const).add (hη.smul contDiff_const)
  have hInt : IntervalIntegrable (fun t => ‖deriv (a.H j) t‖) volume
      (L * a.start) (L * a.stop) := (hDrive.deriv' (n := 0)).continuous.norm.intervalIntegrable _ _
  have hPoint (t : ℝ) : ‖deriv (a.H j) t‖ ≤ |deriv a.offset t| + ‖G‖ * |deriv η t| := by
    have hdo := (offsetSmooth.differentiable (by simp) t).hasDerivAt.smul_const (1 : Op x.H)
    have hdp := (hη.differentiable (by simp) t).hasDerivAt.smul_const G
    dsimp only at heq
    have hd : HasDerivAt (a.H j) (deriv a.offset t • (1 : Op x.H) + deriv η t • G) t := by
      rw [heq]
      exact hdo.add hdp
    rw [hd.deriv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
    · rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have hNonneg : 0 ≤ D :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hq : 0 < c.hbar := c.quantum
  have hj : Real.sqrt j.val * Real.sqrt a.P ≤ (a.P : ℝ) := by
    calc
      _ ≤ Real.sqrt a.P * Real.sqrt a.P := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast j.isLt.le)) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hCoeff : ‖G‖ * (c.hbar / L * Real.sqrt j.val / τ * D) ≤
      (c.hbar / L * M * D) * ((a.P : ℝ) / τ) := by
    calc
      _ ≤ (Real.sqrt a.P * M) * (c.hbar / L * Real.sqrt j.val / τ * D) :=
        mul_le_mul_of_nonneg_right (rimGenerator_norm_symmetric i r site hM).1 (by positivity)
      _ = (c.hbar / L * M * D / τ) * (Real.sqrt j.val * Real.sqrt a.P) := by ring
      _ ≤ (c.hbar / L * M * D / τ) * (a.P : ℝ) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      _ = _ := by ring
  let O := ∫ t in (L * a.start)..(L * a.stop), |deriv a.offset t|
  change (∫ t in (L * a.start)..(L * a.stop), ‖deriv (a.H j) t‖) ≤
    O + (c.hbar / L * M * D) * ((N : ℝ) ^ 4 / T.design.rimX (decide (i ≠ 0)))
  calc
    _ ≤ ∫ t in (L * a.start)..(L * a.stop), |deriv a.offset t| + ‖G‖ * |deriv η t| :=
      intervalIntegral.integral_mono_on horder hInt
        ((ho.add (continuous_const.mul hp)).intervalIntegrable _ _) (fun t _ => hPoint t)
    _ = O + ‖G‖ * (c.hbar / L * Real.sqrt j.val / τ * D) := by
      have hpI : IntervalIntegrable (fun t => ‖G‖ * |deriv η t|) volume
          (L * a.start) (L * a.stop) := (continuous_const.mul hp).intervalIntegrable _ _
      have hIntEq := intervalIntegral.integral_add (ho.intervalIntegrable (L * a.start) (L * a.stop)) hpI
      rw [hIntEq, intervalIntegral.integral_const_mul]
      exact congrArg (fun R => O + ‖G‖ * R) (rimPhysicalPulse_variation hL i r site j)
    _ ≤ _ := add_le_add_right (hCoeff.trans (mul_le_mul_of_nonneg_left
      (pilotRim_levels_per_duration i r site) (by positivity))) _

end QG.Scalar.Laboratory.NativePilotAdmission
