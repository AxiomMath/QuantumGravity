import QG.Scalar.Measurements.Survey.Apparatus.PilotVariationBudget
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The exact grazing scalar offset, including both physical bumps. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources Canonical.PilotSettings
open ScalarModel.Stations (Record armPair levels frequency)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

private theorem grazingScale_data (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) :
    2 ≤ i.val ∧ (T.arms i r).P = ⌊(N : ℝ) ^ (7/4 : ℝ)⌋₊ ∧
      T.K i ≤ C * (N : ℝ) ^ (9/4 : ℝ) ∧ u = T.design.endBump N i := by
  have h := (T.limits.2.2 i r).2.2
  unfold Window at h
  rw [site] at h
  rcases h with ⟨hP, _, hK, _, _, _, hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hu, _⟩
  have ih : ¬ i.val < 2 := Nat.not_lt.mpr hi
  exact ⟨hi, by simpa only [levels, ite_eq_right ih] using hP,
    by simpa only [frequency, ite_eq_right ih] using hK, hu⟩

private theorem grazingScale_positive (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) : 0 < N := by
  have hP := (grazingScale_data i r site).2.1
  by_contra! h
  have hz : (N : ℝ) ^ (7/4 : ℝ) = 0 := by
    have hn : (N : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero h
    rw [hn, Real.zero_rpow (by norm_num)]
  rw [hz, Nat.floor_zero] at hP
  exact (Nat.ne_of_gt (T.arms i r).levels_positive) hP

/-- Rounding the actual grazing level and using its installed frequency
bound gives the fourth-power schedule scale without adjusting its constant. -/
theorem pilotGrazing_levels_times_frequency (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) :
    ((T.arms i r).P : ℝ) * T.K i ≤ C * (N : ℝ) ^ 4 := by
  obtain ⟨_, hP, hK, _⟩ := grazingScale_data i r site
  have hN : 0 < (N : ℝ) := by exact_mod_cast grazingScale_positive i r site
  have hWindow := (T.limits.2.2 i r).2.2
  unfold Window at hWindow
  rw [site] at hWindow
  rcases hWindow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCarrier, _⟩
  have hK0 : 0 ≤ T.K i := hCarrier ▸ norm_nonneg _
  have hP' : ((T.arms i r).P : ℝ) ≤ (N : ℝ) ^ (7/4 : ℝ) :=
    hP.symm ▸ Nat.floor_le (Real.rpow_nonneg hN.le _)
  calc
    _ ≤ (N : ℝ) ^ (7/4 : ℝ) * (C * (N : ℝ) ^ (9/4 : ℝ)) :=
      mul_le_mul hP' hK hK0 (Real.rpow_nonneg hN.le _)
    _ = C * (N : ℝ) ^ 4 := by
      rw [mul_left_comm, ← Real.rpow_add hN, show (7/4 : ℝ) + 9/4 = 4 by norm_num]
      exact congrArg (fun z : ℝ => C * z) (Real.rpow_natCast (N : ℝ) 4)

private theorem grazing_abs_pulse_eq (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) (s : ℝ) :
    |(T.arms i r).h s| = u (s - date false) + u (s - date true) := by
  obtain ⟨_, pair, hd, _⟩ := grazingWindow_data T i r site
  have hzero (side : Bool) (h : s ∉ bumpDates u (date side)) : u (s - date side) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun t => u (t - date side)) h
  rw [pair.2.2.2.2]
  dsimp only
  by_cases hs : s ∈ bumpDates u (date false)
  · rw [hzero true (fun ht => Set.disjoint_left.mp hd hs ht), sub_zero, add_zero,
      abs_of_nonneg (pair.2.2.1 _)]
  · rw [hzero false hs, zero_sub, zero_add, abs_neg, abs_of_nonneg (pair.2.2.1 _)]

/-- Both bumps contribute with a positive sign to the actual common phase
offset, even though the quadrature force uses opposite signs. -/
theorem pilotGrazing_offset_eq (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) :
    let a := T.arms i r
    a.offset = fun s => c.hbar / L * T.design.offset i * a.P *
      (u (s / L - date false) + u (s / L - date true)) := by
  funext s
  rw [(grazingWindow_data T i r site).2.2.2 s, grazing_abs_pulse_eq i r site]

/-- The grazing scalar offset is smooth at the two switch edges and between
the disjoint powered windows. -/
theorem pilotGrazing_offset_smooth (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) :
    ContDiff ℝ 1 (T.arms i r).offset := by
  have hu := (grazingWindow_data T i r site).2.1.2.1 1
  rw [pilotGrazing_offset_eq i r site]
  exact contDiff_const.mul ((hu.comp (by fun_prop)).add (hu.comp (by fun_prop)))

theorem pilotGrazing_offset_endpoints (hL : 0 < L) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) :
    let a := T.arms i r
    a.offset (L * a.start) = 0 ∧ a.offset (L * a.stop) = 0 := by
  let a := T.arms i r
  have hs : Function.support a.h ⊆ Ioo a.start a.stop := by
    rw [← interior_Icc]
    exact interior_maximal (subset_closure.trans a.valid.2.1) (a.valid.1 0).continuous.isOpen_support
  have hStart : a.h a.start = 0 := by
    by_contra h
    exact lt_irrefl _ (hs h).1
  have hStop : a.h a.stop = 0 := by
    by_contra h
    exact lt_irrefl _ (hs h).2
  change a.offset (L * a.start) = 0 ∧ a.offset (L * a.stop) = 0
  rw [(grazingWindow_data T i r site).2.2.2, (grazingWindow_data T i r site).2.2.2]
  simp [a, hL.ne', show (T.arms i r).h (T.arms i r).start = 0 from hStart,
    show (T.arms i r).h (T.arms i r).stop = 0 from hStop]

private theorem integral_rescaled_bump_le {f : ℝ → ℝ}
    (integrable : Integrable f) (nonneg : ∀ t, 0 ≤ f t)
    {start stop width : ℝ} (order : start ≤ stop) (hL : 0 < L) (hw : 0 < width) (d : ℝ) :
    (∫ s in start..stop, f ((s / L - d) / width)) ≤ (L * width) * ∫ s, f s := by
  calc
    _ = L * (∫ s in start / L - d..stop / L - d, f (s / width)) :=
      intervalIntegral.integral_comp_div_sub (fun z => f (z / width)) hL.ne' d
    _ = (L * width) * (∫ s in (start / L - d) / width..(stop / L - d) / width, f s) := by
      rw [intervalIntegral.integral_comp_div f hw.ne', smul_eq_mul, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL.le hw.le)
      rw [intervalIntegral.integral_of_le (by gcongr)]
      exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ nonneg) integrable

private theorem grazing_bump_deriv_bound (i : Fin 6) (hL : 0 < L) (hN : 0 < N)
    (d start stop : ℝ) (order : start ≤ stop) :
    (∫ s in start..stop, |deriv (fun t => T.design.endBump N i (t / L - d)) s|) ≤
      (N : ℝ) / T.design.width i * ∫ s, |deriv (T.design.bump i) s| := by
  let width := T.design.width i / (N : ℝ)
  let f := T.design.bump i
  have hw : 0 < width := div_pos (T.design.widthPositive i) (by exact_mod_cast hN)
  have hf := T.design.bumpSmooth i 1
  have hs : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (T.design.bumpSupport i)
  have hInt : Integrable (fun t => |deriv f t|) :=
    ((hf.deriv' (n := 0)).continuous.integrable_of_hasCompactSupport hs.deriv).norm
  have hDiff (t : ℝ) : deriv (fun s => T.design.endBump N i (s / L - d)) t =
      (L * width * width)⁻¹ * deriv f ((t / L - d) / width) := by
    have ha := ((((hasDerivAt_id t).div_const L).sub_const d).div_const width)
    have hb := (hf.differentiable (by simp) ((t / L - d) / width)).hasDerivAt
    have h := ((hb.comp t ha).div_const width).deriv
    change deriv (fun s => f ((s / L - d) / width) / width) t = _
    change deriv (fun s => f ((s / L - d) / width) / width) t = _ at h
    rw [h]
    simp only [mul_inv_rev, div_eq_mul_inv]
    ring
  have hcoef : 0 ≤ (L * width * width)⁻¹ := by positivity
  simp_rw [hDiff, abs_mul, abs_of_nonneg hcoef]
  rw [intervalIntegral.integral_const_mul]
  have hBound := mul_le_mul_of_nonneg_left
    (integral_rescaled_bump_le (L := L) hInt (fun t => abs_nonneg (deriv f t)) order hL hw d) hcoef
  refine hBound.trans_eq ?_
  have hinv : width⁻¹ = (N : ℝ) / T.design.width i := by
    simp [width, inv_div]
  calc
    _ = width⁻¹ * (∫ s, |deriv f s|) := by field_simp
    _ = _ := by rw [hinv]

/-- The literal grazing offset contributes at most the two bump derivative
integrals, with its full physical prefactor and inverse scaled width. -/
theorem pilotGrazing_offset_variation (hL : 0 < L) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) :
    let a := T.arms i r
    (∫ s in (L * a.start)..(L * a.stop), |deriv a.offset s|) ≤
      2 * (c.hbar / L * T.design.offset i * a.P) *
        ((N : ℝ) / T.design.width i * ∫ s, |deriv (T.design.bump i) s|) := by
  let a := T.arms i r
  let s₀ := L * a.start
  let s₁ := L * a.stop
  let κ := c.hbar / L * T.design.offset i * a.P
  let B := (N : ℝ) / T.design.width i * ∫ s, |deriv (T.design.bump i) s|
  let g (side : Bool) (s : ℝ) := u (s / L - date side)
  have hL0 : 0 ≤ L := hL.le
  have hOrder : s₀ ≤ s₁ := mul_le_mul_of_nonneg_left a.forward.le hL0
  have hOffset : 0 < T.design.offset i := T.design.offsetPositive i
  have hHbar : 0 < c.hbar := c.quantum
  have hκ : 0 ≤ κ := by positivity
  have hu := (grazingWindow_data T i r site).2.1.2.1 1
  have hg (side : Bool) : ContDiff ℝ 1 (g side) := hu.comp (by fun_prop)
  have hcg (side : Bool) : Continuous fun s => |deriv (g side) s| :=
    ((hg side).deriv' (n := 0)).continuous.abs
  have ho : Continuous fun s => |deriv a.offset s| :=
    ((pilotGrazing_offset_smooth i r site).deriv' (n := 0)).continuous.abs
  have hgd (s : ℝ) : deriv a.offset s = κ * (deriv (g false) s + deriv (g true) s) := by
    have h₀ := ((hg false).differentiable (by simp) s).hasDerivAt
    have h₁ := ((hg true).differentiable (by simp) s).hasDerivAt
    have h := ((h₀.add h₁).const_mul κ)
    have hd : HasDerivAt a.offset (κ * (deriv (g false) s + deriv (g true) s)) s := by
      rw [pilotGrazing_offset_eq i r site]
      exact h
    exact hd.deriv
  have hGB (side : Bool) : (∫ s in s₀..s₁, |deriv (g side) s|) ≤ B := by
    unfold g
    rw [(grazingScale_data i r site).2.2.2]
    exact grazing_bump_deriv_bound i hL (grazingScale_positive i r site) _ _ _ hOrder
  change (∫ s in s₀..s₁, |deriv a.offset s|) ≤ 2 * κ * B
  calc
    _ ≤ ∫ s in s₀..s₁, κ * (|deriv (g false) s| + |deriv (g true) s|) := by
      apply intervalIntegral.integral_mono_on hOrder (ho.intervalIntegrable _ _)
        ((continuous_const.mul ((hcg false).add (hcg true))).intervalIntegrable _ _)
      intro s _
      rw [hgd s, abs_mul, abs_of_nonneg hκ]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hκ
    _ = κ * ((∫ s in s₀..s₁, |deriv (g false) s|) +
        ∫ s in s₀..s₁, |deriv (g true) s|) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hcg false).intervalIntegrable _ _) ((hcg true).intervalIntegrable _ _)]
    _ ≤ κ * (B + B) := mul_le_mul_of_nonneg_left (add_le_add (hGB false) (hGB true)) hκ
    _ = _ := by ring

end QG.Scalar.Laboratory.NativePilotAdmission
