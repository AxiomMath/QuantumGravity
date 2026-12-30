import QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Uniform derivatives of the installed normalized log windows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel

open private logMeshBumpAt logMeshSquares momentumMeshWindow retainedIndex retainedIndex_sum
  from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows

set_option synthInstance.maxSize 2048

private theorem logMeshWindow_translate (m : ℤ) (x : ℝ) :
    logMeshWindow m x = logMeshWindow 0 (x - (m : ℝ) / 2) := by
  have hB (n : ℤ) : logMeshBumpAt (n + m) x = logMeshBumpAt n (x - (m : ℝ) / 2) := by
    unfold logMeshBumpAt
    congr 1
    push_cast
    ring
  have hS : logMeshSquares x = logMeshSquares (x - (m : ℝ) / 2) := by
    unfold logMeshSquares
    calc
      _ = ∑' n : ℤ, logMeshBumpAt (n+m) x ^ 2 :=
        ((Equiv.addRight m).tsum_eq (fun n : ℤ => logMeshBumpAt n x ^ 2)).symm
      _ = _ := by simp_rw [hB]
  rw [logMeshWindow, logMeshWindow, hS, ← hB, zero_add]

private theorem logMeshWindow_zero_compactSupport : HasCompactSupport (logMeshWindow 0) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := -(3/8 : ℝ)) (b := 3/8)) isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change logMeshWindow 0 x ≠ 0 at hx
  have h : |x| < 3/8 := by
    by_contra! hh
    exact hx (logMeshWindow_zero (by simpa using hh))
  exact ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩

/-- Every window is a translate of the same compactly supported smooth
function in the unwrapped log coordinate. The derivative constant is global. -/
theorem logMeshWindow_deriv_bound :
    ∃ C ≥ (0 : ℝ), ∀ m x, |deriv (logMeshWindow m) x| ≤ C := by
  have hC : Continuous (deriv (logMeshWindow 0)) :=
    (logMeshWindow_smooth 0).continuous_deriv (by simp)
  obtain ⟨C, hBound⟩ := hC.norm.bddAbove_range_of_hasCompactSupport
    logMeshWindow_zero_compactSupport.deriv.norm
  refine ⟨max 0 C, le_max_left _ _, fun m x => ?_⟩
  have hBase : HasDerivAt (logMeshWindow 0) (deriv (logMeshWindow 0) (x - (m : ℝ) / 2))
      (x - (m : ℝ) / 2) := ((logMeshWindow_smooth 0).differentiable (by simp) _).hasDerivAt
  have hLine : HasDerivAt (fun y : ℝ => y - (m : ℝ) / 2) 1 x := (hasDerivAt_id x).sub_const _
  have hd : HasDerivAt (logMeshWindow m) (deriv (logMeshWindow 0) (x - (m : ℝ) / 2)) x := by
    convert hBase.comp x hLine using 1
    · exact funext (logMeshWindow_translate m)
    · ring
  rw [hd.deriv, ← Real.norm_eq_abs]
  exact (hBound (mem_range_self (x - (m : ℝ) / 2))).trans (le_max_right _ _)

/-- A retained window and its derivative vanish off the closed support
in the log coordinate. At both chart endpoints the window vanishes. -/
theorem logMeshWindow_deriv_zero {m : ℤ} {x : ℝ} (h : 3 / 8 < |x - (m : ℝ) / 2|) :
    deriv (logMeshWindow m) x = 0 := by
  have hO : IsOpen {y : ℝ | 3 / 8 < |y - (m : ℝ) / 2|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have hEq : logMeshWindow m =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hO.mem_nhds h] with y hy
    exact logMeshWindow_zero (le_of_lt hy)
  rw [hEq.deriv_eq, deriv_const]

/-- Exact unwrapped coordinate expression for the retained windows.
The bound on the radius holds throughout the closed log support. -/
theorem nativeRadialMeshWindow_unwrap (s : ScalarModel.BH.Schedule) (j : ℕ)
    (i : Fin (nativeRadialMeshWindows s j).count) :
    ∃ m : ℤ, (nativeRadialMeshWindows s j).left i = (m : ℝ) / 2 - 1 ∧
      (∀ u (v : Space3), ‖v‖ = 1 →
        (nativeRadialMeshWindows s j).window i (radialMeshRadius u • v) = logMeshWindow m u) ∧
      ∀ u, |u - (m : ℝ) / 2| ≤ 3 / 8 → radialMeshRadius u ≤ 2 * s.band j := by
  let m := (retainedIndex s j i).val
  refine ⟨m, rfl, ?_, ?_⟩
  · intro u v hv
    have hp : 0 < radialMeshRadius u := Real.exp_pos _
    have hn : ‖radialMeshRadius u • v‖ = radialMeshRadius u := by
      rw [norm_smul, Real.norm_of_nonneg hp.le, hv, mul_one]
    have h0 : radialMeshRadius u • v ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hp)
    change momentumMeshWindow m (radialMeshRadius u • v) = _
    rw [momentumMeshWindow, ite_eq_right h0, hn, radialMeshLog_radius]
  · intro u hu
    have hm := (retainedIndex s j i).property
    have hmU : (m : ℝ) ≤ 2 * (radialMeshLog (s.band j) + 3 / 8) :=
      Int.le_floor.mp (Finset.mem_Icc.mp hm).2
    have hLog : u ≤ radialMeshLog (s.band j) + 1 := by
      linarith [(abs_le.mp hu).2]
    have hBand : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
    have h2 : radialMeshRadius (radialMeshLog (s.band j) + 1) = 2 * s.band j := by
      rw [radialMeshRadius, mul_add, mul_one, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        ← radialMeshRadius, radialMeshRadius_log hBand, mul_comm]
    exact (radialMeshRadius_mono.monotone hLog).trans_eq h2

/-- The upper radius of the actual log support. -/
def logMeshWindowRadius (m : ℤ) : ℝ := radialMeshRadius ((m : ℝ) / 2 + 3 / 8)

theorem logMeshWindowRadius_pos (m : ℤ) : 0 < logMeshWindowRadius m :=
  radialMeshRadius_pos _

theorem radialMeshRadius_le_windowRadius {m : ℤ} {u : ℝ}
    (hu : |u - (m : ℝ) / 2| ≤ 3 / 8) : radialMeshRadius u ≤ logMeshWindowRadius m :=
  radialMeshRadius_mono.monotone (by linarith [(abs_le.mp hu).2])

def nativeRadialMeshWindowRadius (s : ScalarModel.BH.Schedule) (j : ℕ)
    (i : Fin (nativeRadialMeshWindows s j).count) : ℝ :=
  logMeshWindowRadius (retainedIndex s j i).val

private theorem logMeshWindowRadius_succ_sq (m : ℤ) :
    logMeshWindowRadius (m + 1) ^ 2 = 2 * logMeshWindowRadius m ^ 2 := by
  unfold logMeshWindowRadius radialMeshRadius
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  push_cast
  rw [show (2 : ℝ) * (Real.log 2 * (((m : ℝ) + 1) / 2 + 3 / 8)) =
    Real.log 2 + 2 * (Real.log 2 * ((m : ℝ) / 2 + 3 / 8)) by ring,
    Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem sum_logMeshWindowRadius_sq_Ico (a : ℤ) (n : ℕ) :
    ∑ m ∈ Finset.Ico a (a + n), logMeshWindowRadius m ^ 2 =
      logMeshWindowRadius (a + n)^2 - logMeshWindowRadius a ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : a ≤ a + (n : ℤ) := by omega
    rw [Nat.cast_succ, ← add_assoc, ← Finset.sum_Ico_add_eq_sum_Ico_add_one hn,
      ih, logMeshWindowRadius_succ_sq]
    ring

private theorem sum_logMeshWindowRadius_sq_Icc_le (a b : ℤ) :
    ∑ m ∈ Finset.Icc a b, logMeshWindowRadius m ^ 2 ≤ 2 * logMeshWindowRadius b ^ 2 := by
  by_cases h : a ≤ b
  · have hEq : Finset.Icc a b = Finset.Ico a (b + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hn : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
    have ht := sum_logMeshWindowRadius_sq_Ico a (b + 1 - a).toNat
    rw [hn, show a + (b + 1 - a) = b + 1 by omega, logMeshWindowRadius_succ_sq] at ht
    rw [hEq, ht]
    exact sub_le_self _ (sq_nonneg _)
  · rw [Finset.Icc_eq_empty h, Finset.sum_empty]
    positivity

/-- Squared local upper radii have a uniform sum even when the infrared
edge brings arbitrarily many windows into the retained list. -/
theorem nativeRadialMeshWindowRadius_sum_sq (s : ScalarModel.BH.Schedule) (j : ℕ) :
    (∑ i, nativeRadialMeshWindowRadius s j i ^ 2) ≤ 8 * s.band j ^ 2 := by
  let b := s.band j
  let top : ℤ := ⌊2 * (radialMeshLog b + 3 / 8)⌋
  have hb : 0 < b := (s.slow s.band (by simp)).2.2 j
  have htop : (top : ℝ) ≤ 2 * (radialMeshLog b + 3 / 8) := Int.floor_le _
  have hTopR : logMeshWindowRadius top ≤ 2 * b := by
    have he : radialMeshRadius (radialMeshLog b + 1) = 2 * b := by
      rw [radialMeshRadius, mul_add, mul_one, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        ← radialMeshRadius, radialMeshRadius_log hb, mul_comm]
    exact (radialMeshRadius_mono.monotone (by linarith)).trans_eq he
  change (∑ i, logMeshWindowRadius (retainedIndex s j i).val ^ 2) ≤ _
  rw [retainedIndex_sum s j (fun m => logMeshWindowRadius m ^ 2)]
  refine (sum_logMeshWindowRadius_sq_Icc_le _ top).trans ?_
  have h := pow_le_pow_left₀ (logMeshWindowRadius_pos top).le hTopR 2
  nlinarith only [h]

end QG.Scalar.Geometry
