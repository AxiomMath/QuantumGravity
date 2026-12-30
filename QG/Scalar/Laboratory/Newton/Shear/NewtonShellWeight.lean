import QG.Boson.LabelBounds
import QG.Scalar.Fields.Operators.Infrared
import QG.Scalar.Geometry.Flow.ScaleLimit
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-! Dyadic summation of a ball estimate in the physical amplitude norm. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private pointMul pointMul_one pointMul_apply_bound from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private def shellRadius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private def shellBand (n : ℕ) : Set Space3 :=
  ball (0 : Space3) (shellRadius n) \ ball (0 : Space3) (shellRadius (n + 1))

private theorem shellRadius_antitone : Antitone shellRadius :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem shellRadius_pos (n : ℕ) : 0 < shellRadius n := by
  unfold shellRadius
  positivity

private theorem shellBand_index {k : Space3} (hk : k ≠ 0) (h₁ : k ∈ ball (0 : Space3) 1) :
    ∃! n, k ∈ shellBand n := by
  have hp : Tendsto shellRadius atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have hEx : ∃ n, shellRadius (n + 1) ≤ ‖k‖ := by
    obtain ⟨n, hn⟩ := (hp.eventually_lt_const (norm_pos_iff.mpr hk)).exists
    exact ⟨n, (shellRadius_antitone (Nat.le_succ n)).trans hn.le⟩
  have hMin : k ∈ shellBand (Nat.find hEx) := by
    refine ⟨mem_ball_zero_iff.mpr ?_, fun h => (not_lt_of_ge (Nat.find_spec hEx))
      (mem_ball_zero_iff.mp h)⟩
    cases hn : Nat.find hEx with
    | zero => simpa [shellRadius] using mem_ball_zero_iff.mp h₁
    | succ j =>
      exact lt_of_not_ge (Nat.find_min hEx (show j < Nat.find hEx by omega))
  have hDisjoint {n m : ℕ} (hnm : n < m) (hn : k ∈ shellBand n) (hm : k ∈ shellBand m) :
      False :=
    hn.2 (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hm.1).trans_le
      (shellRadius_antitone (Nat.succ_le_of_lt hnm))))
  refine ⟨Nat.find hEx, hMin, fun j hj => ?_⟩
  rcases lt_trichotomy j (Nat.find hEx) with h | h | h
  · exact (hDisjoint h hj hMin).elim
  · exact h
  · exact (hDisjoint h hMin hj).elim

private theorem indicator_pointMul (s : Set Space3) (w : Space3 → ℂ) (g : Amp) :
    pointMul (s.indicator w) g = s.indicator (pointMul w g) := by
  funext k
  by_cases hk : k ∈ s <;> simp [pointMul, hk]

private theorem bounded_piece {g : Amp} (hg : Amplitude g)
    {s : Set Space3} (hs : MeasurableSet s) {w : Space3 → ℂ} (hw : Measurable w)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ k ∈ s, ‖w k‖ ≤ C) :
    Amplitude (s.indicator (pointMul w g)) ∧
      normAmp (s.indicator (pointMul w g)) ≤ C * normAmp g := by
  rw [← indicator_pointMul]
  apply pointMul_apply_bound hg (hw.indicator hs)
  intro k
  by_cases hk : k ∈ s
  · simpa only [indicator_of_mem hk] using h k hk
  · simpa only [indicator_of_notMem hk, norm_zero] using hC

private theorem shell_cost (n : ℕ) (B : ℝ) :
    shellRadius (n + 1) ^ (-5 / 16 : ℝ) * (B * Real.sqrt (shellRadius n)) =
      ((1 / 2 : ℝ) ^ (-5 / 16 : ℝ) * B) * ((1 / 2 : ℝ) ^ (3 / 16 : ℝ)) ^ n := by
  have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
  rw [shellRadius, pow_succ, Real.mul_rpow hp.le (by norm_num), Real.sqrt_eq_rpow, shellRadius]
  calc
    _ = ((1 / 2 : ℝ) ^ (-5 / 16 : ℝ) * B) *
        (((1 / 2 : ℝ) ^ n) ^ (-5 / 16 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hp, show (-5 / 16 : ℝ) + 1 / 2 = 3 / 16 by norm_num,
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm (n : ℝ),
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- The square-root bound on low-frequency ball norms controls a negative
power of frequency in the full physical amplitude norm. -/
theorem newton_shell_weight :
    ∃ C > (0 : ℝ), ∀ {B : ℝ}, 0 ≤ B → ∀ {g : Amp}, X 2 g → xNorm 2 g ≤ B →
      (∀ u ∈ Ioc (0 : ℝ) 1, normAmp ((ball (0 : Space3) u).indicator g) ≤ B * Real.sqrt u) →
      Amplitude (weightAmp (fun k => ‖k‖ ^ (-5 / 16 : ℝ)) g) ∧
        normAmp (weightAmp (fun k => ‖k‖ ^ (-5 / 16 : ℝ)) g) ≤ C * B := by
  classical
  let d : ℝ := (1 / 2 : ℝ) ^ (-5 / 16 : ℝ)
  let q : ℝ := (1 / 2 : ℝ) ^ (3 / 16 : ℝ)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1 + d * (1 - q)⁻¹, by positivity [show 0 < 1 - q by linarith], ?_⟩
  intro B hB g hg hNorm hBall
  have hBase : Amplitude g ∧ normAmp g ≤ B :=
    let h := QG.Scalar.Geometry.Dirichlet.amplitude_norm_of_order hg
    ⟨h.1, h.2.trans hNorm⟩
  let w (k : Space3) : ℂ := (‖k‖ ^ (-5 / 16 : ℝ) : ℝ)
  let f := pointMul w g
  have hw : Measurable w := by unfold w; fun_prop
  let low := (ball (0 : Space3) 1).indicator f
  let high := (ball (0 : Space3) 1)ᶜ.indicator f
  have hHigh : Amplitude high ∧ normAmp high ≤ B := by
    obtain ⟨hA, hL⟩ := bounded_piece hBase.1 measurableSet_ball.compl hw zero_le_one
      (fun k hk => by
        have hK : 1 ≤ ‖k‖ := le_of_not_gt fun h => hk (mem_ball_zero_iff.mpr h)
        simpa only [w, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg k) _)]
          using Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num : (-5 / 16 : ℝ) ≤ 0))
    exact ⟨hA, hL.trans (by simpa only [one_mul] using hBase.2)⟩
  let part (n : ℕ) := (shellBand n).indicator f
  have hPart (n : ℕ) : Amplitude (part n) ∧ normAmp (part n) ≤ (d * B) * q ^ n := by
    let gₙ := (ball (0 : Space3) (shellRadius n)).indicator g
    have hG : Amplitude gₙ := by
      have h := (bounded_piece hBase.1 (s := ball (0 : Space3) (shellRadius n))
        measurableSet_ball (w := fun _ => 1) measurable_const zero_le_one
        (fun _ _ => norm_one.le)).1
      simpa only [pointMul_one] using h
    have hBound (k : Space3) (hk : k ∈ shellBand n) : ‖w k‖ ≤ shellRadius (n + 1) ^ (-5 / 16 : ℝ) := by
      have hk' : shellRadius (n + 1) ≤ ‖k‖ := le_of_not_gt fun h => hk.2 (mem_ball_zero_iff.mpr h)
      simpa only [w, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg k) _)]
        using Real.rpow_le_rpow_of_nonpos (shellRadius_pos (n + 1)) hk' (by norm_num : (-5 / 16 : ℝ) ≤ 0)
    have hEq : (shellBand n).indicator (pointMul w gₙ) = part n := by
      funext k
      by_cases hk : k ∈ shellBand n
      · simp [part, f, pointMul, gₙ, hk, hk.1]
      · simp [part, hk]
    obtain ⟨hA, hN⟩ := bounded_piece hG (s := shellBand n) (measurableSet_ball.diff measurableSet_ball) hw
      (Real.rpow_nonneg (shellRadius_pos _).le _) hBound
    rw [hEq] at hA hN
    refine ⟨hA, hN.trans ?_⟩
    have hR : shellRadius n ∈ Ioc (0 : ℝ) 1 :=
      ⟨shellRadius_pos n, (shellRadius_antitone (Nat.zero_le n)).trans_eq (by simp [shellRadius])⟩
    exact (mul_le_mul_of_nonneg_left (hBall _ hR) (Real.rpow_nonneg (shellRadius_pos _).le _)).trans_eq
      (shell_cost n B)
  let p (n : ℕ) := ampLp (part n)
  have hLp (n : ℕ) : ‖p n‖ ≤ (d * B) * q ^ n := by
    dsimp only [p]
    rw [ampLp_norm (hPart n).1]
    exact (hPart n).2
  have hGeo : Summable (fun n : ℕ => (d * B) * q ^ n) :=
    (summable_geometric_of_lt_one hq₀ hq₁).mul_left _
  have hSum : Summable (fun n => ‖p n‖) := hGeo.of_nonneg_of_le (fun _ => norm_nonneg _) hLp
  let P : RealFrameAmbient := ∑' n, p n
  have hRep : frameRep P =ᵐ[volume] low := by
    filter_upwards [Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hSum),
      ae_all_iff.mpr (fun n => frameRep_ampLp (hPart n).1),
      (volume : Measure Space3).ae_ne (0 : Space3)] with k hk hp hk₀
    have hPack (n : ℕ) : p n k = packFrame (part n) k :=
      PiLp.ext fun i => congrFun (hp n) i
    have he : P k = packFrame low k := by
      rw [show P k = ∑' n, p n k from hk]
      by_cases hK : k ∈ ball (0 : Space3) 1
      · obtain ⟨n, hn, hUnique⟩ := shellBand_index hk₀ hK
        rw [tsum_eq_single n (fun j hj => by
          rw [hPack]
          have hnot : k ∉ shellBand j := fun hh => hj (hUnique j hh)
          simp [packFrame, part, hnot]), hPack]
        simp [packFrame, part, low, hn, hK]
      · have hZero (n : ℕ) : p n k = 0 := by
          rw [hPack]
          have hnot : k ∉ shellBand n := fun hn => hK (mem_ball_zero_iff.mpr
            ((mem_ball_zero_iff.mp hn.1).trans_le ((shellRadius_antitone (Nat.zero_le n)).trans_eq
              (by simp [shellRadius]))))
          simp [packFrame, part, hnot]
        simp [hZero, packFrame, low, hK]
    exact congrArg WithLp.ofLp he
  have hLow : Amplitude low := by
    refine ⟨fun i => ?_, ?_⟩
    · have hProj := (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp P
      exact hProj.ae_eq (hRep.fun_comp fun z : Fibre => z i)
    · filter_upwards [hBase.1.2] with k hk
      by_cases hK : k ∈ ball (0 : Space3) 1
      · simpa only [low, indicator_of_mem hK, f, pointMul] using screen_smul (w k) hk
      · simpa only [low, indicator_of_notMem hK] using screen_zero k
  have hLowNorm : normAmp low ≤ (d * B) * (1 - q)⁻¹ := by
    rw [← ampLp_norm hLow, frameRep_ext ((frameRep_ampLp hLow).trans hRep.symm)]
    refine (norm_tsum_le_tsum_norm hSum).trans ((hSum.tsum_le_tsum hLp hGeo).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
  have hSplit : f = high + low := by
    funext k
    by_cases hk : k ∈ ball (0 : Space3) 1 <;> simp [high, low, hk]
  change Amplitude f ∧ normAmp f ≤ _
  rw [hSplit]
  refine ⟨amplitude_add hHigh.1 hLow, ?_⟩
  rw [← ampLp_norm (amplitude_add hHigh.1 hLow), ampLp_add hHigh.1 hLow]
  calc
    _ ≤ ‖ampLp high‖ + ‖ampLp low‖ := norm_add_le _ _
    _ = normAmp high + normAmp low := by rw [ampLp_norm hHigh.1, ampLp_norm hLow]
    _ ≤ B + (d * B) * (1 - q)⁻¹ := add_le_add hHigh.2 hLowNorm
    _ = _ := by ring

end QG.Scalar.Laboratory
