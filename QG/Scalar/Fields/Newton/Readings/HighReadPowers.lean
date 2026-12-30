import QG.Scalar.Fields.Newton.Readings.HighReadCoordinate
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicStone
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadRestriction

/-! Common one-order prices for the additive and Stone parts of a reading. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Laboratory (newton_lower_label)
open private additive_linear_budget from QG.Scalar.Integration.Propagation.RegisteredAdditivePower
open private high_read_ball_of_powers from QG.Scalar.Fields.Newton.Readings.HighReadCoordinate
open private stone_graph_unique from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadUnique

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- Up to the fixed graph cutoff, one constant bounds the weighted
Stone label and both readings on the free ball and the joint unit ball. -/
theorem high_read_powers (c : Constants) (b : ℕ) {K Hf : ℝ} (hK : 0 ≤ K) (hHf : 0 ≤ Hf) :
    let S := completedSectors
    let Jc := S.jointEnergy c.hbar 1
    let E := (S.fock c.hbar).energy
    ∃ P ≥ (1 : ℝ), ∀ {w : Space3 → ℝ} (hw : Measurable w),
      (∀ k, |w k| ≤ K * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight (b+2)) f) ≤ Hf →
      ∀ (A B : Module.End ℂ (movingEnergyCore Jc)),
      (∀ v, ScalarModel.Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v.val (A v).val) →
      (∀ m, movingCoreBound A m (m+1) K) →
      BroadLine c (Complex.I • weightAmp w f) B →
      (∀ p ≤ b+1, normAmp (weightAmp (labelWeight p) (Complex.I • weightAmp w f)) ≤ P) ∧
      ∀ m < b, ∀ G : Spectrum completedHilbert, ∀ R : ℝ, (G = E ∧ 1 ≤ R) ∨ (G = Jc ∧ R = 1) →
      ∀ {D : ℝ} (v : movingEnergyCore Jc), HighBall G (m+1) R D v.val →
        HighBall G m R (P * Real.sqrt R * D) (B v).val ∧
        HighBall G m R (P * (Real.sqrt R)^2 * D) (A v).val := by
  intro S Jc E
  choose F hF hFree using fun m : ℕ => high_read_coordinate S c m
  obtain ⟨Q, hQ, hJointStone⟩ := newton_joint_stone S c
  let Fsum := ∑ i ∈ Finset.range b, F i
  let Qsum := ∑ i ∈ Finset.range b, Q i
  let W := K * c.hbar * Hf
  have hFsum : 0 ≤ Fsum := Finset.sum_nonneg fun i _ => zero_le_one.trans (hF i)
  have hQsum : 0 ≤ Qsum := Finset.sum_nonneg fun i _ => hQ i
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg hK c.quantum.le) hHf
  let P := 1 + Fsum * K * Hf + 2 * K + 2 * Qsum * W + W
  have hP : 1 ≤ P := by
    dsimp only [P]
    linarith only [mul_nonneg (mul_nonneg hFsum hK) hHf, hK, mul_nonneg hQsum hW, hW]
  have hPF : Fsum * K * Hf ≤ P := by
    dsimp only [P]
    linarith only [hK, mul_nonneg hQsum hW, hW]
  have hPK : 2 * K ≤ P := by
    dsimp only [P]
    linarith only [mul_nonneg (mul_nonneg hFsum hK) hHf, mul_nonneg hQsum hW, hW]
  have hPQ : 2 * Qsum * W ≤ P := by
    dsimp only [P]
    linarith only [mul_nonneg (mul_nonneg hFsum hK) hHf, hK, hW]
  have hPW : W ≤ P := by
    dsimp only [P]
    linarith only [mul_nonneg (mul_nonneg hFsum hK) hHf, hK, mul_nonneg hQsum hW]
  have hFle (i : ℕ) (hi : i < b) : F i ≤ Fsum :=
    Finset.single_le_sum (fun j _ => zero_le_one.trans (hF j)) (Finset.mem_range.mpr hi)
  have hQle (i : ℕ) (hi : i < b) : Q i ≤ Qsum :=
    Finset.single_le_sum (fun j _ => hQ j) (Finset.mem_range.mpr hi)
  refine ⟨P, hP, ?_⟩
  intro w hw hWeight f hf hfW hfN A B hAGraph hABound hLine
  let g := Complex.I • weightAmp w f
  have hgN (p : ℕ) (hp : p ≤ b+1) : normAmp (weightAmp (labelWeight p) g) ≤ W :=
    ((additive_linear_budget hw hK hWeight hf (Nat.succ_le_succ hp) (hfW (b+2))).2).trans
      (mul_le_mul_of_nonneg_left hfN (mul_nonneg hK c.quantum.le))
  refine ⟨fun p hp => (hgN p hp).trans hPW, ?_⟩
  obtain ⟨Y, hY, hBGraph⟩ := hLine.action
  obtain ⟨X, T, hX, hTGraph, hTBound⟩ := hJointStone hLine.amplitude hLine.weighted
  have hEq : B = T :=
    LinearMap.ext fun v => Subtype.ext (stone_graph_unique hY hX (hBGraph v) (hTGraph v))
  have hJointBound (i : ℕ) (hi : i < b) : movingCoreBound B i (i+1) (P/2) := by
    rw [hEq]
    apply movingCoreBound_mono _ (hTBound i)
    have hCost := mul_le_mul (hQle i hi) (hgN (i+1) (by omega)) (Real.sqrt_nonneg _) hQsum
    linarith only [hCost, hPQ]
  intro m hm G R hG D v hBall
  have hD : 0 ≤ D := (norm_nonneg v.val).trans hBall.norm
  rcases hG with ⟨rfl, hR⟩ | ⟨rfl, rfl⟩
  · have hR₀ := zero_le_one.trans hR
    have hFil : normAmp (weightAmp (labelWeight (m+2)) f) ≤ Hf :=
      ((newton_lower_label (Nat.add_le_add_right hm.le 2) hf (hfW (b+2))).2).trans hfN
    have hPrice : F m * K * normAmp (weightAmp (labelWeight (m+2)) f) ≤ P :=
      (mul_le_mul (mul_le_mul_of_nonneg_right (hFle m hm) hK) hFil
        (Real.sqrt_nonneg _) (mul_nonneg hFsum hK)).trans hPF
    obtain ⟨hB, hA, _⟩ := hFree m hK hw hWeight hf hfW hY (L := R) hR le_rfl
      (hBGraph v) (hAGraph v) hBall
    refine ⟨hB.mono hR₀ ?_, hA.mono hR₀ ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice (Real.sqrt_nonneg _)) hD
    · rw [Real.sq_sqrt hR₀]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPK hR₀) hD
  · have hJoint (U : Module.End ℂ (movingEnergyCore Jc))
        (hU : ∀ i ≤ m, movingCoreBound U i (i+1) (P/2)) :
        HighBall Jc m 1 (P * D) (U v).val := by
      apply high_read_ball_of_powers zero_le_one
      intro i hi
      obtain ⟨x, hx, hxN⟩ := hBall.graph (i+1) (Nat.succ_le_succ hi)
      have hvN : ‖movingCorePower Jc (i+1) v‖ ≤ 2 * D := by
        simpa only [graphUnique hx (movingCorePower_graph Jc (i+1) v), one_pow, mul_one] using hxN
      refine ⟨movingCorePower Jc i (U v), movingCorePower_graph Jc i (U v), (hU i hi v).trans ?_⟩
      exact (mul_le_mul_of_nonneg_left hvN (by positivity)).trans_eq (by rw [one_pow, mul_one]; ring)
    have hB := hJoint B (fun i hi => hJointBound i (hi.trans_lt hm))
    have hA := hJoint A (fun i _ => movingCoreBound_mono (by linarith only [hPK]) (hABound i))
    simpa only [Real.sqrt_one, one_pow, mul_one] using And.intro hB hA

end QG.Scalar.Fields
