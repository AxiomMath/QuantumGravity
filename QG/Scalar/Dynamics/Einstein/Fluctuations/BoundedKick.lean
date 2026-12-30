import QG.Scalar.Dynamics.Einstein.Fluctuations.DriftWeight
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Local weighted bounds for the cubic kick remainder. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

private def KickRemainderBounds (u : ℝ → Amp) : Prop :=
  (∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (u t) ∧ ∀ j, Amplitude (weightAmp (labelWeight j) (u t))) ∧
    ∀ j, ∃ M ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), normAmp (weightAmp (labelWeight j) (u t)) ≤ M

private theorem KickRemainderBounds.const {a : Amp}
    (ha : Amplitude a ∧ ∀ j, Amplitude (weightAmp (labelWeight j) a)) :
    KickRemainderBounds (fun _ => a) := by
  refine ⟨Eventually.of_forall (fun _ => ha), fun j => ?_⟩
  exact ⟨_, Real.sqrt_nonneg _, Eventually.of_forall (fun _ => le_rfl)⟩

private theorem KickRemainderBounds.add {u v : ℝ → Amp}
    (hu : KickRemainderBounds u) (hv : KickRemainderBounds v) :
    KickRemainderBounds (fun t => u t + v t) := by
  constructor
  · filter_upwards [hu.1, hv.1] with t hut hvt
    refine ⟨amplitude_add hut.1 hvt.1, fun j => ?_⟩
    rw [weighted_amp_add]
    exact amplitude_add (hut.2 j) (hvt.2 j)
  · intro j
    obtain ⟨M, hM, hMu⟩ := hu.2 j
    obtain ⟨N, hN, hNv⟩ := hv.2 j
    refine ⟨M + N, add_nonneg hM hN, ?_⟩
    filter_upwards [hu.1, hv.1, hMu, hNv] with t hut hvt hMt hNt
    rw [weighted_amp_add]
    exact (normAmp_add_bound (hut.2 j) (hvt.2 j)).trans (add_le_add hMt hNt)

private theorem KickRemainderBounds.sub {u v : ℝ → Amp}
    (hu : KickRemainderBounds u) (hv : KickRemainderBounds v) :
    KickRemainderBounds (fun t => u t - v t) := by
  constructor
  · filter_upwards [hu.1, hv.1] with t hut hvt
    refine ⟨amplitude_sub hut.1 hvt.1, fun j => ?_⟩
    rw [weightAmp_sub]
    exact amplitude_sub (hut.2 j) (hvt.2 j)
  · intro j
    obtain ⟨M, hM, hMu⟩ := hu.2 j
    obtain ⟨N, hN, hNv⟩ := hv.2 j
    refine ⟨M + N, add_nonneg hM hN, ?_⟩
    filter_upwards [hu.1, hv.1, hMu, hNv] with t hut hvt hMt hNt
    have hSub {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
        normAmp (a - b) ≤ normAmp a + normAmp b := by
      rw [← ampLp_norm (amplitude_sub ha hb), ampLp_sub ha hb, ← ampLp_norm ha, ← ampLp_norm hb]
      exact norm_sub_le _ _
    rw [weightAmp_sub]
    exact (hSub (hut.2 j) (hvt.2 j)).trans (add_le_add hMt hNt)

private theorem KickRemainderBounds.mul_time {u : ℝ → Amp} (hu : KickRemainderBounds u) :
    KickRemainderBounds (fun t => t • u t) := by
  constructor
  · filter_upwards [hu.1] with t hut
    refine ⟨line_valid hut.1 t, fun j => ?_⟩
    rw [weightAmp_real_smul]
    exact line_valid (hut.2 j) t
  · intro j
    obtain ⟨M, hM, hMu⟩ := hu.2 j
    have hTime : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| ≤ 1 :=
      continuous_abs.continuousAt.eventually_le_const (by norm_num)
    refine ⟨M, hM, ?_⟩
    filter_upwards [hu.1, hMu, hTime] with t hut hMt ht
    rw [weightAmp_real_smul, normAmp_real_smul _ (hut.2 j)]
    calc
      _ ≤ 1 * M := mul_le_mul ht hMt (Real.sqrt_nonneg _) zero_le_one
      _ = M := one_mul M

private theorem KickRemainderBounds.drift {c : Constants} {l : ℝ} {u : ℝ → Amp}
    (hu : KickRemainderBounds u) (A : Shear c) (hl : 0 < l) :
    KickRemainderBounds (fun t => responseLargeKickCenterLabel A hl (u t) - u t) := by
  choose K hK hDrift using kick_drift_weight A
  constructor
  · filter_upwards [hu.1] with t ht
    exact ⟨(hDrift 0 hl ht.1 (ht.2 2)).1, fun j => (hDrift j hl ht.1 (ht.2 (j+2))).2.1⟩
  · intro j
    obtain ⟨M, hM, hMu⟩ := hu.2 (j+2)
    refine ⟨K j * M^2, mul_nonneg (hK j) (sq_nonneg M), ?_⟩
    filter_upwards [hu.1, hMu] with t ht hMt
    exact ((hDrift j hl ht.1 (ht.2 (j+2))).2.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hMt 2) (hK j))

/-- The cubic remainder of the exact kick label is locally bounded in every label weight. -/
theorem bounded_kick_remainder {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l)
    {f d e : Amp} {z : ℝ → Amp}
    (hf : Amplitude f ∧ ∀ j, Amplitude (weightAmp (labelWeight j) f))
    (hd : Amplitude d ∧ ∀ j, Amplitude (weightAmp (labelWeight j) d))
    (he : Amplitude e ∧ ∀ j, Amplitude (weightAmp (labelWeight j) e))
    (hZ : ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (z t) ∧ ∀ j, Amplitude (weightAmp (labelWeight j) (z t)))
    (hB : ∀ j, ∃ M ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), normAmp (weightAmp (labelWeight j) (z t)) ≤ M) :
    let D := fun a => responseLargeKickCenterLabel A hl a - a
    let B := fun a b => D (a + b) - D a - D b
    let q := fun t => e + t • z t
    let r := fun t => z t + B f (z t) + B d (q t) + t • D (q t)
    (∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (r t) ∧ ∀ j, Amplitude (weightAmp (labelWeight j) (r t))) ∧
      ∀ j, ∃ M ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), normAmp (weightAmp (labelWeight j) (r t)) ≤ M := by
  intro D B q r
  have hz : KickRemainderBounds z := ⟨hZ, hB⟩
  have hq : KickRemainderBounds q := (KickRemainderBounds.const he).add hz.mul_time
  have hPolar {u v : ℝ → Amp} (hu : KickRemainderBounds u) (hv : KickRemainderBounds v) :
      KickRemainderBounds (fun t => B (u t) (v t)) :=
    (((hu.add hv).drift A hl).sub (hu.drift A hl)).sub (hv.drift A hl)
  have hr := ((hz.add (hPolar (KickRemainderBounds.const hf) hz)).add
    (hPolar (KickRemainderBounds.const hd) hq)).add (hq.drift A hl).mul_time
  exact hr

end QG.Scalar.Fields
