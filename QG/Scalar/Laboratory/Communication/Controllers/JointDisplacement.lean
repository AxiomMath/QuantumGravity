import QG.Scalar.Laboratory.Communication.Controllers.JointInsertion
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberDrift

/-! Integer joint graph propagation with polynomial prices for the
linear insertions. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition QG.Spectral PlanePrice
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private reached_joint_displaced_power_one reached_joint_step from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberDrift

variable {H : Hilbert}

theorem joint_displacement_power {h : ℝ} (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight 1) g) →
      Amplitude (weightAmp (fun k => h * ‖k‖ + 1) g) →
      Amplitude (weightAmp (fun k => h * ‖k‖ + 1) (weightAmp (labelWeight 1) g)) →
      ∀ B ≥ (0 : ℝ),
        (∀ j < m, Amplitude (weightAmp (jointLabelWeight (j + 1))
          (Complex.I • weightAmp (fun k => h * ‖k‖ + 1) g)) ∧
          normAmp (weightAmp (jointLabelWeight (j + 1))
            (Complex.I • weightAmp (fun k => h * ‖k‖ + 1) g)) ≤ B) →
        ∀ {v z : H.E}, Graph ((S.jointEnergy h 1).power m) v z →
          (S.jointEnergy h 1).graphBound m (S.displacement g v)
            ((3 + C * B + |(pairAmp g (weightAmp (fun k => h * ‖k‖ + 1) g)).re|) ^ m * ‖z‖) := by
  let E := S.jointEnergy h 1
  have hE := S.joint_nonnegative hh zero_le_one
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, fun {g} _ _ _ _ B _ _ {v z} hz => ?_⟩
    have heq : v = z := (powerZero E v z).mp (by simpa only [Nat.cast_zero] using hz)
    refine ⟨S.displacement g v, ?_, ?_⟩
    · simpa only [Nat.cast_zero] using (powerZero E _ _).mpr rfl
    · simp [heq]
  | succ m ih =>
    obtain ⟨C₀, hC₀, hInd⟩ := ih
    obtain ⟨C₁, hC₁, hLinear⟩ := ordinary_linear_joint_insertion S hh m
    refine ⟨C₀ + C₁, by positivity, fun {g} hg hg₁ hω hω₁ B hB hw {v z} hz => ?_⟩
    let f := Complex.I • weightAmp (fun k => h * ‖k‖ + 1) g
    let a := (pairAmp g (weightAmp (fun k => h * ‖k‖ + 1) g)).re
    have hf : Amplitude f := amplitude_smul Complex.I hω
    obtain ⟨X, hX⟩ := ordinaryStone_exists S hf
    have hPrice := hw m (Nat.lt_succ_self m)
    obtain ⟨l, hl, hlPrice⟩ := hLinear hf hPrice.1 hX hz
    have hz' : Graph (E.power ((m : ℝ) + 1)) v z := by
      simpa only [Nat.cast_succ] using hz
    obtain ⟨e, we, he, hwe, heN⟩ := reached_joint_step hE m hz'
    have hv : E.graphBound m v ‖z‖ := powerMono hE (by linarith) hz'
    obtain ⟨u, hu, _⟩ := powerMono hE
      (by linarith only [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ (m : ℝ) + 1) hz'
    have hlPrice' : E.graphBound m l (C₁ * B * ‖z‖) :=
      bound_enlarge hlPrice (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPrice.2 hC₁.le) (norm_nonneg _))
    have ha : E.graphBound m (a • v) (|a| * ‖z‖) := by
      simpa only [Complex.coe_smul, Complex.norm_real, Real.norm_eq_abs] using
        bound_smul (a : ℂ) hv
    let y := e + l + a • v + v
    have hy : E.graphBound m y ((3 + C₁ * B + |a|) * ‖z‖) := by
      rw [show (3 + C₁ * B + |a|) * ‖z‖ = 2 * ‖z‖ + C₁ * B * ‖z‖ + |a| * ‖z‖ + ‖z‖ by ring]
      exact bound_add (bound_add (bound_add ⟨we, hwe, heN⟩ hlPrice') ha) hv
    have hFirst : Graph (E.power 1) (S.displacement g v) (S.displacement g y) :=
      reached_joint_displaced_power_one hh hg hg₁ hω hω₁ hX hu he hl
    obtain ⟨q, hq, hqN⟩ := hy
    obtain ⟨q', hq', hq'N⟩ := hInd hg hg₁ hω hω₁ B hB
      (fun j hj => hw j (hj.trans (Nat.lt_succ_self m))) hq
    refine ⟨q', ?_, ?_⟩
    · have hp := (powerProduct hE hFirst m q').mp hq'
      rw [add_comm (1 : ℝ)] at hp
      simpa only [Nat.cast_succ] using hp
    · let K := 3 + (C₀ + C₁) * B + |a|
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hK₀ : 3 + C₀ * B + |a| ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC₁.le hB]
      have hK₁ : 3 + C₁ * B + |a| ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC₀.le hB]
      calc
        ‖q'‖ ≤ (3 + C₀ * B + |a|) ^ m * ‖q‖ := hq'N
        _ ≤ K ^ m * (K * ‖z‖) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hK₀ _) (hqN.trans ?_)
            (norm_nonneg _) (pow_nonneg hK _)
          exact mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _)
        _ = K ^ (m + 1) * ‖z‖ := by rw [pow_succ, mul_assoc]

end QG.Scalar.Measurements.Laboratory
