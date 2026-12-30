import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSummation
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationWeightedRings

/-! Finite physical dyadic sums with two open anchor-ring inputs. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open scoped BigOperators

set_option autoImplicit false

private theorem orbit_anchor_mass_mul_sum {L : ℝ} (hL : 0 < L)
    (D : Finset ℕ) (j : ℕ → ℕ) {v w : Amp} (hv : Amplitude v) (hw : Amplitude w) :
    (∑ d ∈ D, orbitAnchorMass (j d) (dilate (L / (2 : ℝ)^d) v) *
      orbitAnchorMass (j d) (dilate (L / (2 : ℝ)^d) w)) ≤ 25 * normAmp v * normAmp w := by
  let a (d : ℕ) := orbitAnchorMass (j d) (dilate (L / (2 : ℝ)^d) v)
  let b (d : ℕ) := orbitAnchorMass (j d) (dilate (L / (2 : ℝ)^d) w)
  have hRoot {s n : ℝ} (hn : 0 ≤ n) (hs : s ≤ 25 * n ^ 2) : Real.sqrt s ≤ 5 * n :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hs.trans_eq (by ring)⟩
  have ha : Real.sqrt (∑ d ∈ D, a d ^ 2) ≤ 5 * normAmp v :=
    hRoot (Real.sqrt_nonneg _) (orbit_anchor_mass_overlap L hL D j hv)
  have hb : Real.sqrt (∑ d ∈ D, b d ^ 2) ≤ 5 * normAmp w :=
    hRoot (Real.sqrt_nonneg _) (orbit_anchor_mass_overlap L hL D j hw)
  calc
    _ ≤ Real.sqrt (∑ d ∈ D, a d ^ 2) * Real.sqrt (∑ d ∈ D, b d ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt D a b
    _ ≤ (5 * normAmp v) * (5 * normAmp w) :=
      mul_le_mul ha hb (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- Bounded overlap in both anchor slots and the scaled third-ring
estimate control the sum uniformly in the stages and finite schedule. -/
theorem orbit_ring_physical_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ (D : Finset ℕ) (j : ℕ → ℕ)
      {v w x : Amp}, Amplitude v → Amplitude w → X 2 x →
      (∑ d ∈ D, let B := L / (2 : ℝ)^d
        Real.sqrt B * (orbitAnchorMass (j d) (dilate B v) *
          orbitAnchorMass (j d) (dilate B w) * orbitThirdMass (j d) (dilate B x))) ≤
        C * normAmp v * normAmp w * xNorm 2 x := by
  obtain ⟨C, hC, hThird⟩ := orbit_third_mass_scaled
  refine ⟨25 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro L hL D j v w x hv hw hx
  let B (d : ℕ) := L / (2 : ℝ)^d
  let a (d : ℕ) := orbitAnchorMass (j d) (dilate (B d) v)
  let b (d : ℕ) := orbitAnchorMass (j d) (dilate (B d) w)
  let u (d : ℕ) := orbitThirdMass (j d) (dilate (B d) x)
  have hB (d : ℕ) : 0 < B d := by dsimp [B]; positivity
  have hX : 0 ≤ xNorm 2 x := Real.sqrt_nonneg _
  change (∑ d ∈ D, Real.sqrt (B d) * (a d * b d * u d)) ≤ _
  calc
    _ ≤ ∑ d ∈ D, (C * xNorm 2 x) * (a d * b d) := by
      refine Finset.sum_le_sum fun d _ => ?_
      have hAnchor : 0 ≤ a d * b d :=
        mul_nonneg (orbit_anchor_mass_nonneg _ _) (orbit_anchor_mass_nonneg _ _)
      calc
        _ = (Real.sqrt (B d) * u d) * (a d * b d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hThird (j d) (hB d) hx) hAnchor
    _ = (C * xNorm 2 x) * ∑ d ∈ D, a d * b d := by rw [Finset.mul_sum]
    _ ≤ (C * xNorm 2 x) * (25 * normAmp v * normAmp w) :=
      mul_le_mul_of_nonneg_left (orbit_anchor_mass_mul_sum hL D j hv hw) (mul_nonneg hC hX)
    _ = _ := by ring

/-- The energy multiplier on the first anchor slot transfers the order-k
physical weight to the other anchor slot before summation. -/
theorem orbit_ring_physical_weighted_sum (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ (D : Finset ℕ) (j : ℕ → ℕ)
      {v w x : Amp}, Amplitude v → X k w → X 2 x → ∀ (m : ℕ → Space3 → ℝ),
      (∀ d ∈ D, Amplitude (weightAmp (m d) (dilate (L / (2 : ℝ)^d) v))) →
      (∀ d ∈ D, ∀ p, |m d p| ≤ ‖p‖ * bracket ((L / (2 : ℝ)^d) • p)^k) →
      (∑ d ∈ D, let B := L / (2 : ℝ)^d
        Real.sqrt B * (orbitAnchorMass (j d) (weightAmp (m d) (dilate B v)) *
          orbitAnchorMass (j d) (dilate B w) * orbitThirdMass (j d) (dilate B x))) ≤
        C * normAmp v * xNorm k w * xNorm 2 x := by
  obtain ⟨C, hC, hSum⟩ := orbit_ring_physical_sum
  let K := (2 : ℝ) * (2 : ℝ)^k
  let Q := (17 : ℝ)^k
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨K * Q * C, mul_nonneg (mul_nonneg hK hQ) hC, ?_⟩
  intro L hL D j v w x hv hw hx m hmValid hm
  let B (d : ℕ) := L / (2 : ℝ)^d
  let a (d : ℕ) := orbitAnchorMass (j d) (dilate (B d) v)
  let b (d : ℕ) := orbitAnchorMass (j d) (dilate (B d) w)
  let bw (d : ℕ) := orbitAnchorMass (j d) (dilate (B d) (xWeight k w))
  let u (d : ℕ) := orbitThirdMass (j d) (dilate (B d) x)
  let aw (d : ℕ) := orbitAnchorMass (j d) (weightAmp (m d) (dilate (B d) v))
  have hB (d : ℕ) : 0 < B d := by dsimp [B]; positivity
  change (∑ d ∈ D, Real.sqrt (B d) * (aw d * b d * u d)) ≤ _
  calc
    _ ≤ ∑ d ∈ D, (K * Q) * (Real.sqrt (B d) * (a d * bw d * u d)) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hvBound : aw d ≤ (K * (1 + B d)^k) * a d :=
        (orbit_weighted_ring_multiplier k (j d) (hB d)
          (dilate_valid (hB d) hv) (hmValid d hd) (hm d hd)).1
      have hwBound : (1 + B d)^k * b d ≤ Q * bw d :=
        orbit_anchor_mass_xweight k (j d) (hB d) hw
      have hb : 0 ≤ b d := orbit_anchor_mass_nonneg _ _
      have hu : 0 ≤ u d := orbit_third_mass_nonneg _ _
      have ha : 0 ≤ a d := orbit_anchor_mass_nonneg _ _
      calc
        _ ≤ Real.sqrt (B d) * (((K * (1 + B d)^k) * a d) * b d * u d) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvBound hb) hu)
            (Real.sqrt_nonneg _)
        _ = (Real.sqrt (B d) * (K * a d * u d)) * ((1 + B d)^k * b d) := by ring
        _ ≤ (Real.sqrt (B d) * (K * a d * u d)) * (Q * bw d) :=
          mul_le_mul_of_nonneg_left hwBound (by positivity)
        _ = _ := by ring
    _ = (K * Q) * ∑ d ∈ D, Real.sqrt (B d) * (a d * bw d * u d) := by rw [Finset.mul_sum]
    _ ≤ (K * Q) * (C * normAmp v * normAmp (xWeight k w) * xNorm 2 x) :=
      mul_le_mul_of_nonneg_left (hSum hL D j hv hw hx) (mul_nonneg hK hQ)
    _ = _ := by unfold xNorm; ring

end QG.Scalar.Dynamics.Einstein
