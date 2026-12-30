import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingBand
import QG.Scalar.Scattering.LowerClock.LowerClockGatedOrdinarySum
import QG.Scalar.Scattering.LowerClock.LowerGainOrdinary

/-! The quadratic ordinary gain survives the Gaussian spectator sum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel Fields Canonical ActiveBands LogMass

variable {c : Constants} {x : Realized c}

open private lowerClock_ordinary_exp_bound
  from QG.Scalar.Scattering.LowerClock.LowerClockGatedOrdinarySum

open private rareReturn_summable_gaussian_fraction rareReturn_band_sum_uniform
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingBand

private theorem lowerGain_gaussian_gate_power {ρ B : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 2)
    (hB : 0 < B) (n : ℕ) :
    (gateActiveCap c B n)^2 ≤
      (c.mass ^ ρ * Real.exp (-ρ * ((n : ℝ)+2)^2)) * B ^ (2-ρ) := by
  let D := gateActiveCap c B n
  have hD := (gateActiveCap_pos (c := c) hB n).le
  calc
    D^2 = D^ρ * D^(2-ρ) := by
      rw [← Real.rpow_add (gateActiveCap_pos hB n), add_sub_cancel, Real.rpow_two]
    _ ≤ (c.mass * Real.exp (-((n : ℝ)+2)^2))^ρ * B^(2-ρ) :=
      mul_le_mul (Real.rpow_le_rpow hD (min_le_right _ _) hρ)
        (Real.rpow_le_rpow hD (min_le_left _ _) (sub_nonneg.mpr hρ₁))
        (Real.rpow_nonneg hD _) (Real.rpow_nonneg (mul_nonneg (planck_pos c).le (Real.exp_pos _).le) _)
    _ = _ := by
      rw [Real.mul_rpow (planck_pos c).le (Real.exp_pos _).le,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      ring_nf

/-- The ordinary width-one band has a lab-energy price of `B^(2-ρ)` uniform in the occupation cutoff. -/
theorem lowerGain_ordinaryBand_uniform (p : Packets x) (d : Data) (A : CollisionData)
    (hrows : LowerGainOrdinaryRows p A)
    (ϑ : Cutoff) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ C ≥ (0 : ℝ), ∀ {B : ℝ}, B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹) →
      ∀ M (u v : x.H.E),
        let U := LowerClock.cut x B M u
        let V := LowerClock.cut x B M v
        ‖LowerClock.band p A ϑ d 0 M U V‖ ≤ C * B^(2-ρ) * ‖U‖ * ‖V‖ := by
  let F (r : ℕ) := Real.exp (-(r : ℝ))
  let H (n : ℕ) := c.mass^ρ * Real.exp (-ρ * ((n : ℝ)+2)^2)
  let G (n : ℕ) := (2 : ℝ)^n * (Fintype.card (Spins n) : ℝ) * H n
  have hsumG : Summable G := by
    simpa only [G, H, mul_left_comm] using (rareReturn_summable_gaussian_fraction hρ).mul_left (c.mass^ρ)
  let C := c.vertex^2 * occupationRadialBound ϑ / 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity [vertex_pos c, occupationRadialBound_nonneg ϑ]
  let Q := (∑' r, F r) * (∑' s, F s) * ∑' n, G n
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact mul_nonneg (mul_nonneg (tsum_nonneg (fun _ => Real.exp_nonneg _))
      (tsum_nonneg (fun _ => Real.exp_nonneg _))) (tsum_nonneg fun _ => by dsimp only [G,H]; positivity [(planck_pos c).le])
  refine ⟨Q * C, mul_nonneg hQ hC, ?_⟩
  intro B hB M u v U V
  let L := C * B^(2-ρ) * ‖U‖ * ‖V‖
  have hL : 0 ≤ L := by dsimp only [L]; positivity [hB.1]
  refine (rareReturn_band_sum_uniform p d A ϑ B 0 M u v F G
    (fun _ => Real.exp_nonneg _) (fun _ => by dsimp only [G,H]; positivity [(planck_pos c).le]) Real.summable_exp_neg_nat hsumG
      hL ?_).trans_eq (by dsimp only [Q, L]; ring)
  intro r s n hr hs
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hs
  refine (lowerGain_ordinarySections_bound p A hrows ϑ a b n M hB.1 u v).2.trans ?_
  have hc := coefficient_le_exp_count (2+a) (2+b) n
  have hrw := lowerClock_ordinary_exp_bound hr hs
  have hGate := lowerGain_gaussian_gate_power (c := c) hρ.le
    (hρ₁.le.trans (by norm_num)) hB.1 n
  have hcoef := (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg (-((2+a+(2+b) : ℕ) : ℝ)^3)))
  have hc' : RadialForms.coefficient (2+a) (2+b) n * Real.exp (-((2+a+(2+b) : ℕ) : ℝ)^3) ≤
      F (2+a) * F (2+b) * (2 : ℝ)^n := by
    refine hcoef.trans ?_
    rw [pow_add, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hrw (by positivity)
  let R := C * ‖U‖ * ‖V‖
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  calc
    _ = (RadialForms.coefficient (2+a) (2+b) n * Real.exp (-((2+a+(2+b) : ℕ) : ℝ)^3)) *
          ((Fintype.card (Spins n) : ℝ) * (gateActiveCap c B n)^2) * R := by
            dsimp only [R, C, U, V]; ring
    _ ≤ (F (2+a) * F (2+b) * (2 : ℝ)^n) *
          ((Fintype.card (Spins n) : ℝ) * (H n * B^(2-ρ))) * R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hc' (mul_le_mul_of_nonneg_left hGate (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by dsimp only [F]; positivity)) hR
    _ = _ := by dsimp only [R, G, L]; ring

end QG.Scalar.Scattering
