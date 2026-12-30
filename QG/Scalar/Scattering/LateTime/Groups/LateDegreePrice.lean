import QG.Scalar.Scattering.LateTime.Groups.LateLiftPrice
import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryLift
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialBandRate

/-! Degree decay of the actual ordinary form, with the factorial
occupation coefficient and all spectator spins. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass

open private lowerClock_coefficient_nonneg from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum
open private lowerClock_ordinary_exp_bound from QG.Scalar.Scattering.LowerClock.LowerClockGatedOrdinarySum

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {a b : ℕ} {B : ℝ}

theorem LateOrdinaryPrice.lifted {Y : ℝ} (d : Data) (ϑ : Cutoff) (n M : ℕ)
    (hd : 5 ≤ 2+a+(2+b)) (h : LateOrdinaryPrice p A a b (gateActiveCap c B n) Y)
    (u v : x.H.E) :
    let U := LowerClock.cut x B M u
    let V := LowerClock.cut x B M v
    ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d 0))
      (block d A c 0 (2+a) (2+b))) n U V‖ ≤
        RadialForms.coefficient (2+a) (2+b) n * (Fintype.card (Spins n) : ℝ) * Y *
          (occupationRadialBound ϑ * ‖U‖ * ‖V‖ / 2) := by
  intro U V
  obtain ⟨H,hH⟩ := late_ordinary_lift d n hd h
  refine (H.lifted_le ϑ (w := width d 0) (width_bounds d 0) M u v).trans ?_
  have hc := lowerClock_coefficient_nonneg (2+a) (2+b) n
  apply mul_le_mul_of_nonneg_right _ (by positivity [occupationRadialBound_nonneg ϑ])
  unfold lateSpinCost
  rw [Complex.norm_real,Real.norm_of_nonneg hc]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hH
    (mul_nonneg hc (Nat.cast_nonneg (Fintype.card (Spins n)))))

theorem late_degree_price (d : Data) (ϑ : Cutoff) (n M k : ℕ) (hrows : LateOrdinaryRows p A)
    (hd : 5 ≤ 2+a+(2+b)) (hk : k ≤ 2+a+(2+b)-3) (hB : 0 < B)
    (hsmall : c.vertex * B ≤ 1) (u v : x.H.E) :
    let U := LowerClock.cut x B M u
    let V := LowerClock.cut x B M v
    ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d 0))
      (block d A c 0 (2+a) (2+b))) n U V‖ ≤
      Real.exp (-((2+a : ℕ) : ℝ)) * Real.exp (-((2+b : ℕ) : ℝ)) *
        ((2:ℝ)^n * (Fintype.card (Spins n) : ℝ)) *
        ((c.vertex^k * occupationRadialBound ϑ / 2) * B^k * ‖U‖ * ‖V‖) := by
  intro U V
  let r := 2+a
  let s := 2+b
  let D := gateActiveCap c B n
  have hD := (gateActiveCap_pos (c := c) hB n).le
  have hVtx := (vertex_pos c).le
  have hD' : c.vertex * D ≤ c.vertex * B := mul_le_mul_of_nonneg_left (gateActiveCap_le n) hVtx
  have hm := hrows a b hd D hD (hD'.trans hsmall)
  refine (hm.lifted d ϑ n M hd u v).trans ?_
  have hp : (c.vertex * D)^(r+s-3) ≤ (c.vertex*B)^k :=
    (pow_le_pow_of_le_one (mul_nonneg hVtx hD) (hD'.trans hsmall) hk).trans
      (pow_le_pow_left₀ (mul_nonneg hVtx hD) hD' _)
  let Z := Real.exp (-((r+s : ℕ) : ℝ)^3)
  have hZ : RadialForms.coefficient r s n * Z ≤
      Real.exp (-(r:ℝ)) * Real.exp (-(s:ℝ)) * (2:ℝ)^n := by
    refine (mul_le_mul_of_nonneg_right (coefficient_le_exp_count r s n) (Real.exp_nonneg _)).trans ?_
    rw [pow_add, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (lowerClock_ordinary_exp_bound (r := r) (s := s)
      (by unfold r; omega) (by unfold s; omega)) (by positivity)
  let W := (Fintype.card (Spins n) : ℝ) * (occupationRadialBound ϑ * ‖U‖ * ‖V‖ / 2)
  have hW : 0 ≤ W := by dsimp only [W]; positivity [occupationRadialBound_nonneg ϑ]
  calc
    _ = (RadialForms.coefficient r s n * Z) * (c.vertex*D)^(r+s-3) * W := by
      dsimp only [W,Z,D,r,s,U,V]
      ring
    _ ≤ (Real.exp (-(r:ℝ)) * Real.exp (-(s:ℝ)) * (2:ℝ)^n) * (c.vertex * B)^k * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul hZ hp
        (pow_nonneg (mul_nonneg hVtx hD) _) (by positivity)) hW
    _ = _ := by rw [mul_pow]; dsimp only [W,r,s]; ring

end QG.Scalar.Scattering
