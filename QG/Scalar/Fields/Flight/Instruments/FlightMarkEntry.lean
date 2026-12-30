import QG.Scalar.Fields.Flight.Instruments.FlightBareMark
import QG.Scalar.Fields.Flight.Instruments.FlightMarkWord

/-! Compare an actual marked writer entry with a tested entry on the common split. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Stations QG.Scalar.Measurements.Stations
open Recognition Witness

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_mark_entry {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {l C : ℝ} {A : Slots P k} {E : Code k C₅}
    {θ : P.box} (W : Writer w S P A E θ l C) (t : ℝ)
    {K I Y : Hilbert} (R : Split W.lab.H K Y) (Q : Split x.H I Y)
    (hQ : ∀ X, Q.left.pull X = R.left.pull (W.lab.split.left.pull X))
    (r : K.E) (hr : ‖r‖ = 1)
    (X : Op x.H) (hX : ‖X‖ ≤ 1) (Z : Op Y) (G : Unitary Y Y)
    (v u : k.Message.E) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) {ε : ℝ} :
    let a := fun p => R.pair (W.lab.split.pair x.o (W.encoded p)) r
    let z := P.z θ.val
    let F := flightDataRun w z W.lab R l 0 W.U (3*W.σ)
    let B := Q.left.pull ((QG.Scalar.Laboratory.faceFlight w z l t).pull X)
    ‖F (a v) - G (a v)‖ ≤ ε → ‖F (a u) - G (a u)‖ ≤ ε →
    ‖B (G (a u)) - Z (G (a u))‖ ≤ ε →
    ‖⟪v,W.readAt t (W.lab.split.left.pull X) u⟫_ℂ -
      ⟪G (a v),Z (G (a u))⟫_ℂ‖ ≤ 3 * ε := by
  intro a z F B hFv hFu hZ
  have hExact : ⟪v,W.readAt t (W.lab.split.left.pull X) u⟫_ℂ =
      ⟪F (a v), B (F (a u))⟫_ℂ := by
    rw [← rotationInner F B (a v) (a u), rotationPull]
    change _ = ⟪a v, pullOp (flightDataRun w z W.lab R l 0 W.U (3*W.σ))
      (Q.left.pull ((QG.Scalar.Laboratory.faceFlight w z l t).pull X)) (a u)⟫_ℂ
    rw [flight_mark_word w z W.lab R Q hQ]
    dsimp only [a]
    rw [R.first, R.inner, inner_self_eq_norm_sq_to_K, hr, RCLike.ofReal_one, one_pow, mul_one]
    exact flight_bare_mark W t X v u
  have hInput (p : k.Message.E) : ‖a p‖ = ‖p‖ := by
    dsimp only [a]
    rw [pairNorm, pairNorm, QG.Cutoffs.vacuumNorm x.D, W.encoded.norm_map, hr, one_mul, mul_one]
  have hB : ‖B‖ ≤ 1 :=
    (pullNorm Q.left.toOperation _).trans
      ((pullNorm (QG.Scalar.Laboratory.faceFlight w z l t).toOperation X).trans hX)
  have hBound (p : Y.E) : ‖B p‖ ≤ ‖p‖ :=
    (B.le_opNorm p).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hB (norm_nonneg p))
  have hFUnit : ‖F (a u)‖ ≤ 1 := by
    rw [F.norm_map, hInput]
    exact hu
  have hGUnit : ‖G (a v)‖ ≤ 1 := by
    rw [G.norm_map, hInput]
    exact hv
  have hLeft : ‖⟪F (a v) - G (a v), B (F (a u))⟫_ℂ‖ ≤ ε := by
    calc
      _ ≤ ‖F (a v) - G (a v)‖ * ‖B (F (a u))‖ := norm_inner_le_norm _ _
      _ ≤ ‖F (a v) - G (a v)‖ * 1 :=
        mul_le_mul_of_nonneg_left ((hBound _).trans hFUnit) (norm_nonneg _)
      _ ≤ ε := by simpa only [mul_one] using hFv
  have hRight (p : Y.E) (hp : ‖p‖ ≤ ε) : ‖⟪G (a v), p⟫_ℂ‖ ≤ ε :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_mul hGUnit hp (norm_nonneg p) zero_le_one).trans_eq (one_mul ε))
  have hDifference :
      ⟪F (a v), B (F (a u))⟫_ℂ - ⟪G (a v), Z (G (a u))⟫_ℂ =
        (⟪F (a v) - G (a v), B (F (a u))⟫_ℂ + ⟪G (a v), B (F (a u) - G (a u))⟫_ℂ) +
          ⟪G (a v), B (G (a u)) - Z (G (a u))⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    abel
  rw [hExact, hDifference]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  calc
    _ ≤ ε + ε + ε :=
      add_le_add (add_le_add hLeft (hRight _ ((hBound _).trans hFu))) (hRight _ hZ)
    _ = 3 * ε := by ring

end QG.Scalar.Fields
