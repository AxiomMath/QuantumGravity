import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure
import QG.Scalar.Scattering.Collision.Angular.AngularDeflectionBound

/-! The angular coordinate in the pair prescription is the rest-frame
angle of the two selected legs. Its symmetric transfer is independent of
which leg is selected on either side. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

/-- Undoing the boost of a conserving pair recovers the rest momentum of
every leg. -/
theorem rest_boostedRestPair_spatial (P : Four) (hP : ‖P.2‖ < P.1)
    (a : Angle) (j : Fin 2) :
    (rest P (nullVec (boostedRestPair P a j))).2 =
      opposite (invariantMass P) a.val j :=
  boostMomentum_flip_comp P hP _

private theorem direction_opposite (m : ℝ) (hm : 0 < m) (a : Angle) (j : Fin 2) :
    unitDirection (opposite m a.val j) = (if j = 0 then a.val else -a.val) := by
  have ha : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  fin_cases j
  · change unitDirection ((m / 2) • a.val) = _
    rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hm),
      ha, mul_one, inv_smul_smul₀ (half_pos hm).ne']
    rfl
  · change unitDirection ((-m / 2) • a.val) = (if (1 : Fin 2) = 0 then a.val else -a.val)
    have hp : |(-m / 2 : ℝ)| = m / 2 := by
      rw [abs_of_neg (by linarith)]
      ring
    have hslot : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, ite_eq_right hslot, unitDirection, norm_smul, Real.norm_eq_abs,
      hp, ha, mul_one, smul_smul]
    rw [show (m / 2)⁻¹ * (-m / 2) = -(1 : ℝ) by field_simp [hm.ne'], neg_one_smul]

/-- This formula also covers a pair with two tensor components, for which
the prescription chooses the default leading slot. -/
theorem pairCos_boostedRestPair (P : Four) (hP : ‖P.2‖ < P.1)
    (a b : Angle) (i j : Spins 2) :
    pairCos (boostedRestPair P a) (boostedRestPair P b) i j =
      ⟪(if lead i = 0 then a.val else -a.val),
        (if lead j = 0 then b.val else -b.val)⟫_ℝ := by
  unfold pairCos
  dsimp only
  rw [total_boostedRestPair P hP a, rest_boostedRestPair_spatial P hP,
    rest_boostedRestPair_spatial P hP, direction_opposite _ (invariantMass_pos_of_future P hP),
    direction_opposite _ (invariantMass_pos_of_future P hP)]

theorem abs_pairCos_boostedRestPair (P : Four) (hP : ‖P.2‖ < P.1)
    (a b : Angle) (i j : Spins 2) :
    |pairCos (boostedRestPair P a) (boostedRestPair P b) i j| =
      |⟪a.val, b.val⟫_ℝ| := by
  rw [pairCos_boostedRestPair P hP]
  split <;> split <;> simp

/-- Interchanging which leg leads changes the signed angle only. The
symmetric transfer multiplying the two-body tree is invariant. -/
theorem pairFraction_boostedRestPair (P : Four) (hP : ‖P.2‖ < P.1)
    (a b : Angle) (i j : Spins 2) :
    let r := (1 - pairCos (boostedRestPair P a) (boostedRestPair P b) i j) / 2
    r * (1-r) = pairFraction a b := by
  dsimp only
  rw [pairCos_boostedRestPair P hP]
  unfold pairFraction
  split <;> split <;> simp only [inner_neg_left, inner_neg_right, neg_neg] <;> ring

end QG.Scalar.Scattering
