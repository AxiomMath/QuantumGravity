import QG.Scalar.Geometry.Radial.Evolution.RadialInverseEnergy
import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalWeightMargins

/-! Conjugation of the physical principal system and its correction terms. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The unprojected principal coefficients after removing the screen commutators. In the
off-diagonal row the coefficient is the weight of the input slot, as in the two blocks of
Volume IV. -/
def radialRawPrincipalSix (A : Canonical.BH.Continuation g J) (t : ℝ) (k : Axis)
    (x : Space3) (i j : RadialEnergySlotSix) : ℝ :=
  if i.1 = j.1 then
    if i.2 = j.2 then (A.a t).2.2 k x
    else if (i.2 = none ∧ j.2 = some k) ∨ (j.2 = none ∧ i.2 = some k) then
      radialPrincipalWeight A t x j.1.2 j.2
    else 0
  else 0

theorem radial_principal_conjugation (A : Canonical.BH.Continuation g J) (t : ℝ)
    (k : Axis) (x : Space3) (i j : RadialEnergySlotSix)
    (h : ∀ c a, 0 ≤ radialPrincipalWeight A t x c a) :
    Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2) * radialRawPrincipalSix A t k x i j =
      radialSymmetricPrincipalSix A t k x i j *
        Real.sqrt (radialPrincipalWeight A t x j.1.2 j.2) := by
  by_cases hblock : i.1 = j.1
  · have hc := congrArg Prod.snd hblock
    by_cases ha : i.2 = j.2
    · simp only [radialRawPrincipalSix, radialSymmetricPrincipalSix, hblock, ha, ite_true]
      exact mul_comm _ _
    · simp only [radialRawPrincipalSix, radialSymmetricPrincipalSix, hblock, ite_true, ite_eq_right ha]
      split_ifs with hp
      · rcases hp with ⟨hi, hj⟩ | ⟨hj, hi⟩
        · rw [hi, hj, Real.sqrt_mul (h _ _), mul_assoc, Real.mul_self_sqrt (h _ _)]
        · rw [hi, hj, mul_comm (radialPrincipalWeight A t x j.1.2 none)
            (radialPrincipalWeight A t x j.1.2 (some k)), Real.sqrt_mul (h _ _),
            mul_assoc, Real.mul_self_sqrt (h _ _)]
      · simp
  · simp [radialRawPrincipalSix, radialSymmetricPrincipalSix, hblock]

/-- The pointwise equation for the square-root weighted state. The
spatial coefficient correction and the temporal square-root derivative
both contribute to the lower-order force. -/
theorem radial_conjugated_equation_at (A : Canonical.BH.Continuation g J) (t : ℝ)
    (u : ℝ → RadialEnergySlotSix → Function3) (rate R : RadialEnergySlotSix → Function3)
    (Hdot : RadialEnergySlotSix → Function3) (x : Space3) (i : RadialEnergySlotSix)
    (hH : ∀ c a, 0 ≤ radialPrincipalWeight A t x c a)
    (hSpace : ∀ j, DifferentiableAt ℝ (u t j) x ∧
      DifferentiableAt ℝ (fun y => Real.sqrt (radialPrincipalWeight A t y j.1.2 j.2)) x)
    (hu : HasDerivAt (fun s => u s i x) (rate i x) t)
    (hh : HasDerivAt (fun s => Real.sqrt (radialPrincipalWeight A s x i.1.2 i.2)) (Hdot i x) t)
    (heq : rate i x = R i x + ∑ k, ∑ j,
      radialRawPrincipalSix A t k x i j * partialD (u t j) k x) :
    let H (s : ℝ) (j : RadialEnergySlotSix) (y : Space3) :=
      Real.sqrt (radialPrincipalWeight A s y j.1.2 j.2)
    let U (s : ℝ) (j : RadialEnergySlotSix) (y : Space3) := H s j y * u s j y
    let Q := H t i x * R i x + Hdot i x * u t i x - ∑ k, ∑ j,
      radialSymmetricPrincipalSix A t k x i j * partialD (H t j) k x * u t j x
    HasDerivAt (fun s => U s i x) (Q + ∑ k, ∑ j,
      radialSymmetricPrincipalSix A t k x i j * partialD (U t j) k x) t := by
  intro H U Q
  apply (hh.mul hu).congr_deriv
  have hRate : H t i x * rate i x =
      H t i x * R i x + ∑ k, ∑ j, radialSymmetricPrincipalSix A t k x i j *
        (H t j x * partialD (u t j) k x) := by
    rw [heq, mul_add, Finset.mul_sum]
    apply congrArg (H t i x * R i x + ·)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, radial_principal_conjugation A t k x i j hH, mul_assoc]
  have hSpaceSum : (∑ k, ∑ j,
      radialSymmetricPrincipalSix A t k x i j * partialD (U t j) k x) =
      (∑ k, ∑ j, radialSymmetricPrincipalSix A t k x i j * partialD (H t j) k x * u t j x) +
      (∑ k, ∑ j, radialSymmetricPrincipalSix A t k x i j *
        (H t j x * partialD (u t j) k x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change radialSymmetricPrincipalSix A t k x i j *
      partialD (fun y => H t j y * u t j y) k x = _
    rw [partialD_mul (hSpace j).2 (hSpace j).1 k]
    ring
  change Hdot i x * u t i x + H t i x * rate i x = _
  rw [hRate, hSpaceSum]
  dsimp only [Q]
  ring

end QG.Scalar.Geometry.Dirichlet
