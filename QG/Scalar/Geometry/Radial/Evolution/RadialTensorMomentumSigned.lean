import QG.Scalar.Geometry.Radial.Evolution.RadialConjugationBudget

/-! Conjugation and a simultaneous relative energy bound for the tensor
momentum rows of a signed physical path. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

def IsRadialTensorMomentum (i : RadialEnergySlotSix) : Prop :=
  (∃ a b, i.1.2 = tt a b) ∧ i.2 = none

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private abbrev SpatialL2Real := Lp ℝ 2 (volume : Measure Space3)

private theorem tensor_momentum_weighted_rhs
    (A : Canonical.BH.Continuation g J) (t : ℝ)
    (u : RadialEnergySlotSix → Function3) (x : Space3) (i : RadialEnergySlotSix)
    (hW : ∀ c a, 0 ≤ radialPrincipalWeight A t x c a)
    (hU : ∀ j, DifferentiableAt ℝ (u j) x)
    (hH : ∀ j : RadialEnergySlotSix,
      DifferentiableAt ℝ (fun y => Real.sqrt (radialPrincipalWeight A t y j.1.2 j.2)) x) :
    let H (j : RadialEnergySlotSix) (y : Space3) :=
      Real.sqrt (radialPrincipalWeight A t y j.1.2 j.2)
    H i x * (∑ k, ∑ j, radialRawPrincipalSix A t k x i j * partialD (u j) k x) =
      (∑ k, ∑ j, radialSymmetricPrincipalSix A t k x i j *
        partialD (fun y => H j y * u j y) k x) -
      ∑ k, ∑ j, radialSymmetricPrincipalSix A t k x i j * partialD (H j) k x * u j x := by
  intro H
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show H i x * (radialRawPrincipalSix A t k x i j * partialD (u j) k x) =
      (H i x * radialRawPrincipalSix A t k x i j) * partialD (u j) k x by ring]
  rw [radial_principal_conjugation A t k x i j hW, partialD_mul (hH j) (hU j) k]
  ring

/-- Once the raw screened tensor momentum equation has been identified,
its ordered words through six satisfy the symmetrized equation and the
relative squared bound. The time and spatial weight derivatives enter
the same bound. The raw remainder can be zero on unused slots. -/
theorem radial_tensor_momentum_signed_equation
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp)
    (u Hdot R : RadialEnergySlotSix → Function3)
    (state rate : RadialEnergySlotSix → SpatialL2Real)
    {D B G m : ℝ} (hD : 0 ≤ D) (hm : 0 < m)
    (hu : ∀ j, MemLp (u j) 2 volume ∧ lpNorm (u j) 2 volume ≤ G)
    (huDiff : ∀ j, ContDiff ℝ 1 (u j))
    (hR : ∀ i, MemLp (R i) 2 volume ∧ lpNorm (R i) 2 volume ≤ B * G)
    (hNorm : m * G ^ 2 ≤ ∑ i, ‖state i‖ ^ 2)
    (hState : ∀ i, radialSymmetrizedProfileSix A t w i =
      fun x => Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2) * u i x)
    (hTime : ∀ j, AEStronglyMeasurable (Hdot j) volume ∧ ∀ x, ‖Hdot j x‖ ≤ D)
    (hMargin : ∀ c a x, 0 ≤ radialPrincipalWeight A t x c a)
    (hWeight : ∀ j : RadialEnergySlotSix,
      let H := fun x => Real.sqrt (radialPrincipalWeight A t x j.1.2 j.2)
      ContDiff ℝ 1 H ∧ (∀ x, ‖H x‖ ≤ D) ∧ ∀ k x, ‖partialD H k x‖ ≤ D)
    (hPrincipal : ∀ k i j, Continuous (fun x => radialSymmetricPrincipalSix A t k x i j) ∧
      ∀ x, ‖radialSymmetricPrincipalSix A t k x i j‖ ≤ D)
    (hRate : ∀ i, IsRadialTensorMomentum i → ⇑(rate i) =ᵐ[volume] fun x =>
      Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2) *
        (R i x + ∑ k, ∑ j, radialRawPrincipalSix A t k x i j * partialD (u j) k x) +
      Hdot i x * u i x) :
    let L := (Fintype.card RadialEnergySlotSix : ℝ) *
      (D * B + D + (Fintype.card Axis : ℝ) * (Fintype.card RadialEnergySlotSix : ℝ) * D ^ 2) ^ 2 / m
    ∃ remainder : RadialEnergySlotSix → SpatialL2Real,
      (∀ i, IsRadialTensorMomentum i → ⇑(rate i) =ᵐ[volume] fun x =>
        remainder i x + ∑ k, ∑ j, radialSymmetricPrincipalSix A t k x i j *
          partialD (radialSymmetrizedProfileSix A t w j) k x) ∧
      (∑ i, ‖remainder i‖ ^ 2) ≤ L * ∑ j, ‖state j‖ ^ 2 := by
  intro L
  obtain ⟨h, hSum⟩ :=
    radial_conjugated_remainder_budget A t u R Hdot hD hu hR hTime hWeight hPrincipal
  let Q (i : RadialEnergySlotSix) (x : Space3) :=
    Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2) * R i x + Hdot i x * u i x -
      ∑ k, ∑ j, radialSymmetricPrincipalSix A t k x i j *
        partialD (fun y => Real.sqrt (radialPrincipalWeight A t y j.1.2 j.2)) k x * u j x
  let F (i : RadialEnergySlotSix) := (h i).toLp (Q i)
  refine ⟨F, ?_, hSum.trans ?_⟩
  · intro i hi
    filter_upwards [hRate i hi, (h i).coeFn_toLp] with x hr hq
    change F i x = Q i x at hq
    rw [hr, hq]
    simp only [Q, hState]
    have he := tensor_momentum_weighted_rhs A t u x i (fun c a => hMargin c a x)
      (fun j => (huDiff j).differentiable one_ne_zero x)
      (fun j => ((hWeight j).1).differentiable one_ne_zero x)
    dsimp only at he
    rw [mul_add, he]
    ring
  · have hRelative : G ^ 2 ≤ (∑ j, ‖state j‖ ^ 2) / m := by
      apply (le_div_iff₀ hm).2
      simpa only [mul_comm (G ^ 2)] using hNorm
    change _ ≤ L * ∑ j, ‖state j‖ ^ 2
    let C : ℝ := (Fintype.card RadialEnergySlotSix : ℝ) *
      (D * B + D + (Fintype.card Axis : ℝ) * (Fintype.card RadialEnergySlotSix : ℝ) * D ^ 2) ^ 2
    calc
      _ ≤ C * ((∑ j, ‖state j‖ ^ 2) / m) := mul_le_mul_of_nonneg_left hRelative (show 0 ≤ C from mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      _ = L * ∑ j, ‖state j‖ ^ 2 := by dsimp only [L, C]; ring

end QG.Scalar.Geometry.Dirichlet
