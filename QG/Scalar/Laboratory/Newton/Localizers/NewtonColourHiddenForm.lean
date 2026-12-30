import QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy

/-! Weighted hidden forms on the orthogonal visible carriers. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private colour_weight_bb from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy
open private visibleProjection_star visibleProjection_finiteCount
  from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private disjointProjections_sum norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
/-- The weighted imaginary-form bound on each visible carrier holds for its
finite visible sum with the same constant. -/
theorem newton_colour_hidden_form (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (I : Finset ℕ) (n : ℕ) {d σ M : ℝ}
    (hd : 0 < d) (hM : 0 ≤ M) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let W := E.bounded (newtonColourWeight d σ)
    let D (j : ℕ) := outerVisibleCarrierProjection completedSectors c visible j stage
    (∀ j ∈ I, ∀ u : completedHilbert.E, finiteCount (base c) n u →
      E.P (Icc (d/4) (4*d)) u = u → D j u = u →
      |(⟪W u, W (K n j u)⟫_ℂ).im| ≤ M * ‖W u‖^2) →
    ∀ v : completedHilbert.E, finiteCount (base c) n v → E.P (Icc (d/4) (4*d)) v = v →
      |(⟪W v, W (visibleSum c visible stage K I n v)⟫_ℂ).im| ≤ M * ‖W v‖^2 := by
  intro E W D hLocal v hv hEnergy
  have hStar (j : ℕ) : IsStarProjection (D j) := visibleProjection_star c visible j stage
  have hApart : Pairwise fun i j => D i * D j = 0 := fun _ _ hij =>
    outerVisibleCarrierProjection_orthogonal completedSectors c visible stage hij
  have hComm (j : ℕ) (u : completedHilbert.E) : W (D j u) = D j (W u) :=
    DFunLike.congr_fun (bounded_commutes_of_events E (D j)
      (fun _ hA => visible_energy_cut c visible j stage hA) (colour_weight_bb hd σ)).symm.eq u
  have hBand (j : ℕ) : E.P (Icc (d/4) (4*d)) (D j v) = D j v :=
    (DFunLike.congr_fun (visible_energy_cut c visible j stage measurableSet_Icc).symm.eq v).trans
      (congrArg (D j) hEnergy)
  let a (j : ℕ) := ⟪W (D j v), W (K n j (D j v))⟫_ℂ
  have hPrice (j : ℕ) (hj : j ∈ I) : |(a j).im| ≤ M * ‖W (D j v)‖^2 :=
    hLocal j hj (D j v) (visibleProjection_finiteCount c visible j stage hv)
      (hBand j) (DFunLike.congr_fun (hStar j).isIdempotentElem v)
  have hPair : ⟪W v, W (visibleSum c visible stage K I n v)⟫_ℂ = ∑ j ∈ I, a j := by
    have hSum : visibleSum c visible stage K I n v = ∑ j ∈ I, D j (K n j (D j v)) := by
      simp only [visibleSum, sum_apply, mul_apply_eq_comp, D]
    rw [hSum, map_sum W, inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ⟪W v, W (D j (K n j (D j v)))⟫_ℂ = ⟪W (D j v), W (K n j (D j v))⟫_ℂ
    rw [hComm j (K n j (D j v)), hComm j v]
    simpa only [(hStar j).isSelfAdjoint.adjoint_eq] using
      ((D j).adjoint_inner_left (W (K n j (D j v))) (W v)).symm
  have hOrth : Pairwise fun i j => ⟪D i (W v), D j (W v)⟫_ℂ = 0 := by
    intro i j hij
    rw [← ContinuousLinearMap.adjoint_inner_right, (hStar i).isSelfAdjoint.adjoint_eq]
    change ⟪W v, (D i * D j) (W v)⟫_ℂ = 0
    rw [hApart hij, zero_apply, inner_zero_right]
  have hInputs : ∑ j ∈ I, ‖W (D j v)‖ ^ 2 ≤ ‖W v‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun j _ => congrArg (fun u : completedHilbert.E => ‖u‖^2)
      (hComm j v)), ← norm_sum_sq _ I hOrth, ← sum_apply]
    have hProj := disjointProjections_sum D hStar hApart I
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact ((∑ j ∈ I, D j).le_opNorm (W v)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hProj.norm_le _))
  rw [hPair, Complex.im_sum]
  calc
    |∑ j ∈ I, (a j).im| ≤ ∑ j ∈ I, |(a j).im| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ I, M * ‖W (D j v)‖^2 := Finset.sum_le_sum hPrice
    _ = M * ∑ j ∈ I, ‖W (D j v)‖^2 := (Finset.mul_sum ..).symm
    _ ≤ M * ‖W v‖^2 := mul_le_mul_of_nonneg_left hInputs hM

end QG.Scalar.Laboratory
