import QG.Scalar.Integration.LocalTests.RegisteredVisibleSlices
import QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

/-! Norm control of regional Fock products along disjoint spectral slices. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Recognition
open QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Joining uniformly small visible terms to disjoint hidden spectral slices
costs at most the visible norm bound times the original hidden norm. -/
theorem join_disjoint_bound {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {ι : Type*} [Fintype ι] (A : ShellObservable ℝ) (D : ι → Set ℝ)
    (hd : ∀ i, MeasurableSet (D i)) (hp : Pairwise fun i k => Disjoint (D i) (D k))
    (v : ι → (base c).H.E) (hv : ∀ i, InRegion (base c) Vᶜ (v i))
    {w : (base c).H.E} (hw : InRegion (base c) V w)
    {ε : ℝ} (he : 0 ≤ ε) (h : ∀ i, ‖v i‖ ≤ ε) :
    ‖∑ i, join hV (hv i) (inRegion_project hw A (hd i))‖ ≤ ε * ‖w‖ := by
  let E : Spectrum (base c).H := A.spectral completedSectors
  let u (i : ι) : (base c).H.E := E.P (D i) w
  have hu (i : ι) : InRegion (base c) V (u i) := inRegion_project hw A (hd i)
  let z (i : ι) : (base c).H.E := join hV (hv i) (hu i)
  have hOrth : Pairwise fun i j => ⟪u i, u j⟫_ℂ = 0 := by
    intro i j hij
    have hEmpty : D i ∩ D j = ∅ := Set.disjoint_iff_inter_eq_empty.mp (hp hij)
    have hZero : E.P ∅ w = 0 := (lawZero E MeasurableSet.empty w).mp measure_empty
    change ⟪E.P (D i) w, E.P (D j) w⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, (E.symm (D i) (hd i)).adjoint_eq]
    change ⟪w, (E.P (D i) * E.P (D j)) w⟫_ℂ = 0
    rw [← E.inter _ _ (hd i) (hd j), hEmpty, hZero, inner_zero_right]
  have hJoinOrth : Pairwise fun i j => ⟪z i, z j⟫_ℂ = 0 := by
    intro i j hij
    dsimp only [z]
    rw [join_inner]
    rw [hOrth hij, mul_zero]
  have hMass : ∑ i, ‖u i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    let : IsFiniteMeasure (E.law w) := E.finite w
    calc
      ∑ i, ‖u i‖ ^ 2 = ∑ i, (E.law w).real (D i) :=
        Finset.sum_congr rfl (fun i _ => (E.mass w (D i) (hd i)).symm)
      _ = (E.law w).real (⋃ i, D i) := (measureReal_iUnion_fintype hp hd).symm
      _ ≤ (E.law w).real univ := measureReal_mono (subset_univ _)
      _ = ‖w‖ ^ 2 := lawMass E w
  change ‖∑ i, z i‖ ≤ ε * ‖w‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
  rw [norm_sum_sq z Finset.univ hJoinOrth]
  calc
    _ ≤ ∑ i, (ε * ‖u i‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hZ : ‖z i‖ = ‖v i‖ * ‖u i‖ :=
        join_norm hV (hv i) (hu i)
      rw [hZ]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)) 2
    _ = ε ^ 2 * ∑ i, ‖u i‖ ^ 2 := by simp only [mul_pow, Finset.mul_sum]
    _ ≤ (ε * ‖w‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hMass (sq_nonneg _)

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
