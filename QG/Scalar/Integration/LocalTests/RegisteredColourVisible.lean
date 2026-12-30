import QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
import QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff
import QG.Scalar.Scattering.RadialRegistration

/-! Finite visible-colour sums on the count cutoff domains. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private outerVisibleCarrierObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private disjointProjections_sum norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

local notation "D" => outerVisibleCarrierProjection completedSectors

/-- The common visible operators at input count `n`, summed over `I`. -/
def visibleSum (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (I : Finset ℕ) (n : ℕ) : Op completedHilbert :=
  ∑ j ∈ I, D c visible j stage * K n j * D c visible j stage

private theorem visibleProjection_star (c : Constants) (visible j : ℕ) (stage : ℕ → ℕ) :
    IsStarProjection (D c visible j stage) := by
  let A := (outerVisibleCarrierObservable c visible j stage).spectral completedSectors
  have h : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton _
  exact ⟨(A.inter _ _ h h).symm.trans (congrArg A.P (Set.inter_self _)), A.symm _ h⟩

private theorem visibleProjection_finiteCount (c : Constants) (visible j : ℕ) (stage : ℕ → ℕ)
    {n : ℕ} {v : completedHilbert.E} (hv : finiteCount (base c) n v) :
    finiteCount (base c) n (D c visible j stage v) := by
  let A := outerVisibleCarrierObservable c visible j stage
  apply (finiteCount_iff (x := base c) n _).mpr
  intro m hm
  have hz := (finiteCount_iff (x := base c) n v).mp hv m hm
  change completedSectors.wave m v =ᵐ[volume] 0 at hz
  change completedSectors.wave m (D c visible j stage v) =ᵐ[volume] 0
  filter_upwards [A.spectral_event completedSectors {1} (measurableSet_singleton 1) m v, hz]
    with k hk hzero
  change completedSectors.wave m v k = (0 : Spins m → ℂ) at hzero
  change completedSectors.wave m ((A.spectral completedSectors).P {1} v) k =
    (0 : Spins m → ℂ)
  rw [hk, hzero, ite_self]

/-- The visible sum raises the count cutoff by at most one and inherits the
local norm bound with the same constant. -/
theorem visibleSum_count_bound (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (I : Finset ℕ) (n : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ j ∈ I, ∀ v : completedHilbert.E, finiteCount (base c) n v →
      finiteCount (base c) (n + 1) (K n j v) ∧ ‖K n j v‖ ≤ C * ‖v‖)
    {v : completedHilbert.E} (hv : finiteCount (base c) n v) :
    finiteCount (base c) (n + 1) (visibleSum c visible stage K I n v) ∧
      ‖visibleSum c visible stage K I n v‖ ≤ C * ‖v‖ := by
  let P (j : ℕ) := D c visible j stage
  let w (j : ℕ) := K n j (P j v)
  have hLocal (j : ℕ) (hj : j ∈ I) :=
    hK j hj (P j v) (visibleProjection_finiteCount c visible j stage hv)
  have hSum : visibleSum c visible stage K I n v = ∑ j ∈ I, P j (w j) := by
    simp only [visibleSum, sum_apply, mul_apply_eq_comp, P, w]
  rw [hSum]
  refine ⟨?_, ?_⟩
  · let N : Op completedHilbert := (base c).F.number.P (Set.Iic ((n + 1 : ℕ) : ℝ))
    change N (∑ j ∈ I, P j (w j)) = _
    rw [map_sum N]
    exact Finset.sum_congr rfl fun j hj =>
      visibleProjection_finiteCount c visible j stage (hLocal j hj).1
  · have hP (j : ℕ) : IsStarProjection (P j) := visibleProjection_star c visible j stage
    have hApart : Pairwise fun i j => P i * P j = 0 := fun _ _ hij =>
      outerVisibleCarrierProjection_orthogonal completedSectors c visible stage hij
    have hOrth (a : ℕ → completedHilbert.E) : Pairwise fun i j => ⟪P i (a i), P j (a j)⟫_ℂ = 0 := by
      intro i j hij
      rw [← ContinuousLinearMap.adjoint_inner_right, (hP i).isSelfAdjoint.adjoint_eq]
      change ⟪a i, (P i * P j) (a j)⟫_ℂ = 0
      simp only [hApart hij, zero_apply, inner_zero_right]
    have hContract {Q : Op completedHilbert} (hQ : IsStarProjection Q) (u : completedHilbert.E) :
        ‖Q u‖ ≤ ‖u‖ := by
      exact (Q.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) (hQ.norm_le _))
    have hInputs : ∑ j ∈ I, ‖P j v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← norm_sum_sq (fun j => P j v) I (hOrth fun _ => v), ← sum_apply]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hContract (disjointProjections_sum P hP hApart I) v) 2
    apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
    rw [norm_sum_sq _ I (hOrth w)]
    calc
      _ ≤ ∑ j ∈ I, (C * ‖P j v‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ (norm_nonneg _) ((hContract (hP j) (w j)).trans (hLocal j hj).2) 2
      _ = C ^ 2 * ∑ j ∈ I, ‖P j v‖ ^ 2 := by simp only [mul_pow, Finset.mul_sum]
      _ ≤ (C * ‖v‖) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hInputs (sq_nonneg C)

/-- Cross-count symmetry of the local actions passes to the visible sum. -/
theorem visibleSum_symmetric (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (I : Finset ℕ) (n m : ℕ)
    (hK : ∀ j ∈ I, ∀ u v : completedHilbert.E,
      finiteCount (base c) n u → finiteCount (base c) m v →
        ⟪K n j u, v⟫_ℂ = ⟪u, K m j v⟫_ℂ)
    {u v : completedHilbert.E} (hu : finiteCount (base c) n u) (hv : finiteCount (base c) m v) :
    ⟪visibleSum c visible stage K I n u, v⟫_ℂ = ⟪u, visibleSum c visible stage K I m v⟫_ℂ := by
  simp only [visibleSum, sum_apply, mul_apply_eq_comp, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  let P := D c visible j stage
  have hP : P.adjoint = P := (visibleProjection_star c visible j stage).isSelfAdjoint.adjoint_eq
  change ⟪P (K n j (P u)), v⟫_ℂ = ⟪u, P (K m j (P v))⟫_ℂ
  calc
    _ = ⟪K n j (P u), P v⟫_ℂ := by
      simpa only [hP] using (P.adjoint_inner_right (K n j (P u)) v).symm
    _ = ⟪P u, K m j (P v)⟫_ℂ :=
      hK j hj (P u) (P v) (visibleProjection_finiteCount c visible j stage hu)
        (visibleProjection_finiteCount c visible j stage hv)
    _ = _ := by
      simpa only [hP] using P.adjoint_inner_left (K m j (P v)) u


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
