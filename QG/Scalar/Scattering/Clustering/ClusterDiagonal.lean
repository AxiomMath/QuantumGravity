import QG.Scalar.Scattering.Clustering.ClusterSeries
import QG.Scalar.Scattering.Clustering.ClusterSlices

/-! In a coherent product every unchanged particle contributes one
input and one output degree. The corresponding series is diagonal. -/

noncomputable section
open scoped InnerProductSpace Classical
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields
open private clusterSeries_occupation clusterSeries_occupation_prod clusterSeries_coeff_prod_univ
  from QG.Scalar.Scattering.Clustering.ClusterSeries
open private config_total from QG.Boson.Removal.Extension
open private clusterSlices_countEntire clusterSlices_finiteCount_iff
  from QG.Scalar.Scattering.Clustering.ClusterSlices

variable {H : Hilbert} {c : Constants} {x : Realized c}

private theorem clusterDiagonal_pair (S : Sectors H) (t u : H.E) (a : ℕ) :
    ⟪orderedCount S a t, orderedCount S a u⟫_ℂ = ⟪orderedCount S a t, u⟫_ℂ := by
  calc
    _ = ⟪orderedCount S a t, (orderedCount S a).adjoint u⟫_ℂ := by rw [orderedCount_adjoint]
    _ = _ := by rw [ContinuousLinearMap.adjoint_inner_right, orderedCount_count, ite_eq_left rfl]

private theorem clusterDiagonal_coeff (S : Sectors H) (t u : H.E) (a : ℕ) :
    PowerSeries.coeff a (clusterSeries S t (fun j => orderedCount S j u)) =
      PowerSeries.monomial a ⟪orderedCount S a t, u⟫_ℂ := by
  apply PowerSeries.ext
  intro b
  rw [clusterSeries_coeff, PowerSeries.coeff_monomial]
  by_cases h : b = a
  · subst b
    rw [ite_eq_left rfl, clusterDiagonal_pair]
  · rw [ite_eq_right h, orderedCount_orthogonal S h]

/-- Multiplication by the spectator series adds the same occupation
on both sides of the active matrix. -/
theorem clusterDiagonal_mul (S : Sectors H) (t u : H.E)
    (P : PowerSeries (PowerSeries ℂ)) (a b : ℕ) :
    PowerSeries.coeff b (PowerSeries.coeff a
      (clusterSeries S t (fun j => orderedCount S j u) * P)) =
    ∑ j ∈ Finset.range (min a b + 1),
      ⟪orderedCount S j t, orderedCount S j u⟫_ℂ *
        PowerSeries.coeff (b-j) (PowerSeries.coeff (a-j) P) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  have hsub : Finset.range (min a b + 1) ⊆ Finset.range (a+1) :=
    Finset.range_mono (by omega)
  symm
  refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)), clusterSeries_coeff]
    intro i _ hij
    rw [clusterSeries_coeff, orderedCount_orthogonal S hij, zero_mul]
  · intro j hj hj'
    have h₁ := Finset.mem_range.mp hj
    have h₂ := mt Finset.mem_range.mpr hj'
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [clusterSeries_coeff, orderedCount_orthogonal S (show i ≠ j by omega), zero_mul]

private theorem clusterDiagonal_prod (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (t : x.H.E)
    (ht : ∀ r s, orderedSplit S r s t =
      orderedPure (orderedCount S r t) (orderedCount S s t))
    (ht₀ : ⟪orderedCount S 0 t, S.vac⟫_ℂ = 1)
    {k : ℕ} (u : Fin k → x.H.E) (hu : ∀ i, CountEntire S (u i)) :
    clusterSeries S t (fun j => orderedCount S j (clusterProduct x u)) =
      ∏ i, clusterSeries S t (fun j => orderedCount S j (u i)) := by
  apply PowerSeries.ext
  intro a
  rw [clusterDiagonal_coeff, clusterSeries_coeff_prod_univ]
  have he := congrArg (PowerSeries.coeff (R := ℂ) a)
    (clusterSeries_occupation_prod S hF ho t ht ht₀ u hu)
  simp only [clusterSeries_coeff_prod_univ, clusterSeries_occupation, PowerSeries.coeff_mk] at he
  rw [he, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [clusterDiagonal_coeff, PowerSeries.prod_monomial, (Finset.mem_piAntidiag.mp hv).1]

private theorem clusterDiagonal_entire (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (u : x.H.E) (j : ℕ) : CountEntire S (orderedCount S j u) := by
  apply clusterSlices_countEntire S hF (N := j)
  apply (clusterSlices_finiteCount_iff S hF _ _).mpr
  intro i hi
  rw [orderedCount_count, ite_eq_right hi.ne']

private theorem clusterDiagonal_vac (S : Sectors H) (h : realFrameSpace) :
    ⟪orderedCount S 0 (S.expVec (configuration h)), S.vac⟫_ℂ = 1 := by
  change ⟪orderedPower S 0 h, S.vac⟫_ℂ = _
  rw [orderedPower_zero, inner_self_eq_norm_sq_to_K, S.vac_norm]
  simp

/-- Sum over all input occupations with a fixed total before taking the
generator. This gives the corresponding occupation of the full product. -/
theorem clusterProduct_diagonal (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) {k : ℕ} (u : Fin k → x.H.E)
    (hu : ∀ i, CountEntire S (u i)) (a : ℕ) :
    ∑ v ∈ Finset.piAntidiag Finset.univ a,
      clusterProduct x (fun i => orderedCount S (v i) (u i)) =
        orderedCount S a (clusterProduct x u) := by
  let w := ∑ v ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) a,
    clusterProduct x (fun i => orderedCount S (v i) (u i))
  let z := orderedCount S a (clusterProduct x u)
  have hpart (b : ℕ) : orderedCount S b w = orderedCount S b z := by
    apply eqByTotal (config_total S)
    intro h
    let t := S.expVec (configuration h)
    have ht := orderedSplit_exp S
    have hp := clusterSeries_prod S hF ho t (fun r s => ht r s h) (clusterDiagonal_vac S h)
      (fun i j => orderedCount S j (u i)) (fun i => clusterDiagonal_entire S hF (u i))
    rw [← clusterDiagonal_prod S hF ho t (fun r s => ht r s h) (clusterDiagonal_vac S h) u hu] at hp
    have he := congrArg (fun p => PowerSeries.coeff b (PowerSeries.coeff a p)) hp
    simp only [clusterSeries_coeff] at he
    rw [← orderedCount_adjoint S b, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
    exact he
  exact ((wickVertexDyadic_numberSector_sum S w).congr_fun
    (fun b => (hpart b).symm)).unique (wickVertexDyadic_numberSector_sum S z)

end QG.Scalar.Scattering
