import QG.Scalar.Scattering.Clustering.ClusterActiveSeries
import QG.Scalar.Scattering.Clustering.ClusterPowerSum

/-! Cancellation of every assignment internal to one of the factors.
The two degrees of a spectator coincide, so the same diagonal series
multiplies the full generator and each term in the product rule. -/

noncomputable section
open Function
open scoped Classical InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields
open QG.Approximation (applied)
open private config_total from QG.Boson.Removal.Extension
open private clusterCoherent_amplitude_sum from QG.Scalar.Scattering.Clustering.ClusterCoherentProduct
open private clusterDiagonal_prod clusterDiagonal_vac clusterDiagonal_entire from
  QG.Scalar.Scattering.Clustering.ClusterDiagonal
open private exists_clusterApplied_bound from QG.Scalar.Scattering.Clustering.ClusterDefect

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem clusterSeries_tangent_term (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hrows : LowerOrdinaryRows p A)
    {k : ℕ} (f : Fin k → Amp) (hf : ∀ i, Amplitude (f i)) {D : ℝ} (hD : 0 ≤ D)
    (hSupp : ∀ i q, D < ‖q‖ → f i q = 0) (u : realFrameSpace) (i : Fin k) :
    let t := S.expVec (configuration u)
    let P := fun j a => orderedCount S a (S.expVec (f j))
    clusterSeries S t (fun N => ∑ a ∈ Finset.piAntidiag Finset.univ N,
      clusterProduct x (update (fun j => P j (a j)) i (applied x.K.operator (P i (a i))))) =
    clusterSeries S t (fun n => orderedCount S n (S.expVec (∑ j, f j))) *
      clusterActiveSeries S p A t (f i) := by
  intro t P
  let V := update P i (fun a => applied x.K.operator (P i a))
  have hV (j : Fin k) (a : ℕ) : CountEntire S (V j a) := by
    by_cases hj : j = i
    · subst j
      obtain ⟨_, _, hk⟩ := exists_clusterApplied_bound S hF h g hr
        (mul_nonneg (Nat.cast_nonneg a) (mul_nonneg c.quantum.le hD)) (B := 1) le_rfl
      rw [show V i = _ from update_self ..]
      exact (hk _ (clusterPower_boundedEnergy S hF (hf i) (hSupp i))
        (clusterDiagonal_entire S hF _ _)).2.2.1
    · dsimp only [V]
      rw [update_of_ne hj]
      exact clusterDiagonal_entire S hF _ _
  have hv (a : Fin k → ℕ) :
      update (fun j => P j (a j)) i (applied x.K.operator (P i (a i))) = fun j => V j (a j) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [V, update_self]
    · simp only [V, update_of_ne hj]
  have ht (r s : ℕ) : orderedSplit S r s t =
      orderedPure (orderedCount S r t) (orderedCount S s t) := orderedSplit_exp S r s u
  have ht₀ := clusterDiagonal_vac S u
  let C (j : Fin k) := clusterSeries S t (P j)
  let B := clusterActiveSeries S p A t (f i)
  have hUpdate : (fun j => clusterSeries S t (V j)) = update C i (C i * B) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [V, update_self]
      exact cluster_generator_series S hF h g hrows hD (hf i) (hSupp i) (config_valid u)
    · simp only [V, update_of_ne hj, C]
  have he (j : Fin k) := countEntire_expVec S (hf j)
  have hprod : clusterProduct x (fun j => S.expVec (f j)) = S.expVec (∑ j, f j) :=
    bosonProduct_unique S hF (clusterProduct_spec S hF ho he) (bosonProduct_expVec S hF ho f hf)
  have hd := clusterDiagonal_prod S hF ho t ht ht₀ _ he
  rw [hprod] at hd
  simp_rw [hv]
  rw [clusterSeries_prod S hF ho t ht ht₀ V hV, hd]
  change (∏ j, clusterSeries S t (V j)) = (∏ j, C j) * B
  rw [hUpdate, Finset.prod_update_of_mem (Finset.mem_univ i),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) C]
  exact mul_right_comm _ _ _

/-- At fixed total input and output degrees the collision derivation
defect is obtained by adding spectators to the mixed active vectors. -/
theorem clusterPower_cancellation (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hrows : LowerOrdinaryRows p A)
    {k : ℕ} (f : Fin k → Amp) (hf : ∀ i, Amplitude (f i)) {D : ℝ} (hD : 0 ≤ D)
    (hSupp : ∀ i q, D < ‖q‖ → f i q = 0) (N n : ℕ) :
    let P := fun (a : Fin k → ℕ) i => orderedCount S (a i) (S.expVec (f i))
    let K := applied x.K.operator
    let F := ∑ i, f i
    let L := clusterActiveVector S p A
    orderedCount S n (∑ a ∈ Finset.piAntidiag Finset.univ N,
      (K (clusterProduct x (P a)) - clusterTangent x (P a) (fun i => K (P a i)))) =
    ∑ j ∈ Finset.range (min N n + 1), (orderedSplit S j (n-j)).adjoint
      (orderedPure (orderedCount S j (S.expVec F)) (L F (N-j) (n-j) -
        ∑ i, L (f i) (N-j) (n-j))) := by
  intro P K F L
  have hAmp : Amplitude F := clusterCoherent_amplitude_sum hf Finset.univ
  have hFSupp (q : Space3) (hq : D < ‖q‖) : F q = 0 := by
    simp only [F, Finset.sum_apply, hSupp _ _ hq, Finset.sum_const_zero]
  apply eqByTotal (config_total S)
  intro u
  let t := S.expVec (configuration u)
  let C := clusterSeries S t (fun j => orderedCount S j (S.expVec F))
  let B := clusterActiveSeries S p A t
  let T (i : Fin k) (r : ℕ) := ∑ a ∈ Finset.piAntidiag Finset.univ r,
    clusterProduct x (update (P a) i (K (P a i)))
  have hMain : clusterSeries S t (fun a => K (orderedCount S a (S.expVec F))) = C * B F :=
    cluster_generator_series S hF h g hrows hD hAmp hFSupp (config_valid u)
  have hT (i : Fin k) : clusterSeries S t (T i) = C * B (f i) :=
    clusterSeries_tangent_term S hF ho h g hr hrows f hf hD hSupp u i
  have he : clusterSeries S t (fun a => K (orderedCount S a (S.expVec F))) -
      ∑ i, clusterSeries S t (T i) = C * (B F - ∑ i, B (f i)) := by
    simp only [hMain, hT, mul_sub, Finset.mul_sum]
  have hc := congrArg (fun s => PowerSeries.coeff n (PowerSeries.coeff N s)) he
  dsimp only [C] at hc
  rw [clusterDiagonal_mul] at hc
  simp only [map_sub, map_sum, clusterSeries_coeff, B, clusterActiveSeries,
    PowerSeries.coeff_mk] at hc
  rw [Finset.sum_sub_distrib]
  have hSum : (∑ a ∈ Finset.piAntidiag Finset.univ N, K (clusterProduct x (P a))) =
      K (orderedCount S N (S.expVec F)) := clusterPower_applied_sum S hF ho g f hf hD hSupp N
  rw [hSum, ← orderedCount_adjoint S n, ContinuousLinearMap.adjoint_inner_right,
    inner_sub_right]
  simp only [clusterTangent]
  rw [Finset.sum_comm]
  simp only [inner_sum, ContinuousLinearMap.adjoint_inner_right, orderedSplit_exp,
    orderedPure_inner, inner_sub_right]
  simp only [T, inner_sum] at hc
  exact hc

end QG.Scalar.Scattering
