import QG.Scalar.Scattering.Clustering.ClusterActiveDecay
import QG.Scalar.Scattering.Clustering.ClusterActiveMixed
import QG.Scalar.Scattering.Clustering.ClusterCancellation
import QG.Scalar.Scattering.Clustering.ClusterComparison
import QG.Scalar.Scattering.Clustering.ClusterMajorant

/-! Spacelike clustering of the signed collision group on the full
exponential domain, uniformly on every compact interval of times. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open QG.Approximation (applied)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem clusterPowerSumDecay (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hrows : LowerOrdinaryRows p A) :
    ClusterPowerSumDecay x S := by
  intro k N f hf D hD hSupp y hSep n
  let L := clusterActiveVector S p A
  let F (m : ℕ) (i : Fin k) := translateAmp (y m i) (f i)
  let d (m j : ℕ) := L (∑ i, F m i) (N-j) (n-j) - ∑ i, L (F m i) (N-j) (n-j)
  have hd (j : ℕ) : Tendsto (fun m => d m j) atTop (𝓝 0) := by
    exact clusterActive_decay S hF p A h.ratio_eq h.mark_radius hrows f hf hD hSupp y L
      (clusterActiveVector_spec S hF h hrows hD)
      (fun a b i j v u hu => clusterActive_slot_tendsto S hF p A h.ratio_eq h.mark_radius
        hrows i j v f hf hD hSupp y hSep u hu (cluster_coherent_majorant (2+a) k)) (N-j) (n-j)
  refine (clusterSpectator_tendsto S hF ho f hf y N n d (fun j _ => hd j)).congr fun m => ?_
  have hF₁ (i : Fin k) : Amplitude (F m i) := translate_valid (y m i) (hf i)
  have hF₂ (i : Fin k) (q : Space3) (hq : D < ‖q‖) : F m i q = 0 := by
    funext j
    simp only [F, translateAmp, hSupp i q hq, Pi.zero_apply, mul_zero]
  refine (clusterPower_cancellation S hF ho h g hr hrows (F m) hF₁ hD hF₂ N n).symm.trans ?_
  have hproj : x.F.number.P {(n : ℝ)} = orderedCount S n := by rw [hF]; rfl
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcore (i : Fin k) : orderedCount S (a i) (S.expVec (f i)) ∈ collisionCore x := by
    have hb := clusterPowerSpan_support S hF (N := a i) hD
      (Submodule.subset_span ⟨a i, le_rfl, f i, hf i, hSupp i, rfl⟩)
    exact ⟨_, _, hb.1, hb.2⟩
  have hc (i : Fin k) := cluster_applied_translation g (y m i) (hcore i)
  simp only [clusterDefect, hproj, ← hc, ← orderedCount_freeTranslation S hF,
    freeTranslation_expVec S hF _ (hf _), F]

/-- All terms in which two distinct translated factors participate
decay in norm. The number estimates extend this to the full product
path and its compact-time comparison with the collision group. -/
theorem cluster_collision (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hrows : LowerOrdinaryRows p A) : Cluster x := by
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = _
    rw [x.Q.vacuum]
    change x.F.o = _
    rw [hF]
    rfl
  exact cluster_of_finite_decay S hF ho h g hr
    (finiteClusterDecay_of_slices S hF ho h g hr
      (clusterSliceDecay_of_powers S hF ho h g hr
        (clusterPowerDecay_of_sum S hF ho h g hr
          (clusterPowerSumDecay S hF ho h g hr hrows))))

end QG.Scalar.Scattering
