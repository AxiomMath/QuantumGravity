import QG.Scalar.Scattering.Clustering.ClusterActiveVector
import QG.Scalar.Scattering.Clustering.ClusterDiagonal
import QG.Scalar.Scattering.Clustering.ClusterPowerDense
import QG.Scalar.Scattering.Clustering.ClusterPowerGenerator
import QG.Scalar.Scattering.Clustering.ClusterSpectator

/-! The exact occupation matrix of the collision generator on coherent
powers is the product of the spectator series and the active entries.
The active vectors have no bypassing particles. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open QG.Approximation (applied)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

def clusterActiveVector (S : Sectors x.H) (p : Packets x) (A : CollisionData)
    (f : Amp) (r s : ℕ) : x.H.E :=
  Classical.epsilon fun w => ∀ v, ⟪v,w⟫_ℂ =
    lifted p (prescribedBlock A c true) r s 0 (orderedCount S r (S.expVec f)) v

theorem clusterActiveVector_spec (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (hrows : LowerOrdinaryRows p A)
    {R : ℝ} (hR : 0 ≤ R) (f : Amp) (hf : Amplitude f)
    (hSupp : ∀ q : Space3, R < ‖q‖ → f q = 0) (r s : ℕ) (v : x.H.E) :
    ⟪v,clusterActiveVector S p A f r s⟫_ℂ =
      lifted p (prescribedBlock A c true) r s 0 (orderedCount S r (S.expVec f)) v := by
  have hD := mul_nonneg (Nat.cast_nonneg r) (mul_nonneg c.quantum.le hR)
  exact Classical.epsilon_spec
    (exists_clusterActiveVector p A h.ratio_eq h.mark_radius hrows hD _
      (clusterPower_boundedEnergy S hF hf hSupp) r s) v

def clusterActiveSeries (S : Sectors x.H) (p : Packets x) (A : CollisionData)
    (t : x.H.E) (f : Amp) : PowerSeries (PowerSeries ℂ) :=
  PowerSeries.mk fun r => PowerSeries.mk fun s =>
    ⟪orderedCount S s t, clusterActiveVector S p A f r s⟫_ℂ

/-- Exact factorization, including the spectator factorials, at all
input and output occupations. The test amplitude is unrestricted. -/
theorem cluster_generator_series (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true) (hrows : LowerOrdinaryRows p A)
    {R : ℝ} (hR : 0 ≤ R) {f t : Amp} (hf : Amplitude f)
    (hSupp : ∀ q : Space3, R < ‖q‖ → f q = 0) (ht : Amplitude t) :
    clusterSeries S (S.expVec t)
      (fun r => applied x.K.operator (orderedCount S r (S.expVec f))) =
    clusterSeries S (S.expVec t) (fun r => orderedCount S r (S.expVec f)) *
      clusterActiveSeries S p A (S.expVec t) f := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro b
  rw [clusterSeries_coeff, clusterDiagonal_mul, cluster_generator_power_entry S hF g a b _ _
    (clusterPower_boundedEnergy S hF hf hSupp)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have he := cluster_lifted_coherent S hF p (prescribedBlock A c true) hf ht (a-j) (b-j) j
  rw [Nat.sub_add_cancel (show j ≤ a by omega), Nat.sub_add_cancel (show j ≤ b by omega)] at he
  rw [he, mul_comm, clusterActiveSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    clusterActiveVector_spec S hF h hrows hR f hf hSupp]

end QG.Scalar.Scattering
