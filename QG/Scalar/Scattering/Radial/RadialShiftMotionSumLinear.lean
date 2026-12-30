import QG.Scalar.Scattering.Radial.RadialShiftMotionSumPair
import QG.Boson.PowerCore.Multipliers
import QG.Scalar.Scattering.Radial.Injections

/-! Finite linear combinations on the domain of a generic hard shift. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical.HardShift
open private sample_integrable_volume from QG.Scalar.Scattering.Radial.RadialShiftMotionRotate
open private symmetricSector_zero from QG.Scalar.Scattering.Radial.Injections
open private hardShift_symmetricSector_congr hardShift_cartesian_congr
  from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private cartesian_smul_sector from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport

variable {c : Constants} {B : ℝ}

private theorem cartesian_sum {n : ℕ} {I : Type*} [Fintype I] (u : I → Sector n) :
    cartesian c (∑ i, u i) = ∑ i, cartesian c (u i) := by
  funext k a
  simp only [cartesian, Finset.sum_apply, Finset.sum_div]

private theorem valid_sum {n : ℕ} {I : Type*} [Fintype I] (u : I → Sector n)
    (hu : ∀ i, SymmetricSector (u i)) : SymmetricSector (∑ i, u i) :=
  Finset.sum_induction u SymmetricSector (fun _ _ => Boson.PowerCore.add_valid)
    (symmetricSector_zero n) (fun i _ => hu i)

private theorem valid_smul {n : ℕ} (z : ℂ) {u : Sector n} (hu : SymmetricSector u) :
    SymmetricSector (z • u) := by
  refine ⟨fun i => (hu.1 i).const_smul z, fun σ => ?_, ?_⟩
  · filter_upwards [hu.2.1 σ] with k hk i
    simp only [Pi.smul_apply, hk i]
  · filter_upwards [hu.2.2] with k hk i j
    exact Boson.screen_smul z (hk i j)

private def sampleLinear (c : Constants) (k : Shell 3) (i : Fin 2) (a : Spins 2) (z : Sample) :
    Sector 2 →ₗ[ℂ] ℂ where
  toFun u := sample c k i a u z
  map_add' u v := hardShiftSample_add c k i a u v z
  map_smul' b u := hardShiftSample_smul c k i a u b z

private theorem sample_sum {I : Type*} [Fintype I] (k : Shell 3) (i : Fin 2) (a : Spins 2)
    (u : I → Sector 2) (z : Sample) :
    sample c k i a (∑ j, u j) z = ∑ j, sample c k i a (u j) z :=
  map_sum (sampleLinear c k i a z) _ _

private theorem sample_sum_integrable {I : Type*} [Fintype I] (k : Shell 3) (i : Fin 2)
    (a : Spins 2) (u : I → Sector 2) (h : ∀ j, Integrable (sample c k i a (u j)) sampleMeasure) :
    Integrable (sample c k i a (∑ j, u j)) sampleMeasure := by
  rw [show sample c k i a (∑ j, u j) = _ from funext (sample_sum k i a u)]
  exact integrable_finsetSum _ (fun j _ => h j)

private theorem marked_sum_ae (d : Data c B) {I : Type*} [Fintype I] (u : I → Sector 2)
    (hu : ∀ i, Domain d (u i)) :
    Canonical.HardShift.marked d (∑ i, u i) =ᵐ[volume] ∑ i, Canonical.HardShift.marked d (u i) := by
  filter_upwards [ae_all_iff.mpr fun j => sample_integrable_volume d (hu j).2.1] with k hk
  funext a
  simp only [Finset.sum_apply, Canonical.HardShift.marked]
  split_ifs with h
  · have hI (i : Fin 2) :
        (∫ z, sample c k i (fun j => a j.castSucc) (∑ j, u j) z ∂sampleMeasure) =
          ∑ j, ∫ z, sample c k i (fun j => a j.castSucc) (u j) z ∂sampleMeasure := by
      simp_rw [sample_sum]
      exact integral_finsetSum _ fun j _ => hk j h.1 h.2 i _
    simp only [hI, Finset.mul_sum]
    exact Finset.sum_comm
  · simp

private theorem raise_smul (d : Data c B) (u : Sector 2) (b : ℂ) :
    Canonical.HardShift.raise d (b • u) = b • Canonical.HardShift.raise d u := by
  funext k a
  simp only [Canonical.HardShift.raise, hardShiftMarked_smul, symmetrize, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, ← mul_div_assoc]
  rw [mul_left_comm (Real.sqrt 3 : ℂ) b]

private theorem raise_sum_ae (d : Data c B) {I : Type*} [Fintype I] (u : I → Sector 2)
    (hu : ∀ i, Domain d (u i)) :
    Canonical.HardShift.raise d (∑ i, u i) =ᵐ[volume] ∑ i, Canonical.HardShift.raise d (u i) := by
  filter_upwards [symmetrize_ae_congr (marked_sum_ae d u hu)] with k hk
  funext a
  simp only [Canonical.HardShift.raise, Finset.sum_apply, congrFun hk a]
  simp only [symmetrize, Finset.sum_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem domain_smul (d : Data c B) {u : Sector 2} (hu : Domain d u) (b : ℂ) :
    Domain d (b • u) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cartesian_smul_sector]
    exact valid_smul b hu.1
  · filter_upwards [hu.2.1] with k hk hs hm i a
    rw [show sample c k i a (b • u) = _ from funext (hardShiftSample_smul c k i a u b)]
    exact (hk hs hm i a).const_mul b
  · rw [raise_smul, cartesian_smul_sector]
    exact valid_smul b hu.2.2

private theorem domain_sum (d : Data c B) {I : Type*} [Fintype I] (u : I → Sector 2)
    (hu : ∀ i, Domain d (u i)) : Domain d (∑ i, u i) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cartesian_sum]
    exact valid_sum _ fun i => (hu i).1
  · filter_upwards [ae_all_iff.mpr fun j => (hu j).2.1] with k hk hs hm i a
    exact sample_sum_integrable k i a u fun j => hk j hs hm i a
  · apply hardShift_symmetricSector_congr
      (hardShift_cartesian_congr c (raise_sum_ae d u hu)).symm
    rw [cartesian_sum]
    exact valid_sum _ fun i => (hu i).2.2

theorem shiftDomain_weightedSum (d : Data c B) {I : Type*} [Fintype I] (u : I → Sector 2)
    (hu : ∀ i, Domain d (u i)) (a : I → ℂ) : Domain d (∑ i, a i • u i) :=
  domain_sum d _ fun i => domain_smul d (hu i) (a i)

private theorem sector_memLp_sum {I : Type*} [Fintype I] {n : ℕ} (u : I → Sector n)
    (h : ∀ i a, MemLp (fun p => u i p a) 2 volume) (a : Spins n) :
    MemLp (fun p => (∑ i, u i) p a) 2 volume := by
  simp only [Finset.sum_apply]
  exact memLp_finsetSum _ (fun i _ => h i a)

private theorem sectorInner_sum_left {I : Type*} [Fintype I] {n : ℕ}
    (u : I → Sector n) (v : Sector n)
    (hu : ∀ j i, MemLp (fun k => u j k i) 2 volume) (hv : ∀ i, MemLp (fun k => v k i) 2 volume) :
    sectorInner (∑ j, u j) v = ∑ j, sectorInner (u j) v := by
  simp only [sectorInner, Finset.sum_apply, map_sum, Finset.sum_mul]
  rw [← integral_finsetSum _ (fun j _ => Boson.sector_integrable (hu j) hv)]
  exact integral_congr_ae (Eventually.of_forall fun _ => Finset.sum_comm)

private theorem sectorInner_sum_right {I : Type*} [Fintype I] {n : ℕ}
    (u : Sector n) (v : I → Sector n)
    (hu : ∀ i, MemLp (fun k => u k i) 2 volume) (hv : ∀ j i, MemLp (fun k => v j k i) 2 volume) :
    sectorInner u (∑ j, v j) = ∑ j, sectorInner u (v j) := by
  simp only [sectorInner, Finset.sum_apply, Finset.mul_sum]
  rw [← integral_finsetSum _ (fun j _ => Boson.sector_integrable hu (hv j))]
  exact integral_congr_ae (Eventually.of_forall fun _ => Finset.sum_comm)

set_option maxHeartbeats 800000 in
theorem shiftPair_weightedSum (d : Data c B) {I : Type*} [Fintype I]
    (u : I → Sector 2) (v : I → Sector 3)
    (hu : ∀ i, Domain d (u i)) (hv : ∀ i, SymmetricSector (cartesian c (v i)))
    (a b : I → ℂ) :
    QG.Canonical.LowerClock.shiftPair d (∑ i, a i • u i) (∑ j, b j • v j) =
      ∑ j, ∑ i, (conj (b j) * a i) * QG.Canonical.LowerClock.shiftPair d (u i) (v j) := by
  unfold QG.Canonical.LowerClock.shiftPair
  have he := hardShift_cartesian_congr c
    (raise_sum_ae d (fun i => a i • u i) (fun i => domain_smul d (hu i) (a i)))
  rw [Boson.sectorInner_congr EventuallyEq.rfl he, cartesian_sum, cartesian_sum]
  simp only [raise_smul, cartesian_smul_sector]
  have hV (j : I) (σ : Spins 3) :
      MemLp (fun k => (b j • cartesian c (v j)) k σ) 2 volume := ((hv j).1 σ).const_smul (b j)
  have hU (i : I) (σ : Spins 3) :
      MemLp (fun k => (a i • cartesian c (Canonical.HardShift.raise d (u i))) k σ) 2 volume :=
    ((hu i).2.2.1 σ).const_smul (a i)
  rw [sectorInner_sum_left _ _ hV (sector_memLp_sum _ hU)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sectorInner_sum_right _ _ (hV j) hU]
  simp only [Boson.sector_smul_left, Boson.sector_smul_right, mul_assoc]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm (a i) _ _

end QG.Scalar.Scattering.RadialMotion
