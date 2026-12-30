import QG.Scalar.Integration.SlowRows.RegisteredSlowInstallation

/-! Both kinds of energy window use the same series of maximum blocks from
`sp:I:obs:slow-block`. The lower energy edge on each block makes every fixed compression a
finite sum. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Canonical.RadialDelay (Windows)
open Canonical.CellFrame (decaysOnFree)
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private sandwich_compression from QG.Scalar.Integration.SlowRows.RegisteredSlowDiagonal
open private signed_compression_motion signed_sum_motion from QG.Scalar.Integration.Splitting.RegisteredRowMotion
open private decay_mul_left decay_mul_right from QG.Scalar.Integration.Splitting.RegisteredSpeciesDecay

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

/-- Each generator is the entire occupied maximum block at R = 2ⁱ.
The lower bound incorporates the conversion from body energy. -/
def SlowBlocks (c : Constants) (W : Windows) (Ec : ℝ) (K : ℕ → Op completedHilbert) : Prop :=
  ∀ i, OccupiedBlock c W Ec (Ici (c.mass * r i ^ (31/32 : ℝ))) (K i)

def slowCompression (c : Constants) (K : ℕ → Op completedHilbert) (A : Set ℝ) : Op completedHilbert :=
  let P : Op completedHilbert := (base c).F.energy.P A
  ∑' i, P * K i * P

variable {c : Constants} {W : Windows} {Ec d : ℝ} {K : ℕ → Op completedHilbert}
    {A : Set ℝ}

/-- The displacement series on both sides of each edge uses all
blocks, including the initial one when its compression is nonzero. -/
theorem SlowBlocks.finite (h : SlowBlocks c W Ec K) (hA : MeasurableSet A) (hd : A ⊆ Iic d) :
    let P : Op completedHilbert := (base c).F.energy.P A
    HasSum (fun i => P * K i * P) (slowCompression c K A) ∧
    ∃ n : ℕ, slowCompression c K A = P * (∑ i ∈ Finset.range n, K i) * P := by
  intro P
  let E : Spectrum completedHilbert := (base c).F.energy
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht : Tendsto (fun i => c.mass * r i ^ (31/32 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 31/32)).comp hr).const_mul_atTop (mass_pos c)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (ht.eventually_gt_atTop d)
  have hOff (i : ℕ) (hi : i ∉ Finset.range n) : P * K i * P = 0 := by
    let D := Ici (c.mass * r i ^ (31/32 : ℝ))
    have hEmpty : A ∩ D = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he =>
        (hn i (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi))).not_ge
          (le_trans he.2 (hd he.1))
    have hPD : P * E.P D = 0 := by
      change E.P A * E.P D = 0
      rw [← E.inter _ _ hA measurableSet_Ici, hEmpty]
      exact ContinuousLinearMap.ext fun v => (lawZero E MeasurableSet.empty v).mp measure_empty
    have hI : E.P D * K i * E.P D = K i := (h i).window
    rw [← hI, ← mul_assoc, ← mul_assoc, hPD, zero_mul, zero_mul, zero_mul]
  have hSum : HasSum (fun i => P * K i * P) (∑ i ∈ Finset.range n, P * K i * P) :=
    hasSum_sum_of_ne_finset_zero hOff
  exact ⟨hSum.summable.hasSum, n, hSum.tsum_eq.trans (by rw [Finset.mul_sum, Finset.sum_mul])⟩

theorem SlowBlocks.compress (h : SlowBlocks c W Ec K) (hA : MeasurableSet A) (hd : A ⊆ Iic d) :
    OccupiedBlock c W Ec A (slowCompression c K A) := by
  obtain ⟨n, hf⟩ := (h.finite hA hd).2
  rw [hf]
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P A
  let L := ∑ i ∈ Finset.range n, K i
  let R := occupiedProjection c W Ec
  have hP : P * P = P := by
    change E.P A * E.P A = E.P A
    rw [← E.inter _ _ hA hA, inter_self]
  have hL : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, show L = ∑ i ∈ Finset.range n, K i from rfl, star_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).self.star_eq
  have hR : R * L * R = L := by
    unfold L
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (h i).carrier
  refine ⟨?_, ?_, sandwich_compression (occupiedProjection_commutes_energy c W Ec hA) hR, ?_⟩
  · have hStar : IsSelfAdjoint P := E.symm _ hA
    change IsSelfAdjoint (P * L * P)
    simp only [IsSelfAdjoint, star_mul, hStar.star_eq, hL.star_eq, mul_assoc]
  · change P * (P * L * P) * P = P * L * P
    rw [← mul_assoc, ← mul_assoc, hP, mul_assoc (P * L), hP]
  · intro M
    exact signed_compression_motion M hA L
      (signed_sum_motion M (Finset.range n) K fun i _ => (h i).motion M)

theorem SlowBlocks.free (h : SlowBlocks c W Ec K) (hA : MeasurableSet A) (hd : A ⊆ Iic d)
    (hK : ∀ i, decaysOnFree (base c) (K i)) :
    decaysOnFree (base c) (slowCompression c K A) := by
  obtain ⟨n, hf⟩ := (h.finite hA hd).2
  rw [hf]
  apply decay_mul_right (x := base c) _ (fun t =>
    ContinuousLinearMap.ext (delayFreeCommutation_of_energyProjection (base c) hA t))
  apply decay_mul_left (x := base c)
  intro out v
  have hSum := tendsto_finsetSum (Finset.range n) fun i _ => hK i out v
  rw [Finset.sum_const_zero] at hSum
  refine hSum.congr fun t => ?_
  let w : completedHilbert.E := (base c).F.free t v
  change (∑ i ∈ Finset.range n, K i w) = (∑ i ∈ Finset.range n, K i) w
  rw [_root_.sum_apply]

theorem SlowBlocks.field (h : SlowBlocks c W Ec K) (hA : MeasurableSet A) (hd : A ⊆ Iic d)
    (out : Bool)
    (hK : ∀ i, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (K i)) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (slowCompression c K A) := by
  obtain ⟨n, hf⟩ := (h.finite hA hd).2
  rw [hf]
  have hP := fieldFamilies_energy (base c) hA out
  exact (hP.mul (FieldAction.sum (Finset.range n) K (fun i _ => hK i))).mul hP

end QG.Scalar.Integration.RegisteredSplitting
