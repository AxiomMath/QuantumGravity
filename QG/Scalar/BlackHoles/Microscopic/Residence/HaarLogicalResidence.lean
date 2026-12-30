import QG.Scalar.BlackHoles.Microscopic.Residence.HaarBasisResidence

/-! Haar residence tests for a prescribed finite family of logical
columns in the original microscopic body space. -/

noncomputable section

open MeasureTheory Matrix Set WithLp
open scoped Classical ENNReal ComplexConjugate ComplexOrder InnerProductSpace

namespace QG.Scalar.Microscopic

open private residenceAction residenceAction_apply residenceAction_column residenceEnergy
  residenceEnergy_continuous residenceColumn_measurable haarBasisDiagonal_eq_energy
  unit_vector_residenceColumn levelMixerHaar_right from
  QG.Scalar.BlackHoles.Microscopic.Residence.HaarBasisResidence

/-- The conjugated residence effect on one prescribed coherent input. -/
def haarLogicalEffect {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : LevelMixer n) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (dotProduct (star (ofLp z)) ((star u.val * A * u.val) *ᵥ ofLp z)).re

private theorem haarLogicalEffect_eq_energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : LevelMixer n) (z : EuclideanSpace ℂ (Fin n)) :
    haarLogicalEffect A u z = residenceEnergy A (residenceAction u z) := by
  unfold haarLogicalEffect residenceEnergy
  rw [residenceAction_apply, EuclideanSpace.inner_eq_star_dotProduct]
  change (dotProduct (star (ofLp z)) ((star u.val * A * u.val) *ᵥ ofLp z)).re =
    (dotProduct (A *ᵥ (u.val *ᵥ ofLp z)) (star (u.val *ᵥ ofLp z))).re
  rw [dotProduct_comm (A *ᵥ (u.val *ᵥ ofLp z)), Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose]

/-- Right Haar invariance makes any predetermined unit vector obey
the same residence tail as a column of the original body basis. -/
theorem haarLogicalEffect_tail {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hI : (1 - A).PosSemidef)
    (i : Fin n) (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (levelMixerHaar n) {u | t < haarLogicalEffect A u z} ≤
      ENNReal.ofReal (Real.exp (A.trace.re - (n : ℝ) * t / 4)) := by
  obtain ⟨v, hv⟩ := unit_vector_residenceColumn i z hz
  let S : Set (LevelMixer n) := {u | t < haarBasisDiagonal A u i}
  have hS : MeasurableSet S := by
    simp only [S, haarBasisDiagonal_eq_energy]
    exact measurableSet_lt measurable_const
      ((residenceEnergy_continuous A).measurable.comp (residenceColumn_measurable i))
  have hpre : {u : LevelMixer n | t < haarLogicalEffect A u z} = (fun u => u * v) ⁻¹' S := by
    ext u
    change t < haarLogicalEffect A u z ↔ t < haarBasisDiagonal A (u * v) i
    rw [haarLogicalEffect_eq_energy, haarBasisDiagonal_eq_energy, ← hv, residenceAction_column]
  rw [hpre, (levelMixerHaar_right v).measure_preimage hS.nullMeasurableSet]
  exact haarBasisDiagonal_tail A hA hI i ht

/-- A finite menu pays the number of prescribed vectors while the
Haar exponent uses the true microscopic body dimension. -/
theorem haarLogicalEffect_all_tail_of_normalizedTrace {n : ℕ} (hn : 0 < n)
    {ι : Type} [Fintype ι] (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hI : (1 - A).PosSemidef)
    (z : ι → EuclideanSpace ℂ (Fin n)) (hz : ∀ j, ‖z j‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) (htrace : A.trace.re / (n : ℝ) ≤ t / 8) :
    (levelMixerHaar n) {u | ∃ j, t < haarLogicalEffect A u (z j)} ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * t / 8)) := by
  have htrace' := (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp htrace
  rw [show {u : LevelMixer n | ∃ j, t < haarLogicalEffect A u (z j)} =
    ⋃ j : ι, {u | t < haarLogicalEffect A u (z j)} by ext u; simp]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ j : ι, ENNReal.ofReal (Real.exp (-(n : ℝ) * t / 8)) := by
      apply Finset.sum_le_sum
      intro j _
      refine (haarLogicalEffect_tail A hA hI ⟨0,hn⟩ (z j) (hz j) ht).trans ?_
      gcongr
      linarith
    _ = _ := by simp

end QG.Scalar.Microscopic
