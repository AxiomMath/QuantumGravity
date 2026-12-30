import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoherentLadder
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPhysicalLadder

/-! The one-slot coherent matrix in the physical ladder convention. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator

open private wickOccupation_coefficient_step from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationLadder
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickOccupationIndex from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns

section Joint
variable {J : Type*} [Fintype J] [DecidableEq J] (dim : J → ℕ)

/-- Advance one selected mode in its own annulus. -/
def responseCalibrationOccupationRaise (a : ∀ j, Occupation (dim j))
    (j : J) (i : Fin (dim j)) : ∀ k, Occupation (dim k) :=
  Function.update a j (a j + step i)

private theorem factor_step {d : ℕ} (a : Occupation d) (z : Fin d → ℂ) (i : Fin d) :
    z i * responseCalibrationCoherentCoeff a z =
      (Real.sqrt ((a i : ℝ) + 1) : ℂ) * responseCalibrationCoherentCoeff (a + step i) z := by
  rw [responseCalibration_coherentCoeff_physical, responseCalibration_coherentCoeff_physical]
  change z i * (_ * QG.Scalar.Microscopic.visitOccupationCoefficient z (wickOccupationIndex a)) =
    _ * (_ * QG.Scalar.Microscopic.visitOccupationCoefficient z (wickOccupationIndex (a + step i)))
  rw [mul_left_comm, mul_left_comm (↑(Real.sqrt _) : ℂ),
    wickOccupation_coefficient_step]

private theorem joint_factor_step (a : ∀ j, Occupation (dim j))
    (j : J) (i : Fin (dim j)) (z : ∀ k, Fin (dim k) → ℂ) :
    z j i * (∏ k, responseCalibrationCoherentCoeff (a k) (z k)) =
      (Real.sqrt ((a j i : ℝ) + 1) : ℂ) *
        ∏ k, responseCalibrationCoherentCoeff (responseCalibrationOccupationRaise dim a j i k) (z k) := by
  have hRest :
      (∏ k ∈ Finset.univ.erase j,
        responseCalibrationCoherentCoeff (responseCalibrationOccupationRaise dim a j i k) (z k)) =
      ∏ k ∈ Finset.univ.erase j, responseCalibrationCoherentCoeff (a k) (z k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [responseCalibrationOccupationRaise, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hRest,
    responseCalibrationOccupationRaise, Function.update_self]
  linear_combination
    (∏ k ∈ Finset.univ.erase j, responseCalibrationCoherentCoeff (a k) (z k)) * factor_step (a j) (z j) i

/-- The divided creation symbol is conjugated, and its normalization is
exactly the one used for the physical adjoint of the one-mode removal. -/
theorem responseCalibration_joint_create_entry
    (a b : ∀ j, Occupation (dim j)) (j : J) (i : Fin (dim j)) (r : ℝ) :
    let F (z : ∀ k, Fin (dim k) → ℂ) := (conj (z j i) / (r : ℂ)) *
      (conj (∏ k, responseCalibrationCoherentCoeff (a k) (z k)) *
        ∏ k, responseCalibrationCoherentCoeff (b k) (z k))
    Integrable F ∧ (∫ z, F z) =
      (∏ k, (Real.pi : ℂ) ^ dim k) *
        if responseCalibrationOccupationRaise dim a j i = b then
          ((Real.sqrt ((a j i : ℝ) + 1) / r : ℝ) : ℂ) else 0 := by
  intro F
  let c : ℂ := ↑(Real.sqrt ((a j i : ℝ) + 1) / r : ℝ)
  let a' := responseCalibrationOccupationRaise dim a j i
  let P := responseCalibrationJointEntry (fun k => Fin (dim k)) a' b (fun _ => 0)
  have hF : F = fun z => c * P z := by
    funext z
    have h := congrArg (starRingEnd ℂ) (joint_factor_step dim a j i z)
    simp only [map_mul, Complex.conj_ofReal] at h
    dsimp only [F, c, P, responseCalibrationJointEntry, a']
    simp only [pow_zero, Complex.ofReal_one, one_mul, Finset.prod_mul_distrib, map_prod,
      Complex.ofReal_div] at h ⊢
    linear_combination ((∏ k, responseCalibrationCoherentCoeff (b k) (z k)) / (r : ℂ)) * h
  have hP := responseCalibration_joint_coherent_moment (fun k => Fin (dim k)) a' b (fun _ => 0)
  rw [hF]
  refine ⟨hP.1.const_mul c, ?_⟩
  rw [integral_const_mul, hP.2]
  by_cases hab : a' = b
  · simp [a', c, ← hab, mul_comm]
  · simp [a', show responseCalibrationOccupationRaise dim a j i ≠ b from hab]

/-- The original annihilator reverses the one-slot transition. -/
theorem responseCalibration_joint_annihilate_entry
    (a b : ∀ j, Occupation (dim j)) (j : J) (i : Fin (dim j)) (r : ℝ) :
    let F (z : ∀ k, Fin (dim k) → ℂ) := (z j i / (r : ℂ)) *
      (conj (∏ k, responseCalibrationCoherentCoeff (a k) (z k)) *
        ∏ k, responseCalibrationCoherentCoeff (b k) (z k))
    Integrable F ∧ (∫ z, F z) =
      (∏ k, (Real.pi : ℂ) ^ dim k) *
        if responseCalibrationOccupationRaise dim b j i = a then
          ((Real.sqrt ((b j i : ℝ) + 1) / r : ℝ) : ℂ) else 0 := by
  intro F
  let c : ℂ := ↑(Real.sqrt ((b j i : ℝ) + 1) / r : ℝ)
  let b' := responseCalibrationOccupationRaise dim b j i
  let P := responseCalibrationJointEntry (fun k => Fin (dim k)) a b' (fun _ => 0)
  have hF : F = fun z => c * P z := by
    funext z
    have h := joint_factor_step dim b j i z
    dsimp only [F, c, P, responseCalibrationJointEntry, b']
    simp only [pow_zero, Complex.ofReal_one, one_mul, Finset.prod_mul_distrib, map_prod,
      Complex.ofReal_div] at h ⊢
    linear_combination ((∏ k, conj (responseCalibrationCoherentCoeff (a k) (z k))) / (r : ℂ)) * h
  have hP := responseCalibration_joint_coherent_moment (fun k => Fin (dim k)) a b' (fun _ => 0)
  rw [hF]
  refine ⟨hP.1.const_mul c, ?_⟩
  rw [integral_const_mul, hP.2]
  by_cases hab : a = b'
  · simp [b', c, hab, mul_comm]
  · simp [b', show a ≠ responseCalibrationOccupationRaise dim b j i from hab, Ne.symm hab]


section Physical
variable {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  (ρ : (Σ j, Fin (dim j)) ≃ Fin d)

/-- Read one physical list in its disjoint annular coordinates. -/
def responseCalibrationFlatten (a : ∀ j, Occupation (dim j)) : Occupation d :=
  fun k => a (ρ.symm k).1 (ρ.symm k).2

omit [Fintype J] [DecidableEq J] in
private theorem flatten_at (a : ∀ j, Occupation (dim j)) (j : J) (i : Fin (dim j)) :
    responseCalibrationFlatten dim ρ a (ρ ⟨j, i⟩) = a j i :=
  congrArg (fun w : Σ j, Fin (dim j) => a w.1 w.2) (ρ.symm_apply_apply ⟨j, i⟩)

omit [Fintype J] [DecidableEq J] in
private theorem flatten_inj : Function.Injective (responseCalibrationFlatten dim ρ) := by
  intro a b h
  funext j i
  have hi := congrFun h (ρ ⟨j, i⟩)
  simpa only [flatten_at] using hi

omit [Fintype J] in
private theorem flatten_step (a : ∀ j, Occupation (dim j)) (j : J) (i : Fin (dim j)) :
    responseCalibrationFlatten dim ρ (responseCalibrationOccupationRaise dim a j i) =
      responseCalibrationFlatten dim ρ a + step (ρ ⟨j, i⟩) := by
  funext k
  obtain ⟨⟨j', i'⟩, rfl⟩ := ρ.surjective k
  rw [Pi.add_apply, flatten_at, flatten_at]
  by_cases hj : j' = j
  · subst j'
    rw [responseCalibrationOccupationRaise, Function.update_self]
    by_cases hi : i' = i
    · subst i'
      simp [step]
    · have hn : ρ ⟨j, i'⟩ ≠ ρ ⟨j, i⟩ := by
        simpa only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using hi
      simp [step, hi, hn]
  · have hn : ρ ⟨j', i'⟩ ≠ ρ ⟨j, i⟩ := fun h => hj (congrArg Sigma.fst (ρ.injective h))
    rw [responseCalibrationOccupationRaise, Function.update_of_ne hj]
    simp [step, hn]

/-- The joint coherent creator entry is exactly the physical divided
adjoint removal between columns of the same complementary Fock factor.
The source column lies in the original total sector. -/
theorem responseCalibration_joint_physical_create_entry
    (m : ℕ) (r : ℝ) (j : J) (i : Fin (dim j)) (a b : ∀ k, Occupation (dim k))
    (u v : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (ha : level (responseCalibrationFlatten dim ρ a) ≤ m)
    (hu : countNumberSector S m
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) u) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) u) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let A := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he (ρ ⟨j, i⟩)) 0)
    (∫ z : ∀ k, Fin (dim k) → ℂ,
       (conj (z j i) / (r : ℂ)) *
       (conj (∏ k, responseCalibrationCoherentCoeff (a k) (z k)) *
         ∏ k, responseCalibrationCoherentCoeff (b k) (z k)) * ⟪v, u⟫_ℂ) =
      (∏ k, (Real.pi : ℂ) ^ dim k) *
        ⟪V (responseCalibrationFlatten dim ρ b) v,
          (r⁻¹ : ℝ) • A.adjoint (V (responseCalibrationFlatten dim ρ a) u)⟫_ℂ := by
  intro V A
  let a' := responseCalibrationOccupationRaise dim a j i
  have hStep : (r⁻¹ : ℝ) • A.adjoint (V (responseCalibrationFlatten dim ρ a) u) =
      ((Real.sqrt ((a j i : ℝ) + 1) / r : ℝ) : ℂ) • V (responseCalibrationFlatten dim ρ a') u := by
    rw [show responseCalibrationFlatten dim ρ a' = _ from flatten_step dim ρ a j i]
    have h := responseCalibration_physical_divided_create S e he ho m (ρ ⟨j, i⟩) r
      (responseCalibrationFlatten dim ρ a) u hu ha
    simpa only [flatten_at] using h
  rw [integral_mul_const, (responseCalibration_joint_create_entry dim a b j i r).2, hStep,
    inner_smul_right, mul_assoc]
  change _ * ((if a' = b then _ else 0) * _) = _
  by_cases hab : a' = b
  · rw [ite_eq_left hab, hab]
    congr 2
    exact ((V (responseCalibrationFlatten dim ρ b)).inner_map_map v u).symm
  · rw [ite_eq_right hab, zero_mul]
    have hne : responseCalibrationFlatten dim ρ b ≠ responseCalibrationFlatten dim ρ a' :=
      fun h => hab ((flatten_inj dim ρ h).symm)
    simp only [show ⟪V (responseCalibrationFlatten dim ρ b) v,
          V (responseCalibrationFlatten dim ρ a') u⟫_ℂ = 0 from
      (relativeEntry_wickOccupationColumns S e he ho).orthogonal _ _ hne v u, mul_zero]


/-- The same divided coherent matrix identifies the original physical
annihilation operator, with the original output total-sector column. -/
theorem responseCalibration_joint_physical_annihilate_entry
    (m : ℕ) (r : ℝ) (j : J) (i : Fin (dim j)) (a b : ∀ k, Occupation (dim k))
    (u v : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (hb : level (responseCalibrationFlatten dim ρ b) ≤ m)
    (hv : countNumberSector S m
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) v) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) v) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let A := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he (ρ ⟨j, i⟩)) 0)
    (∫ z : ∀ k, Fin (dim k) → ℂ,
       (z j i / (r : ℂ)) *
       (conj (∏ k, responseCalibrationCoherentCoeff (a k) (z k)) *
         ∏ k, responseCalibrationCoherentCoeff (b k) (z k)) * ⟪v, u⟫_ℂ) =
      (∏ k, (Real.pi : ℂ) ^ dim k) *
        ⟪V (responseCalibrationFlatten dim ρ b) v,
          (r⁻¹ : ℝ) • A (V (responseCalibrationFlatten dim ρ a) u)⟫_ℂ := by
  intro V A
  let b' := responseCalibrationOccupationRaise dim b j i
  have hStep :
      ⟪V (responseCalibrationFlatten dim ρ b) v, (r⁻¹ : ℝ) • A (V (responseCalibrationFlatten dim ρ a) u)⟫_ℂ =
      ((Real.sqrt ((b j i : ℝ) + 1) / r : ℝ) : ℂ) *
        ⟪V (responseCalibrationFlatten dim ρ b') v, V (responseCalibrationFlatten dim ρ a) u⟫_ℂ := by
    rw [show responseCalibrationFlatten dim ρ b' = _ from flatten_step dim ρ b j i]
    have h := responseCalibration_physical_divided_annihilate_pair S e he ho m (ρ ⟨j, i⟩) r
      (responseCalibrationFlatten dim ρ b) v hv hb (V (responseCalibrationFlatten dim ρ a) u)
    simpa only [flatten_at] using h
  rw [integral_mul_const, (responseCalibration_joint_annihilate_entry dim a b j i r).2, hStep, mul_assoc]
  change _ * ((if b' = a then _ else 0) * _) = _
  by_cases hab : b' = a
  · rw [ite_eq_left hab, hab]
    congr 2
    exact ((V (responseCalibrationFlatten dim ρ a)).inner_map_map v u).symm
  · rw [ite_eq_right hab, zero_mul]
    have hne : responseCalibrationFlatten dim ρ b' ≠ responseCalibrationFlatten dim ρ a :=
      fun h => hab (flatten_inj dim ρ h)
    simp only [show ⟪V (responseCalibrationFlatten dim ρ b') v,
          V (responseCalibrationFlatten dim ρ a) u⟫_ℂ = 0 from
      (relativeEntry_wickOccupationColumns S e he ho).orthogonal _ _ hne v u, mul_zero]

end Physical

end Joint
end QG.Scalar.Fields
