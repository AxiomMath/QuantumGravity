import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOneSlot
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMixedCount

/-! Exact coherent divided entries on finite sums of the original occupation columns. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countMiddleEmbedding from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

variable {J : Type*} [Fintype J] [DecidableEq J] (dim : J → ℕ)
  {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  (ρ : (Σ j, Fin (dim j)) ≃ Fin d)

private def coherentBasis (a b : ∀ j, Occupation (dim j)) (z : ∀ j, Fin (dim j) → ℂ) : ℂ :=
  conj (∏ j, responseCalibrationCoherentCoeff (a j) (z j)) *
    ∏ j, responseCalibrationCoherentCoeff (b j) (z j)

omit [DecidableEq J] in
private theorem coherent_span_of_entries
    (R T : Finset (∀ j, Occupation (dim j)))
    (u v : (∀ j, Occupation (dim j)) → (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (P : (∀ j, Fin (dim j) → ℂ) → ℂ) (B : Op H)
    (hI : ∀ a ∈ R, ∀ b ∈ T, Integrable (fun z => (P z * coherentBasis dim a b z) * ⟪v b, u a⟫_ℂ))
    (hM : ∀ a ∈ R, ∀ b ∈ T,
      (∫ z, (P z * coherentBasis dim a b z) * ⟪v b, u a⟫_ℂ) =
        (∏ j, (Real.pi : ℂ) ^ dim j) *
          ⟪(relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) (v b),
            B ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a))⟫_ℂ) :
    let F (z : ∀ j, Fin (dim j) → ℂ) := P z *
      ⟪responseCalibrationJointAnalysis (fun j => Fin (dim j)) T v z,
        responseCalibrationJointAnalysis (fun j => Fin (dim j)) R u z⟫_ℂ
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    Integrable F ∧ (∫ z, F z) =
      (∏ j, (Real.pi : ℂ) ^ dim j) *
        ⟪∑ b ∈ T, V (responseCalibrationFlatten dim ρ b) (v b),
          B (∑ a ∈ R, V (responseCalibrationFlatten dim ρ a) (u a))⟫_ℂ := by
  intro F V
  have hF : F = fun z => ∑ b ∈ T, ∑ a ∈ R, (P z * coherentBasis dim a b z) * ⟪v b, u a⟫_ℂ := by
    funext z
    dsimp only [F, responseCalibrationJointAnalysis]
    rw [sum_inner]
    simp_rw [inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    dsimp only [coherentBasis]
    ring
  rw [hF]
  refine ⟨integrable_finsetSum _ fun b hb => integrable_finsetSum _ fun a ha => hI a ha b hb, ?_⟩
  rw [integral_finsetSum _ (fun b hb => integrable_finsetSum _ fun a ha => hI a ha b hb),
    map_sum, sum_inner]
  simp_rw [inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [integral_finsetSum _ (fun a ha => hI a ha b hb)]
  exact Finset.sum_congr rfl fun a ha => hM a ha b hb

/-- The divided creator on the finite joint occupation span. Each
summand in the source stays in its original pre-creation total sector.
The test and source may use separate original annular count cuts. -/
theorem responseCalibration_joint_physical_create_span
    (m : ℕ) (r : ℝ) (j : J) (i : Fin (dim j))
    (R T : Finset (∀ k, Occupation (dim k)))
    (u v : (∀ k, Occupation (dim k)) → (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (ha : ∀ a ∈ R, level (responseCalibrationFlatten dim ρ a) ≤ m)
    (hu : ∀ a ∈ R, countNumberSector S m
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a)) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a)) :
    let F (z : ∀ k, Fin (dim k) → ℂ) := (conj (z j i) / (r : ℂ)) *
      ⟪responseCalibrationJointAnalysis (fun k => Fin (dim k)) T v z,
        responseCalibrationJointAnalysis (fun k => Fin (dim k)) R u z⟫_ℂ
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let A := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he (ρ ⟨j, i⟩)) 0)
    Integrable F ∧ (∫ z, F z) =
      (∏ k, (Real.pi : ℂ) ^ dim k) *
        ⟪∑ b ∈ T, V (responseCalibrationFlatten dim ρ b) (v b),
          (r⁻¹ : ℝ) • A.adjoint (∑ a ∈ R, V (responseCalibrationFlatten dim ρ a) (u a))⟫_ℂ := by
  intro F V A
  exact coherent_span_of_entries dim S e he ho ρ R T u v
    (fun z => conj (z j i) / (r : ℂ)) (((r⁻¹ : ℝ) : ℂ) • A.adjoint)
    (fun a _ b _ => (responseCalibration_joint_create_entry dim a b j i r).1.mul_const _)
    (fun a ha' b _ => responseCalibration_joint_physical_create_entry
      dim S e he ho ρ m r j i a b (u a) (v b) (ha a ha') (hu a ha'))

/-- The divided removal on the finite joint occupation span, with the
original total sector on the test and both annular cut sets retained. -/
theorem responseCalibration_joint_physical_annihilate_span
    (m : ℕ) (r : ℝ) (j : J) (i : Fin (dim j))
    (R T : Finset (∀ k, Occupation (dim k)))
    (u v : (∀ k, Occupation (dim k)) → (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (hb : ∀ b ∈ T, level (responseCalibrationFlatten dim ρ b) ≤ m)
    (hv : ∀ b ∈ T, countNumberSector S m
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) (v b)) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) (v b)) :
    let F (z : ∀ k, Fin (dim k) → ℂ) := (z j i / (r : ℂ)) *
      ⟪responseCalibrationJointAnalysis (fun k => Fin (dim k)) T v z,
        responseCalibrationJointAnalysis (fun k => Fin (dim k)) R u z⟫_ℂ
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let A := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he (ρ ⟨j, i⟩)) 0)
    Integrable F ∧ (∫ z, F z) =
      (∏ k, (Real.pi : ℂ) ^ dim k) *
        ⟪∑ b ∈ T, V (responseCalibrationFlatten dim ρ b) (v b),
          (r⁻¹ : ℝ) • A (∑ a ∈ R, V (responseCalibrationFlatten dim ρ a) (u a))⟫_ℂ := by
  intro F V A
  exact coherent_span_of_entries dim S e he ho ρ R T u v
    (fun z => z j i / (r : ℂ)) (((r⁻¹ : ℝ) : ℂ) • A)
    (fun a _ b _ => (responseCalibration_joint_annihilate_entry dim a b j i r).1.mul_const _)
    (fun a _ b hb' => responseCalibration_joint_physical_annihilate_entry
      dim S e he ho ρ m r j i a b (u a) (v b) (hb b hb') (hv b hb'))


/-- The joint coordinates extracted from a physical vector obey the
original exact count on each annulus. Each nonzero extracted column
itself remains in all of those exact physical count sectors. -/
theorem responseCalibration_joint_original_columns
    (band : J → Set Space3) (hb : ∀ j, MeasurableSet (band j))
    (hs : ∀ j (i : Fin (dim j)), ∀ᵐ p ∂volume, p ∉ band j → e (ρ ⟨j, i⟩) p = 0)
    (hd : ∀ j k, j ≠ k → Disjoint (band j) (band k))
    (n : J → ℕ) (x : H.E)
    (hx : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n j : ℝ)} x = x)
    (a : ∀ j, Occupation (dim j)) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let V := countMiddleEmbedding T (responseCalibrationFlatten dim ρ a)
    ∀ j,
      ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n j : ℝ)} (V (V.adjoint x)) =
        V (V.adjoint x) ∧
      (n j < ∑ i, a j i → V.adjoint x = 0) := by
  intro T V j
  let sel (k : Fin d) : Bool := decide ((ρ.symm k).1 = j)
  have hIn (k : Fin d) (hk : sel k = true) : ∀ᵐ p ∂volume, p ∉ band j → e k p = 0 := by
    obtain ⟨⟨l, i⟩, rfl⟩ := ρ.surjective k
    have h : l = j := by simpa [sel] using hk
    subst l
    exact hs j i
  have hOut (k : Fin d) (hk : sel k = false) : ∀ᵐ p ∂volume, p ∈ band j → e k p = 0 := by
    obtain ⟨⟨l, i⟩, rfl⟩ := ρ.surjective k
    have h : l ≠ j := by simpa [sel] using hk
    filter_upwards [hs l i] with p hp hpj
    exact hp (fun hpl => Set.disjoint_left.mp (hd l j h) hpl hpj)
  have hSum : (∑ k, if sel k then responseCalibrationFlatten dim ρ a k else 0) = ∑ i, a j i := calc
    _ = ∑ w : Σ l, Fin (dim l), if w.1 = j then a w.1 w.2 else 0 := by
      apply Fintype.sum_equiv ρ.symm
      intro k
      simp [sel, responseCalibrationFlatten]
    _ = _ := by
      rw [Fintype.sum_sigma' (fun l i => if l = j then a l i else 0)]
      have hSummand (l : J) : (∑ i, if l = j then a l i else 0) =
          if l = j then ∑ i, a l i else 0 := by
        by_cases hl : l = j <;> simp [hl]
      simp_rw [hSummand, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  constructor
  · have h := responseCalibration_mixed_count_column_event S e he ho (hb j) sel hIn hOut
      (responseCalibrationFlatten dim ρ a) (A := {(n j : ℝ)}) (measurableSet_singleton _)
    exact (DFunLike.congr_fun h x).symm.trans (congrArg (fun v => V (V.adjoint v)) (hx j))
  · intro hj
    exact responseCalibration_mixed_selected_coeff_zero S e he ho (hb j) sel hIn hOut
      (n j) x (hx j) (responseCalibrationFlatten dim ρ a) (hSum ▸ hj)

end QG.Scalar.Fields
