import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandShift
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpectator

/-! The actual divided one-leg blocks on physical occupation columns. -/

noncomputable section
open Set MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator Removal

open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countMiddleEmbedding countMiddleEmbedding_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

section Physical
variable {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- The physical adjoint removal, divided by `r`, raises the selected
coordinate on the full spectator column in the original total input sector. -/
theorem responseCalibration_physical_divided_create (m : ℕ) (i : Fin d) (r : ℝ)
    (a : Occupation d) (w : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (hw : countNumberSector S m ((relativeEntry_wickOccupationColumns S e he ho).V a w) =
       (relativeEntry_wickOccupationColumns S e he ho).V a w)
    (ha : level a ≤ m) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    (r⁻¹ : ℝ) • (relativeEntry_countAnnihilation S m
      (relativeEntry_countProbe_memLp (he i) 0)).adjoint (T.V a w) =
      ((Real.sqrt ((a i : ℝ) + 1) / r : ℝ) : ℂ) • T.V (a + step i) w := by
  intro T
  have h := DFunLike.congr_fun (relativeEntry_wickOccupation_uncutCreator S e he ho m m le_rfl i)
    (T.V a w)
  change relativeEntry_countMiddle T m i (fun _ => 1) (countNumberSector S m (T.V a w)) = _ at h
  rw [hw, relativeEntry_countMiddle_apply, ite_eq_left ha, one_mul] at h
  rw [← h]
  change ((r⁻¹ : ℝ) : ℂ) • (Real.sqrt ((a i : ℝ) + 1) : ℂ) • T.V (a + step i) w = _
  rw [smul_smul, ← Complex.ofReal_mul, div_eq_mul_inv, mul_comm r⁻¹]

/-- The original annihilator has the transposed divided occupation
matrix on an arbitrary test column in its exact output total sector. -/
theorem responseCalibration_physical_divided_annihilate_pair (m : ℕ) (i : Fin d) (r : ℝ)
    (a : Occupation d) (w : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (hw : countNumberSector S m ((relativeEntry_wickOccupationColumns S e he ho).V a w) =
       (relativeEntry_wickOccupationColumns S e he ho).V a w)
    (ha : level a ≤ m) (v : H.E) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    ⟪T.V a w, (r⁻¹ : ℝ) • relativeEntry_countAnnihilation S m
      (relativeEntry_countProbe_memLp (he i) 0) v⟫_ℂ =
      ((Real.sqrt ((a i : ℝ) + 1) / r : ℝ) : ℂ) * ⟪T.V (a + step i) w, v⟫_ℂ := by
  intro T
  change ⟪T.V a w, ((r⁻¹ : ℝ) : ℂ) • relativeEntry_countAnnihilation S m
    (relativeEntry_countProbe_memLp (he i) 0) v⟫_ℂ = _
  rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left]
  have h := congrArg (fun x : H.E => ⟪x, v⟫_ℂ)
    (responseCalibration_physical_divided_create S e he ho m i r a w hw ha)
  change ⟪((r⁻¹ : ℝ) : ℂ) • (relativeEntry_countAnnihilation S m
    (relativeEntry_countProbe_memLp (he i) 0)).adjoint (T.V a w), v⟫_ℂ = _ at h
  simp only [inner_smul_left, Complex.conj_ofReal] at h
  exact h

end Physical

section Counts
variable {H : Hilbert} (S : Sectors H) {J : Type*} [DecidableEq J]
  (band : J → Set Space3) (hb : ∀ j, MeasurableSet (band j))

/-- Simultaneous original annular count covariance for one divided
physical removal and its adjoint. The active count changes once;
every spectator count is retained, including spectator modes in
the active annulus. -/
theorem responseCalibration_divided_ladder_original_counts
    (j₀ : J) (n : J → ℕ) (m : ℕ) (r : ℝ) {f : Amp} (hf : Amplitude f)
    (hs : ∀ᵐ k ∂volume, k ∉ band j₀ → f k = 0)
    (hd : ∀ j ≠ j₀, ∀ᵐ k ∂volume, k ∈ band j → f k = 0)
    (b : Space3) (x y : H.E)
    (hx : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P
      {((n j + if j = j₀ then 1 else 0 : ℕ) : ℝ)} x = x)
    (hy : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P
      {(n j : ℝ)} y = y) :
    let A := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hf b)
    ∀ j,
      ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P
        {(n j : ℝ)} ((r⁻¹ : ℝ) • A x) = (r⁻¹ : ℝ) • A x ∧
      ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P
        {((n j + if j = j₀ then 1 else 0 : ℕ) : ℝ)} ((r⁻¹ : ℝ) • A.adjoint y) =
        (r⁻¹ : ℝ) • A.adjoint y := by
  intro A j
  let P := ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P
  let Q : Set ℝ := {((n j + if j = j₀ then 1 else 0 : ℕ) : ℝ)}
  change P {(n j : ℝ)} ((r⁻¹ : ℝ) • A x) = _ ∧ P Q ((r⁻¹ : ℝ) • A.adjoint y) = _
  have hA : A.comp (P Q) = (P {(n j : ℝ)}).comp A := by
    by_cases h : j = j₀
    · subst j
      have hshift : ((fun s : ℝ => 1 + s) ⁻¹' Q) = {(n j₀ : ℝ)} := by
        ext t
        simp only [Q, ite_true, Set.mem_preimage, Set.mem_singleton_iff, Nat.cast_add, Nat.cast_one]
        constructor <;> intro ht <;> linarith
      have hcov := relativeEntry_countAnnihilation_band_event S (hb j₀) m
        (relativeEntry_countProbe_memLp hf b) (relativeEntry_countProbe_band_support hs b)
        (A := Q) (measurableSet_singleton _)
      change A.comp (P Q) = (P ((fun s : ℝ => 1 + s) ⁻¹' Q)).comp A at hcov
      rwa [hshift] at hcov
    · have hQ : Q = {(n j : ℝ)} := by simp [Q, h]
      have hK : ∀ᵐ a ∂dm 1, a.1 0 ∈ band j → relativeEntry_countProbe f b a = 0 := by
        have hcompl : ∀ᵐ k ∂volume, k ∉ (band j)ᶜ → f k = 0 := by
          simpa only [mem_compl_iff, not_not] using hd j h
        simpa only [mem_compl_iff, not_not] using relativeEntry_countProbe_band_support hcompl b
      rw [hQ]
      exact relativeEntry_countAnnihilation_spectator_event S (hb j) m
        (relativeEntry_countProbe_memLp hf b) hK (measurableSet_singleton _)
  have hD := congrArg ContinuousLinearMap.adjoint hA
  have hP (U : Set ℝ) (hU : MeasurableSet U) : (P U).adjoint = P U :=
    (((relativeEntry_countBandNumber (band j) (hb j)).spectral S).symm U hU).adjoint_eq
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hP Q (measurableSet_singleton _), hP _ (measurableSet_singleton _)] at hD
  constructor
  · change P {(n j : ℝ)} (((r⁻¹ : ℝ) : ℂ) • A x) = ((r⁻¹ : ℝ) : ℂ) • A x
    rw [map_smul]
    exact congrArg (((r⁻¹ : ℝ) : ℂ) • ·) ((DFunLike.congr_fun hA x).symm.trans (congrArg A (hx j)))
  · change P Q (((r⁻¹ : ℝ) : ℂ) • A.adjoint y) = ((r⁻¹ : ℝ) : ℂ) • A.adjoint y
    rw [map_smul]
    exact congrArg (((r⁻¹ : ℝ) : ℂ) • ·) ((DFunLike.congr_fun hD y).trans (congrArg A.adjoint (hy j)))

end Counts
end QG.Scalar.Fields
