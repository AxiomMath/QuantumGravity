import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOriginalSector
import Mathlib.Data.Finset.Preimage
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Full removal arrays indexed by the original annular modes. -/

noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

variable {J : Type*} {I : J → Type*} {H : Hilbert} (S : Sectors H)
  (e : ∀ j, I j → Amp) (he : ∀ j a, Amplitude (e j a))

/-- The divided creator word uses the original total sector and only the
listed physical amplitudes. Its definition is independent of a finite basis
enumeration or any further modes used in its estimate. -/
def responseCalibrationIndexedCreateWord (m : ℕ) (r : ℝ) : List (Σ j, I j) → Op H
  | [] => countNumberSector S m
  | a :: as => (((r⁻¹ : ℝ) : ℂ) • (relativeEntry_countAnnihilation S (m + as.length)
      (relativeEntry_countProbe_memLp (he a.1 a.2) 0)).adjoint).comp
      (responseCalibrationIndexedCreateWord m r as)

private theorem createWord_reindex (dim : J → ℕ) (τ : ∀ j, Fin (dim j) → I j)
    {d : ℕ} (ρ : (Σ j, Fin (dim j)) ≃ Fin d) (m : ℕ) (r : ℝ)
    (L : List (Σ j, Fin (dim j))) :
    let f := fun k => e (ρ.symm k).1 (τ _ (ρ.symm k).2)
    let hf := fun k => he _ (τ _ (ρ.symm k).2)
    responseCalibrationCreateWord dim S f hf ρ m r L =
      responseCalibrationIndexedCreateWord S e he m r (L.map fun a => ⟨a.1, τ _ a.2⟩) := by
  intro f hf
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [responseCalibrationCreateWord, List.map_cons, responseCalibrationIndexedCreateWord,
      List.length_map, ih]
    have h : f (ρ a) = e a.1 (τ a.1 a.2) := by
      unfold f
      rw [ρ.symm_apply_apply]
    have hA (b c : Amp) (hb : Amplitude b) (hc : Amplitude c) (h : b = c) :
        relativeEntry_countAnnihilation S (m + as.length) (relativeEntry_countProbe_memLp hb 0) =
          relativeEntry_countAnnihilation S (m + as.length) (relativeEntry_countProbe_memLp hc 0) := by
      subst c
      rfl
    congr 3
    exact hA _ _ (hf (ρ a)) (he _ _) h

variable [Fintype J] [DecidableEq J]
  (ho : ∀ a b : Σ j, I j, pairAmp (e a.1 a.2) (e b.1 b.2) = if a = b then 1 else 0)
  (band : J → Set Space3) (hb : ∀ j, MeasurableSet (band j))
  (hs : ∀ j (a : I j), ∀ᵐ p ∂volume, p ∉ band j → e j a p = 0)
  (hd : ∀ j k, j ≠ k → Disjoint (band j) (band k))

include ho hs hd in
private theorem indexed_removal_partial_sum_le {k : ℕ} (P : Fin k → J)
    (m : ℕ) (r : ℝ) (n : J → ℕ) (x : H.E)
    (hm : countNumberSector S (m+k) x = x)
    (hn : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n j : ℝ)} x = x)
    (R : Finset (∀ i, I (P i))) :
    let U (a : ∀ i, I (P i)) := (responseCalibrationIndexedCreateWord S e he m r
      (List.ofFn fun i => ⟨P i, a i⟩)).adjoint x
    (∑ a ∈ R, ‖U a‖^2) ≤ (∏ i, (n (P i) : ℝ) / r^2) * ‖x‖^2 := by
  classical
  intro U
  let D : Finset (Σ j, I j) := R.biUnion fun a => Finset.univ.image fun i => ⟨P i, a i⟩
  let T (j : J) := D.preimage (Sigma.mk j) sigma_mk_injective.injOn
  let dim (j : J) := (T j).card
  let σ (j : J) : Fin (dim j) ≃ ↥(T j) := (T j).equivFin.symm
  let τ (j : J) (a : Fin (dim j)) := (σ j a).val
  let ρ := Fintype.equivFin (Σ j, Fin (dim j))
  let f (k : Fin (Fintype.card (Σ j, Fin (dim j)))) := e (ρ.symm k).1 (τ _ (ρ.symm k).2)
  let hf (k : Fin (Fintype.card (Σ j, Fin (dim j)))) := he (ρ.symm k).1 (τ _ (ρ.symm k).2)
  let embed (a : Σ j, Fin (dim j)) : Σ j, I j := ⟨a.1, τ _ a.2⟩
  have hEmb : Function.Injective embed := by
    rintro ⟨j,a⟩ ⟨j',a'⟩ h
    have hj : j = j' := congrArg Sigma.fst h
    subst j'
    apply congrArg (Sigma.mk j)
    apply (σ j).injective
    apply Subtype.ext
    exact sigma_mk_injective h
  have hof (a b : Fin (Fintype.card (Σ j, Fin (dim j)))) :
      pairAmp (f a) (f b) = if a = b then 1 else 0 := by
    change pairAmp (e (embed (ρ.symm a)).1 (embed (ρ.symm a)).2)
      (e (embed (ρ.symm b)).1 (embed (ρ.symm b)).2) = _
    simp only [ho, hEmb.eq_iff, ρ.symm.injective.eq_iff]
  have hsf (j : J) (a : Fin (dim j)) : ∀ᵐ p ∂volume, p ∉ band j → f (ρ ⟨j,a⟩) p = 0 := by
    unfold f
    rw [ρ.symm_apply_apply]
    exact hs j (τ j a)
  have hT (a : ↥R) (i : Fin k) : a.val i ∈ T (P i) := by
    change a.val i ∈ D.preimage _ _
    rw [Finset.mem_preimage]
    exact Finset.mem_biUnion.mpr ⟨a.val, a.property, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let φ (a : ↥R) : ResponseCalibrationModeChoices dim P := fun i => (σ _).symm ⟨a.val i, hT a i⟩
  have hφ (a : ↥R) (i : Fin k) : τ _ (φ a i) = a.val i := by
    simp only [τ, φ, Equiv.apply_symm_apply]
  have hInj : Function.Injective φ := by
    intro a b h
    apply Subtype.ext
    funext i
    rw [← hφ a i, ← hφ b i, h]
  let U₀ (a : ResponseCalibrationModeChoices dim P) :=
    (responseCalibrationCreateWord dim S f hf ρ m r (responseCalibrationAssignedWord dim P a)).adjoint x
  have hU (a : ↥R) : U₀ (φ a) = U a.val := by
    unfold U₀ U
    have h := createWord_reindex S e he dim τ ρ m r (responseCalibrationAssignedWord dim P (φ a))
    dsimp only at h
    rw [h]
    have hL : (responseCalibrationAssignedWord dim P (φ a)).map (fun a => ⟨a.1, τ _ a.2⟩) =
        List.ofFn (fun i => (⟨P i, a.val i⟩ : Σ j, I j)) := by
      rw [responseCalibrationAssignedWord, List.map_ofFn]
      congr 1
      funext i
      change (⟨P i, τ _ (φ a i)⟩ : Σ j, I j) = ⟨P i, a.val i⟩
      rw [hφ]
    rw [hL]
  calc
    _ = ∑ a ∈ R.attach, ‖U₀ (φ a)‖^2 := by
      simp only [hU]
      exact (Finset.sum_attach R fun a => ‖U a‖^2).symm
    _ = ∑ a ∈ R.attach.image φ, ‖U₀ a‖^2 := by
      rw [Finset.sum_image hInj.injOn]
    _ ≤ ∑ a, ‖U₀ a‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => sq_nonneg _
    _ ≤ _ := responseCalibration_original_removal_array_le dim S f hf hof ρ band hb hsf hd P m r n x hm hn

include ho hs hd in
/-- The full indexed removal array belongs to squared-summable Hilbert
space with the original normalized annular count price. -/
theorem responseCalibration_indexed_removal_array_le {k : ℕ} (P : Fin k → J)
    (m : ℕ) (r : ℝ) (n : J → ℕ) (x : H.E)
    (hm : countNumberSector S (m+k) x = x)
    (hn : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n j : ℝ)} x = x) :
    let U (a : ∀ i, I (P i)) := (responseCalibrationIndexedCreateWord S e he m r
      (List.ofFn fun i => ⟨P i, a i⟩)).adjoint x
    (Summable fun a => ‖U a‖^2) ∧ (∑' a, ‖U a‖^2) ≤ (∏ i, (n (P i) : ℝ) / r^2) * ‖x‖^2 := by
  intro U
  have h := indexed_removal_partial_sum_le S e he ho band hb hs hd P m r n x hm hn
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) h, Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) h⟩

end QG.Scalar.Fields
