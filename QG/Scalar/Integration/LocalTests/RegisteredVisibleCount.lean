import QG.Scalar.Integration.LocalTests.RegisteredVisibleSlices
import QG.Scalar.Fields.Occupation.FockSector

/-! The total number cutoff of a regional Fock product. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Canonical.BH.Driven
open QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private shellParts shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave

set_option autoImplicit false
set_option maxHeartbeats 1000000

private abbrev number := ShellObservable.number.spectral completedSectors

private theorem number_singleton_wave (u : completedHilbert.E) (a k : ℕ) :
    ∀ᵐ p ∂volume, completedSectors.wave a (number.P {(k : ℝ)} u) p =
      if a = k then completedSectors.wave a u p else 0 := by
  filter_upwards [ShellObservable.number.spectral_event completedSectors {(k : ℝ)}
    (measurableSet_singleton _) a u] with p hp
  have h : ShellObservable.number.value a p ∈ ({(k : ℝ)} : Set ℝ) ↔ a = k := by
    simp only [ShellObservable.number, mem_singleton_iff, Nat.cast_inj]
  simpa only [h] using hp

private theorem number_iic_wave (u : completedHilbert.E) (b N : ℕ) :
    ∀ᵐ p ∂volume, completedSectors.wave b (number.P (Iic (N : ℝ)) u) p =
      if b ≤ N then completedSectors.wave b u p else 0 := by
  filter_upwards [ShellObservable.number.spectral_event completedSectors (Iic (N : ℝ))
    measurableSet_Iic b u] with p hp
  have h : ShellObservable.number.value b p ∈ Iic (N : ℝ) ↔ b ≤ N := by
    simp only [ShellObservable.number, mem_Iic, Nat.cast_le]
  simpa only [h] using hp

private abbrev split_eq {m : ℕ} (l : Fin (m+1)) : l.val + (m-l.val) = m :=
  Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt)

private def occupationTerm (c : Constants) (v w : (base c).H.E) {m : ℕ}
    (p : Shell m) (σ : Spins m) (l : Fin (m+1)) : ℂ :=
  (Real.sqrt (m.choose l.val) : ℂ) / m.factorial *
    ∑ π : Equiv.Perm (Fin m),
      (base c).F.wave l.val v (shellParts (split_eq l) π p).1
          (σ ∘ π ∘ Fin.cast (split_eq l) ∘ Fin.castAdd (m-l.val)) *
        (base c).F.wave (m-l.val) w (shellParts (split_eq l) π p).2
          (σ ∘ π ∘ Fin.cast (split_eq l) ∘ Fin.natAdd l.val)

private theorem tensorWave_slices (c : Constants) (v w : (base c).H.E) (n m : ℕ) (k : Fin (n+1)) :
    tensorWave (x := base c) (number.P {(k.val : ℝ)} v) (number.P (Iic ((n-k.val : ℕ) : ℝ)) w) m
      =ᵐ[volume] fun p σ => ∑ l : Fin (m+1),
        if l.val = k.val ∧ m-l.val ≤ n-k.val then occupationTerm c v w p σ l else 0 := by
  let v₀ : (base c).H.E := number.P {(k.val : ℝ)} v
  let w₀ : (base c).H.E := number.P (Iic ((n-k.val : ℕ) : ℝ)) w
  have hLeft (l : Fin (m+1)) (π : Equiv.Perm (Fin m)) : ∀ᵐ p : Shell m ∂volume,
      (base c).F.wave l.val v₀ (shellParts (split_eq l) π p).1 =
        if l.val = k.val then (base c).F.wave l.val v (shellParts (split_eq l) π p).1 else 0 := by
    exact (shellParts_preserving (split_eq l) π).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae (number_singleton_wave v l.val k.val))
  have hRight (l : Fin (m+1)) (π : Equiv.Perm (Fin m)) : ∀ᵐ p : Shell m ∂volume,
      (base c).F.wave (m-l.val) w₀ (shellParts (split_eq l) π p).2 =
        if m-l.val ≤ n-k.val then (base c).F.wave (m-l.val) w (shellParts (split_eq l) π p).2 else 0 := by
    exact (shellParts_preserving (split_eq l) π).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae (number_iic_wave w (m-l.val) (n-k.val)))
  filter_upwards [ae_all_iff.mpr fun l => ae_all_iff.mpr (hLeft l),
    ae_all_iff.mpr fun l => ae_all_iff.mpr (hRight l)] with p hpLeft hpRight
  funext σ
  change (∑ l, occupationTerm c v₀ w₀ p σ l) = _
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [occupationTerm, hpLeft l, hpRight l]
  by_cases hlr : l.val = k.val ∧ m-l.val ≤ n-k.val
  · rw [ite_eq_left hlr]
    simp only [ite_eq_left hlr.1, ite_eq_left hlr.2]
  · rw [ite_eq_right hlr]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun π _ => ?_
    by_cases hl : l.val = k.val
    · have hr : ¬m-l.val ≤ n-k.val := fun hr => hlr ⟨hl, hr⟩
      simp only [ite_eq_right hr, Pi.zero_apply, mul_zero]
    · simp only [ite_eq_right hl, Pi.zero_apply, zero_mul]

private theorem sum_occupation_masks (n m : ℕ) (T : Fin (m+1) → ℂ) :
    (∑ k : Fin (n+1), ∑ l : Fin (m+1),
      if l.val = k.val ∧ m-l.val ≤ n-k.val then T l else 0) =
      if m ≤ n then ∑ l, T l else 0 := by
  rw [Finset.sum_comm]
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm]
    refine Finset.sum_congr rfl fun l _ => ?_
    let k₀ : Fin (n+1) := ⟨l.val, by have := l.isLt; omega⟩
    rw [Finset.sum_eq_single k₀]
    · exact ite_eq_left ⟨rfl, Nat.sub_le_sub_right hm l.val⟩
    · intro k _ hk
      exact ite_eq_right (fun he => hk (Fin.ext he.1.symm))
    · simp
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => ite_eq_right ?_
    intro hk
    have hl := l.isLt
    have hkn := k.isLt
    omega

/-- Keep exact count `k` outside the region and all counts through `n-k` inside. -/
theorem join_count {c : Constants} {V : Set Space3} {v w : (base c).H.E}
    (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w) (n : ℕ) :
    (base c).F.number.P (Iic (n : ℝ)) (join hV hv hw) =
      ∑ k : Fin (n+1), join hV
        (inRegion_project hv ShellObservable.number (measurableSet_singleton (k.val : ℝ)))
        (inRegion_project hw ShellObservable.number (S := Iic ((n-k.val : ℕ) : ℝ)) measurableSet_Iic) := by
  let u (k : Fin (n+1)) : completedHilbert.E := join hV
    (inRegion_project hv ShellObservable.number (measurableSet_singleton (k.val : ℝ)))
    (inRegion_project hw ShellObservable.number (S := Iic ((n-k.val : ℕ) : ℝ)) measurableSet_Iic)
  let z : completedHilbert.E := join hV hv hw
  change number.P (Iic (n : ℝ)) z = ∑ k, u k
  apply completedSectors.ext
  intro m
  have hJoin : completedSectors.wave m z =ᵐ[volume] tensorWave (x := base c) v w m :=
    join_wave hV hv hw m
  have hPieces (k : Fin (n+1)) : completedSectors.wave m (u k) =ᵐ[volume] fun p σ =>
      ∑ l : Fin (m+1), if l.val = k.val ∧ m-l.val ≤ n-k.val then occupationTerm c v w p σ l else 0 :=
    (join_wave hV (inRegion_project hv ShellObservable.number (measurableSet_singleton (k.val : ℝ)))
      (inRegion_project hw ShellObservable.number (S := Iic ((n-k.val : ℕ) : ℝ)) measurableSet_Iic) m).trans
        (tensorWave_slices c v w n m k)
  filter_upwards [number_iic_wave z m n, hJoin, Fields.wave_sum completedSectors Finset.univ u m,
    ae_all_iff.mpr hPieces] with p hp hJoin hSum hPieces
  funext σ
  rw [hp, hSum]
  simp only [Finset.sum_apply, hPieces, ite_apply, hJoin, Pi.zero_apply]
  exact (sum_occupation_masks n m (occupationTerm c v w p σ)).symm


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
