import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndMomentumDecay
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorConserved

/-! Canonical end and conserved charges for the same signed harmonic slab. -/

noncomputable section
open Set QG.ScalarModel QG.Canonical
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge Lab

open private carrierExteriorField_contDiffOn from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted

/-- A smooth signed harmonic slab with sharp Cauchy ends is a canonical
flight carrying its entrance four-vector. The Cauchy weights apply
only to words with at most one time index. -/
theorem exists_carrierFlight_of_sharp_cauchy (c : Constants) (a b : ℝ) :
    ∃ ε > 0, ∀ {F : Development} {I : Set ℝ}, IsOpen I → Icc a b ⊆ I →
      (∀ (n : ℕ) i j, ContDiffOn ℝ (n : ℕ∞ω) (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      (∀ n : ℕ, ContDiffOn ℝ (n : ℕ∞ω) F.2 (I ×ˢ (univ : Set Space3))) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      SmoothSlab c F (Icc a b) →
      ∀ {B τ : ℝ} {P : Four}, 0 ≤ B → τ ∈ Icc a b →
      (∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ 3 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ B) →
      (∀ n : ℕ, ∃ C ≥ 0, ∀ x j (L : List Index), L.length ≤ n → L.count 0 ≤ 1 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ (L.length+1)) →
      EndCharge c F τ P → Flight c F (Icc a b) P := by
  obtain ⟨ε₀,hε₀,hWeights⟩ := exists_carrierExterior_all_sharp_jets_of_cauchy c a b
  obtain ⟨ε₁,hε₁,hMom⟩ := exists_carrierMomenta_decays c
  obtain ⟨ε₂,hε₂,hConserved⟩ := exists_carrierEndCharge_of_sharp_cauchy c a b
  refine ⟨min ε₀ (min ε₁ ε₂),lt_min hε₀ (lt_min hε₁ hε₂),?_⟩
  intro F I hI hClosed hg hφ hSym hGauge hEq hSmall hSlab B τ P hB hτ hCap hCauchy hP
  have hW := hWeights hI hClosed hg hφ hSym hGauge hEq
    (fun p hp => (hSmall p hp).trans_le (min_le_left ..)) hB hτ hCap hCauchy
  have hD := hMom hI hClosed hg hφ
    (fun p hp => (hSmall p hp).trans_le ((min_le_right ..).trans (min_le_left ..))) hW
  obtain ⟨C,hC,hWords⟩ := hCauchy 4
  refine
    { toSmoothSlab := hSlab
      harmonic := fun p hp => hGauge p (hClosed hp)
      endMetric := fun t ht i j => ?_
      endMomentum := fun t ht => (hD t ht).1
      matter := fun t ht => ⟨?_,(hD t ht).2⟩
      conserved := hConserved hI hClosed (hg 5) (hφ 5) hSym hGauge hEq
        (fun p hp => (hSmall p hp).trans_le ((min_le_right ..).trans (min_le_right ..)))
        hB hC hτ (fun t ht x j L hL hn => hCap t ht x j L hL (by omega)) hWords hP }
  · apply carrierSlice_decays_of_words (f := carrierField F (.inl (i,j)))
      (hI.prod isOpen_univ) (fun x => ⟨hClosed ht,mem_univ x⟩) 1
      (fun n => carrierExteriorField_contDiffOn (hg n) (hφ n) _)
    intro n
    obtain ⟨A,hA,hRows⟩ := hW n
    exact ⟨A,hA,fun x L hL => by simpa only [hL] using hRows t ht x (.inl (i,j)) L hL.le⟩
  · apply carrierSlice_decays_of_words (f := carrierField F (.inr ()))
      (hI.prod isOpen_univ) (fun x => ⟨hClosed ht,mem_univ x⟩) 1
      (fun n => carrierExteriorField_contDiffOn (hg n) (hφ n) _)
    intro n
    obtain ⟨A,hA,hRows⟩ := hW n
    exact ⟨A,hA,fun x L hL => by simpa only [hL] using hRows t ht x (.inr ()) L hL.le⟩

end QG.Scalar.Geometry.AuxiliaryPrice
