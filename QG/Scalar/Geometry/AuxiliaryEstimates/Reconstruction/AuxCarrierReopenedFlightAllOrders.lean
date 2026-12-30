import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedCauchyAllOrders

/-! The charged canonical flight on the same glued reopened solution. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private carrierExteriorField_contDiffOn
  from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted

/-- The smooth glued development has its canonical flight with the
same four-vector as the charged Fourier entrance. -/
theorem exists_carrierReopened_flight_of_smooth_glued (c : Constants) (a b : ℝ) :
    ∃ ε > 0, ∀ {S Q η κ ξ t ρ : ℝ} {J V W : ℝ≥0∞} {v : CarrierData} {Z F : ℝ → Development},
      ∀ (A : CarrierOfferFourierReopening c S Q η κ J v Z t), J < (∞ : ℝ≥0∞) →
      RestartInput S ξ v →
      (∀ θ j, ContDiff ℝ (∞ : ℕ∞ω) (auxiliarySlot (A.auxiliary θ) j)) →
      ∀ (E : CarrierReopenedFourierEntrance c Q t (-1) v Z A.auxiliary V W),
      CarrierWholeSpaceSlab c ρ E.extension F → Icc a b ⊆ Ioo (-ρ) ρ → 0 ∈ Icc a b →
      ∀ (θ : ℝ) {I : Set ℝ} {p q : ScalarModel.Four}, Lab.Flight c (Z θ) I p → t ∈ I →
      RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
        (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)) →
      RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (A.auxiliary θ))
        (reopenedOfferRates c v (Z θ) t (A.auxiliary θ)) (reopenedOfferScalar v (Z θ) t) →
      (∀ (n : ℕ) i j, ContDiffOn ℝ (n : ℕ∞ω) (fun x => (F θ).1 x i j) (carrierSignedSlab ρ)) →
      (∀ (n : ℕ), ContDiffOn ℝ (n : ℕ∞ω) (F θ).2 (carrierSignedSlab ρ)) →
      (∀ p ∈ carrierSignedSlab ρ, ‖fun j => carrierField (F θ) j p‖ < ε) →
      ∀ B ≥ 0, (∀ s ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ 3 →
        ‖exteriorD4Word L (carrierField (F θ) j) (s,x)‖ ≤ B) →
      Lab.EndCharge c (E.extension θ) (-1) q → Lab.Flight c (F θ) (Icc a b) q := by
  obtain ⟨ε,hε,hFlight⟩ := exists_carrierFlight_of_sharp_cauchy c a b
  refine ⟨ε,hε,?_⟩
  intro S Q η κ ξ t ρ J V W v Z F A hJ hv hAux E hGlue hClosed hZero θ I p q hOldFlight ht hOld hNew
    hg hφ hSmall B hB hCap hCharge
  have hO := isOpen_carrierSignedSlab ρ
  have hSlice (x : Space3) : (0,x) ∈ carrierSignedSlab ρ := ⟨hClosed hZero, mem_univ _⟩
  have hMatch := hGlue.entrance θ
  have hJet := (E.jet θ).of_matchingJet hMatch
  have hCauchy (n : ℕ) := A.sharp_cauchy_end_all_orders hJ hv θ hOldFlight ht hOld hAux n
    hJet hO hSlice (carrierExteriorField_contDiffOn (hg (n+1)) (hφ (n+1)))
  have hEntranceCharge := E.endCharge_of_matchingJet hNew
    (fun x i j => (hg 1 i j).contDiffAt (hO.mem_nhds (hSlice x))) hMatch hCharge
  have hSym (p : ScalarModel.Four) (hp : p.1 ∈ Ioo (-ρ) ρ) : ((F θ).1 p).IsSymm := by
    obtain ⟨hPos,_,hAssemble,_,_⟩ := hGlue.adm θ p ⟨hp,mem_univ _⟩
    exact hAssemble.symm ▸ ADM.assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hPos.1)
  have hSlab : SmoothSlab c (F θ) (Icc a b) := by
    refine ⟨fun p hp i j n => (hg n i j).contDiffAt (hO.mem_nhds ⟨hClosed hp,mem_univ _⟩),
      fun p hp n => (hφ n).contDiffAt (hO.mem_nhds ⟨hClosed hp,mem_univ _⟩), ?_,
      fun p hp => hGlue.equation θ p ⟨hClosed hp,mem_univ _⟩⟩
    intro p hp
    obtain ⟨hPos,_,_,hDet,_⟩ := hGlue.adm θ p ⟨hClosed hp,mem_univ _⟩
    exact ⟨hSym p (hClosed hp),hPos,hDet⟩
  exact hFlight isOpen_Ioo hClosed hg hφ hSym
    (fun p hp => hGlue.harmonic θ p ⟨hp,mem_univ _⟩)
    (fun p hp => hGlue.reduced θ p ⟨hp,mem_univ _⟩)
    (fun p hp => hSmall p ⟨hp,mem_univ _⟩) hSlab hB hZero hCap hCauchy hEntranceCharge

end QG.Scalar.Geometry.AuxiliaryPrice
