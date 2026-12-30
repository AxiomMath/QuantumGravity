import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeFive

/-! Smoothness on the physical dates of the same glued cutoff limits. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open ADM

open private CarrierUncutEvolution.field_development from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices
open private fieldEq_physicalDates from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates

/-- The spatial centre of a point covers it with the common entrance radius. -/
theorem carrierConeRegion_own_centre {ρ : ℝ} {p : Four} (hp : p ∈ carrierSignedSlab ρ) :
    p ∈ carrierConeRegion ρ (5 * (1 + ρ) + 1) p.2 := by
  refine ⟨hp,?_⟩
  rw [dist_self]
  linarith [abs_lt.mpr hp.1]

private theorem carrierAtPhysicalDates_contDiffAt_of_patches
    {c : Constants} {Q ρ S Gmax CM CZ η : ℝ} {d : CarrierData} {a₀ : ℝ → Aux}
    {E : CarrierEntranceSlice c Q d a₀} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {F : ℝ → Development}
    (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η
      (5 * (1 + ρ) + 1) o)
    (hGerm : ∀ o θ p, p ∈ carrierConeRegion ρ (5 * (1 + ρ) + 1) o →
      (F θ).1 =ᶠ[𝓝 p] ((A o).evolution.development θ).1 ∧
      (F θ).2 =ᶠ[𝓝 p] ((A o).evolution.development θ).2)
    {n : ℕ∞ω} (hLocal : ∀ o θ j, ContDiffOn ℝ n ((A o).evolution.configurationField θ j)
      (carrierSignedSlab ρ))
    (θ : ℝ) (j : ReducedComponent) {p : Four} (hp : p + (1,0) ∈ carrierSignedSlab ρ) :
    ContDiffAt ℝ n (carrierField (carrierAtPhysicalDates (F θ)) j) p := by
  let q := p + ((1,0) : Four)
  obtain ⟨hg,hφ⟩ := hGerm q.2 θ q (carrierConeRegion_own_centre hp)
  have hField : carrierField (F θ) j =ᶠ[𝓝 q]
      carrierField ((A q.2).evolution.development θ) j := by
    filter_upwards [hg,hφ] with y hgy hφy
    cases j with
    | inl ij => exact congrArg (fun g : Tensor => g ij.1 ij.2 - flat4 ij.1 ij.2) hgy
    | inr u => exact hφy
  have hAt := (hLocal q.2 θ j).contDiffAt ((isOpen_carrierSignedSlab ρ).mem_nhds hp)
  rw [← CarrierUncutEvolution.field_development (A q.2).evolution θ j] at hAt
  have hShift : ContDiffAt ℝ n (fun y : Four => y + (1,0)) p :=
    contDiffAt_id.add contDiffAt_const
  have h := (hAt.congr_of_eventuallyEq hField).comp p hShift
  cases j <;> exact h

/-- All ordinary Fourier prices on the translated cutoff limits give
the canonical smooth slab on the original physical development. The
prices may depend on the centre and order. -/
theorem CarrierWholeSpaceSlab.physicalDates_smoothSlab_of_rate_prices
    {c : Constants} {Q ρ S Gmax CM CZ η : ℝ} {d : CarrierData} {a₀ : ℝ → Aux}
    {E : CarrierEntranceSlice c Q d a₀} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {F : ℝ → Development} (hF : CarrierWholeSpaceSlab c ρ E.development F)
    (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η
      (5 * (1 + ρ) + 1) o)
    (hGerm : ∀ o θ p, p ∈ carrierConeRegion ρ (5 * (1 + ρ) + 1) o →
      (F θ).1 =ᶠ[𝓝 p] ((A o).evolution.development θ).1 ∧
      (F θ).2 =ᶠ[𝓝 p] ((A o).evolution.development θ).2)
    (hPrice : ∀ (o : Space3) (s : ℕ), ∃ H : ℝ≥0∞, H < ⊤ ∧
      ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
        eLpNorm (cylinderWeightedMode s (fun l ξ => (A o).evolution.state t (.inr k) (l,ξ)))
          2 phaseFrequencyMeasure ≤ H)
    (θ : ℝ) {I : Set ℝ} (hI : ∀ t ∈ I, t + 1 ∈ Ioo (-ρ) ρ) :
    SmoothSlab c (carrierAtPhysicalDates (F θ)) I := by
  let Z := carrierAtPhysicalDates (F θ)
  have hShift {p : Four} (hp : p.1 ∈ I) : p + (1,0) ∈ carrierSignedSlab ρ :=
    ⟨hI _ hp,mem_univ _⟩
  have hLocal (o : Space3) (θ' : ℝ) (j : ReducedComponent) :
      ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) ((A o).evolution.configurationField θ' j) (carrierSignedSlab ρ) := by
    obtain ⟨_,_,h⟩ := (A o).comparison
    exact h.configuration_contDiffOn_infty (A o).conjugate (A o).gradient (hPrice o) θ' j
  have hReg {p : Four} (hp : p.1 ∈ I) (j : ReducedComponent) (k : ℕ) :
      ContDiffAt ℝ k (carrierField Z j) p :=
    (carrierAtPhysicalDates_contDiffAt_of_patches A hGerm hLocal θ j (hShift hp)).of_le (by simp)
  refine ⟨?_,fun p hp k => hReg hp (.inr ()) k,?_,?_⟩
  · intro p hp i j k
    simpa only [carrierField,Sum.elim_inl,sub_add_cancel] using
      (hReg hp (.inl (i,j)) k).add (contDiffAt_const (c := flat4 i j))
  · intro p hp
    obtain ⟨hPos,_,hAssemble,hDet,_⟩ := hF.adm θ _ (hShift hp)
    refine ⟨?_,hPos,hDet⟩
    change ((F θ).1 (p+(1,0))).IsSymm
    exact hAssemble.symm ▸ assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hPos.1)
  · intro p hp
    rw [fieldEq_physicalDates]
    exact hF.equation θ _ (hShift hp)

end QG.Scalar.Geometry.AuxiliaryPrice
