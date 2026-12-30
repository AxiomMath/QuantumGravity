import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferFirstAnnular
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferAuxiliaryEnd

/-! The reopened graph has a sharp inverse-distance end after two annular estimates. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private dilatedBallValueL4_of_value
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay
open private reopenedSpatialDecayOfBallValue from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferFirstAnnular

private theorem reopenedOffer_pointwiseBackground {c : Constants} {v : CarrierData}
    {Z : Development} {t R B : ℝ}
    (hB : 0 ≤ B) (hBack : ∀ r x, R ≤ r → (1 / 2 : ℝ) ≤ ‖x‖ →
      ReopenedOfferAnnularBackground c v Z t r x (B / r)) :
    let H₀ := fun y => offerDensityValues Z (t,y)
    let D₀ := fun y => offerDensityRates c Z (t,y)
    let Hb := fun y => (H₀ y).shiftBy (restartFreeValueIncrement c v y) 1
    let Db := fun y => (D₀ y).shiftBy (restartFreeRateIncrement c v y) 1
    ∀ y : Space3, 1 ≤ ‖y‖ → R ≤ ‖y‖ →
      ‖densityValuePerturbation (H₀ y)‖ ≤ B * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ‖densityValuePerturbation (Hb y)‖ ≤ B * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ∀ i, ‖(D₀ y).entry i‖ ≤ B * ‖y‖ ^ (-3 / 2 : ℝ) ∧
        ‖(Db y).entry i‖ ≤ B * ‖y‖ ^ (-3 / 2 : ℝ) := by
  intro H₀ D₀ Hb Db y hy₁ hy
  let r := ‖y‖
  let x := r⁻¹ • y
  have hr : 0 < r := zero_lt_one.trans_le hy₁
  have hx : ‖x‖ = 1 := by
    rw [show x = r⁻¹ • y from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hxy : r • x = y := by simp [x,smul_smul,mul_inv_cancel₀ hr.ne']
  have h := hBack r x hy (by rw [hx]; norm_num)
  let f (H : Space3 → DensityValues) := fun p => densityValuePerturbation (H (r • p))
  let g (D : Space3 → DensityRates) := fun p => scaleRates r (D (r • p))
  have hH : ∀ H ∈ ({H₀,Hb} : Set (Space3 → DensityValues)),
      ‖densityValuePerturbation (H y)‖ ≤ B * r ^ (-1 / 2 : ℝ) := by
    intro H hmem
    have hm : f H ∈ ({f H₀,f Hb} : Set (Space3 → ValueCoordinates)) := by
      rcases Set.mem_insert_iff.mp hmem with he | he
      · rw [he]; exact Set.mem_insert _ _
      · rw [Set.mem_singleton_iff.mp he]; exact Set.mem_insert_of_mem _ rfl
    have hh := (h.1 (f H) hm).2.1
    change ‖densityValuePerturbation (H (r • x))‖ ≤ _ at hh
    rw [hxy] at hh
    refine hh.trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy₁ (by norm_num)) hB
  have hD : ∀ D ∈ ({D₀,Db} : Set (Space3 → DensityRates)), ∀ i,
      ‖(D y).entry i‖ ≤ B * r ^ (-3 / 2 : ℝ) := by
    intro D hmem i
    have hm : g D ∈ ({g D₀,g Db} : Set (Space3 → DensityRates)) := by
      rcases Set.mem_insert_iff.mp hmem with he | he
      · rw [he]; exact Set.mem_insert _ _
      · rw [Set.mem_singleton_iff.mp he]; exact Set.mem_insert_of_mem _ rfl
    have hh := (h.2 (g D) hm i).2.1
    change ‖(scaleRates r (D (r • x))).entry i‖ ≤ _ at hh
    rw [hxy, DensityRates.entry_scaleRates, norm_mul, Real.norm_of_nonneg hr.le] at hh
    apply le_of_mul_le_mul_left _ hr
    calc
      r * ‖(D y).entry i‖ ≤ B / r := hh
      _ = B * r ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ B * r ^ ((1 : ℝ) + (-3 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy₁ (by norm_num)) hB
      _ = r * (B * r ^ (-3 / 2 : ℝ)) := by rw [Real.rpow_add hr, Real.rpow_one]; ring
  exact ⟨hH H₀ (Set.mem_insert _ _), hH Hb (Set.mem_insert_of_mem _ rfl), fun i =>
    ⟨hD D₀ (Set.mem_insert _ _) i,hD Db (Set.mem_insert_of_mem _ rfl) i⟩⟩

/-- For each fixed admitted phase the correction on the original reopened
Fourier graph has inverse-distance values and inverse-square first spatial
derivatives. The constants are uniform over the exterior of that slice. -/
theorem CarrierOfferFourierReopening.auxiliary_sharp_end {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (F : CarrierOfferFourierReopening c S Q η κ J v Z t) (hJ : J < (∞ : ℝ≥0∞))
    (hv : RestartInput S ξ v) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    {Rback B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hBack : ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1 / 2 : ℝ) ≤ ‖x‖ →
      ReopenedOfferAnnularBackground c v (Z θ) t r x (B₀ / r)) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (x : Space3), R ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot (F.auxiliary θ) j x‖ ≤ C / ‖x‖ ∧
        ∀ i, ‖partialD (auxiliarySlot (F.auxiliary θ) j) i x‖ ≤ C / ‖x‖ ^ 2 := by
  have hend j := (F.auxiliary_spatial_energy θ j).1
  have hSix j := (F.auxiliary_spatial_energy θ j).2.1
  obtain ⟨R,P,_,hR,hP,_,hFirst,_⟩ :=
    reopenedOffer_firstAnnularDecay hv F.auxiliary_regular F.residual θ hOld hend hSix hB₀ hBack
  let M := max R Rback
  have hM : 1 ≤ M := hR.trans (le_max_left _ _)
  obtain ⟨T,D,_,hD,hSharp⟩ := F.auxiliary_sharp_values hJ hv θ hOld hM hB₀ hP
    (fun y hy => reopenedOffer_pointwiseBackground hB₀ hBack y (hM.trans hy)
      ((le_max_right _ _).trans hy))
    (fun y hy => hFirst y ((le_max_left _ _).trans hy))
  have ha (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (F.auxiliary θ) j) :=
    (F.auxiliary_regular θ j).of_le (by decide)
  obtain ⟨R₁,V,hR₁,hV,hVal⟩ :=
    dilatedBallValueL4_of_value (fun j => (ha j).continuous) hD hSharp
  obtain ⟨R₂,H,hR₂,hH,hHess⟩ := reopenedOffer_annular_hessian_L4_of_ballValue
    hv F.auxiliary_regular F.residual θ hOld hend hB₀ hBack (p := -1) le_rfl hR₁ hV hVal
  obtain ⟨C,hC,hPoint⟩ := reopenedSpatialDecayOfBallValue ha (hR₁.trans hR₂) hV hH
    (fun r z hr hz => hVal r z (hR₂.trans hr) hz) hHess
  refine ⟨R₂,C,hR₁.trans hR₂,hC,fun y hy j => ?_⟩
  simpa only [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg (norm_nonneg y),
    Real.rpow_one, Real.rpow_two, div_eq_mul_inv] using hPoint y hy j

end QG.Scalar.Geometry.AuxiliaryPrice
