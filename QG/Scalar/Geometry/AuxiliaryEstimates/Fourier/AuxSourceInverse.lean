import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceCoupled
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationSmoothness

/-! The existing flat inverse as a bounded linear map into the priced
graph, acting on the common Lebesgue densities of its two loads. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

local instance sourceInverseLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance sourceInverseLpTop : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩

abbrev ResidualSource := (AuxiliarySlot → ValueLoadSource) × (Axis → AuxiliarySlot → RateSource)

def residualSourceValue (s : ℕ) (u : ResidualSource) : AuxiliarySlot → ModeDensity :=
  fun j => valueLoadDensity s (u.1 j)

def residualSourceFlux (s : ℕ) (u : ResidualSource) : FluxModes :=
  fun i j => intersectionDensity s (u.2 i j)

theorem residualInverseModes_congr_ae (c : Constants) (Q : ℝ)
    {G G' : AuxiliarySlot → ModeDensity} {F F' : FluxModes}
    (hG : ∀ j l, G j l =ᵐ[volume] G' j l)
    (hF : ∀ i j l, F i j l =ᵐ[volume] F' i j l) (j : AuxiliarySlot) (l : ℤ) :
    residualInverseModes c Q G F j l =ᵐ[volume] residualInverseModes c Q G' F' j l := by
  have g := ae_all_iff.mpr (fun j => hG j l)
  have f := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hF i j l))
  filter_upwards [g, f] with k hg hf
  simp only [residualInverseModes, Pi.sub_apply, valueSolveModes, divergenceModes, symbolTupleOf, hg, hf]

private theorem residualInverseModes_smul (c : Constants) (Q : ℝ) (a : ℂ)
    (G : AuxiliarySlot → ModeDensity) (F : FluxModes) :
    residualInverseModes c Q (a • G) (a • F) = a • residualInverseModes c Q G F := by
  funext j l k
  rcases j with ⟨(_ | _), (_ | i)⟩ <;>
    simp only [residualInverseModes, valueSolveModes, divergenceModes, symbolSlot, vacuumAuxInverseSymbol,
      vacuumRotationInverse, scalarInverseSymbol, vectorInverseSymbol, frequencyProjection, frequencyDot,
      symbolTupleOf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] <;>
    ring

private def sourceInverseConstant (c : Constants) : ℝ≥0∞ :=
  residualValueInverseConstant c * 8 + residualFluxInverseConstant c * 24

private theorem sourceInverseConstant_finite (c : Constants) : sourceInverseConstant c < ∞ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (residualValueInverseConstant_lt_top c) (by simp),
    ENNReal.mul_lt_top (residualFluxInverseConstant_lt_top c) (by simp)⟩

private theorem sourceInverse_cost (s : ℕ) (c : Constants) (Q : ℝ) (u : ResidualSource) (j : AuxiliarySlot) :
    auxModeCost s Q (residualInverseModes c Q (residualSourceValue s u) (residualSourceFlux s u) j) ≤
      sourceInverseConstant c * ‖u‖ₑ := by
  have hVal (j : AuxiliarySlot) : ‖u.1 j‖ₑ ≤ ‖u‖ₑ :=
    enorm_le_iff_norm_le.mpr ((norm_le_pi_norm u.1 j).trans (norm_fst_le u))
  have hFlux (i : Axis) (j : AuxiliarySlot) : ‖u.2 i j‖ₑ ≤ ‖u‖ₑ :=
    enorm_le_iff_norm_le.mpr ((norm_le_pi_norm (u.2 i) j).trans ((norm_le_pi_norm u.2 i).trans (norm_snd_le u)))
  have hG {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p = 1 ∨ p = 2 ∨ p = (∞ : ℝ≥0∞)) :
      modeSourceNorm s p (tupleSourceMass (residualSourceValue s u)) ≤
        8 * ‖u‖ₑ :=
    modeSourceNorm_tupleSourceMass_le hp (fun j l => (valueLoadDensity_measurable s (u.1 j) l).aestronglyMeasurable)
      (fun j => (valueLoadDensity_price s (u.1 j) ht).trans (hVal j))
  have hF {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p = 1 ∨ p = 2) :
      modeSourceNorm s p (fluxSourceMass (residualSourceFlux s u)) ≤
        24 * ‖u‖ₑ := by
    apply modeSourceNorm_fluxSourceMass_le hp
      (fun i j l => (intersectionDensity_measurable s (u.2 i j) l).aestronglyMeasurable)
    intro i j
    rcases ht with rfl | rfl
    · exact (modeSourceNorm_intersectionDensity_le_one s (u.2 i j)).trans (hFlux i j)
    · exact (modeSourceNorm_intersectionDensity_le_second s (u.2 i j)).trans (hFlux i j)
  refine (residualInverseCost (c := c) (Q := Q) (s := s) (G := residualSourceValue s u)
    (F := residualSourceFlux s u) (fun j => valueLoadDensity_measurable s (u.1 j))
    (fun i j => intersectionDensity_measurable s (u.2 i j))
    (hG le_rfl (Or.inl rfl)) (hG (by norm_num) (Or.inr (Or.inl rfl)))
    (hG le_top (Or.inr (Or.inr rfl))) (hF le_rfl (Or.inl rfl))
    (hF (by norm_num) (Or.inr rfl)) j).trans_eq ?_
  simp only [sourceInverseConstant, add_mul, mul_assoc]

private theorem sourceInverse_finite (s : ℕ) (c : Constants) (Q : ℝ) (u : ResidualSource) (j : AuxiliarySlot) :
    auxModeCost s Q (residualInverseModes c Q (residualSourceValue s u) (residualSourceFlux s u) j) < ∞ :=
  (sourceInverse_cost s c Q u j).trans_lt (ENNReal.mul_lt_top (sourceInverseConstant_finite c) enorm_lt_top)

private def sourceInverse (s : ℕ) (c : Constants) (Q : ℝ) (u : ResidualSource) : AuxiliaryModeGraph Q :=
  residualInverseGraph c (residualSourceValue s u) (residualSourceFlux s u) (sourceInverse_finite s c Q u)

private theorem sourceInverse_density (s : ℕ) (c : Constants) (Q : ℝ) (u : ResidualSource)
    (j : AuxiliarySlot) (l : ℤ) : graphDensity s (sourceInverse s c Q u j) l =ᵐ[volume]
      residualInverseModes c Q (residualSourceValue s u) (residualSourceFlux s u) j l :=
  graphDensity_graphOfPrice (sourceInverse_finite s c Q u j) l

private theorem sourceInverse_sub (s : ℕ) (c : Constants) (Q : ℝ) (u v : ResidualSource) :
    sourceInverse s c Q (u - v) = sourceInverse s c Q u - sourceInverse s c Q v := by
  funext j
  apply modeGraph_eq_of_density_ae s
  intro l
  refine (sourceInverse_density s c Q (u - v) j l).trans ((residualInverseModes_congr_ae c Q
    (fun j l => sourceDensity_sub s (u.1 j).val.1.val.1 (v.1 j).val.1.val.1 l)
    (fun i j l => sourceDensity_sub s (u.2 i j).val.1 (v.2 i j).val.1 l) j l).trans ?_)
  change residualInverseModes c Q (residualSourceValue s u - residualSourceValue s v)
    (residualSourceFlux s u - residualSourceFlux s v) j l =ᵐ[volume] _
  rw [← residualInverseModes_sub]
  refine (((sourceInverse_density s c Q u j l).sub (sourceInverse_density s c Q v j l)).symm).trans ?_
  exact (graphDensity_sub s (sourceInverse s c Q u j) (sourceInverse s c Q v j) l).symm

private theorem sourceInverse_smul (s : ℕ) (c : Constants) (Q : ℝ) (a : ℂ) (u : ResidualSource) :
    sourceInverse s c Q (a • u) = a • sourceInverse s c Q u := by
  funext j
  apply modeGraph_eq_of_density_ae s
  intro l
  refine (sourceInverse_density s c Q (a • u) j l).trans ((residualInverseModes_congr_ae c Q
    (fun j l => sourceDensity_smul s a (u.1 j).val.1.val.1 l)
    (fun i j l => sourceDensity_smul s a (u.2 i j).val.1 l) j l).trans ?_)
  change residualInverseModes c Q (a • residualSourceValue s u) (a • residualSourceFlux s u) j l =ᵐ[volume] _
  rw [residualInverseModes_smul]
  filter_upwards [sourceInverse_density s c Q u j l,
    sourceDensity_smul s a (sourceInverse s c Q u j).val.1 l] with k h₁ h₂
  change a * residualInverseModes c Q (residualSourceValue s u) (residualSourceFlux s u) j l k =
    sourceDensity s (a • (sourceInverse s c Q u j).val.1) l k
  rw [h₂, ← h₁]
  rfl

private def sourceInverseLinear (s : ℕ) (c : Constants) (Q : ℝ) :
    ResidualSource →ₗ[ℂ] AuxiliaryModeGraph Q where
  toFun := sourceInverse s c Q
  map_add' u v := by
    have h := sourceInverse_sub s c Q (u + v) v
    have huv : u + v - v = u := add_sub_cancel_right u v
    exact sub_eq_iff_eq_add.mp (h.symm.trans (congrArg (sourceInverse s c Q) huv))
  map_smul' a u := by
    simpa only [RingHom.id_apply] using sourceInverse_smul s c Q a u

private theorem sourceInverseLinear_bound (s : ℕ) (c : Constants) (Q : ℝ) (u : ResidualSource) :
    ‖sourceInverseLinear s c Q u‖ ≤ (sourceInverseConstant c).toReal * ‖u‖ := by
  change ‖sourceInverse s c Q u‖ ≤ _
  have hb := ENNReal.mul_lt_top (sourceInverseConstant_finite c) (enorm_lt_top (x := u))
  have hn : ‖sourceInverse s c Q u‖ₑ ≤ sourceInverseConstant c * ‖u‖ₑ :=
    residualInverseGraph_norm_le c (sourceInverse_finite s c Q u) hb (sourceInverse_cost s c Q u)
  exact (ENNReal.toReal_mono hb.ne hn).trans_eq (by simp only [toReal_enorm, ENNReal.toReal_mul])

/-- The original Fourier inverse is bounded in the original auxiliary graph. -/
def residualSourceInverseCLM (s : ℕ) (c : Constants) (Q : ℝ) :
    ResidualSource →L[ℂ] AuxiliaryModeGraph Q where
  toLinearMap := sourceInverseLinear s c Q
  cont := AddMonoidHomClass.continuous_of_bound (sourceInverseLinear s c Q)
    (sourceInverseConstant c).toReal (sourceInverseLinear_bound s c Q)

theorem graphDensity_residualSourceInverseCLM (s : ℕ) (c : Constants) (Q : ℝ) (u : ResidualSource)
    (j : AuxiliarySlot) (l : ℤ) : graphDensity s (residualSourceInverseCLM s c Q u j) l =ᵐ[volume]
      residualInverseModes c Q (residualSourceValue s u) (residualSourceFlux s u) j l := by
  change graphDensity s (sourceInverse s c Q u j) l =ᵐ[volume] _
  exact sourceInverse_density s c Q u j l

end QG.Scalar.Geometry.AuxiliaryPrice
