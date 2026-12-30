import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxRealGraph

/-! The normalized flat inverse on a complete real auxiliary graph. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

def residualValueInverseConstant (c : Constants) : ℝ≥0∞ :=
  ENNReal.ofReal (vacuumInverseConstant c) *
    ((1 + eLpNorm (nearInverse 2) 1 volume) + 6 * (1 + eLpNorm (nearInverse 1) 2 volume))

def residualFluxInverseConstant (c : Constants) : ℝ≥0∞ :=
  ENNReal.ofReal (vacuumInverseConstant c) * (7 + eLpNorm (nearInverse 1) 2 volume)

theorem residualValueInverseConstant_lt_top (c : Constants) : residualValueInverseConstant c < ∞ := by
  have h₁ := (memLp_one_iff_integrable.mpr nearInverse_two_integrable).eLpNorm_lt_top
  have h₂ := nearInverse_one_memLp.eLpNorm_lt_top
  unfold residualValueInverseConstant
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨by simp, h₁⟩,
    ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨by simp, h₂⟩)⟩)

theorem residualFluxInverseConstant_lt_top (c : Constants) : residualFluxInverseConstant c < ∞ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨by simp, nearInverse_one_memLp.eLpNorm_lt_top⟩)

private theorem auxModeCost_sub_le {s : ℕ} {Q : ℝ} (f g : ModeDensity) :
    auxModeCost s Q (f-g) ≤ auxModeCost s Q f + auxModeCost s Q g := by
  unfold auxModeCost
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro l
  let B (f : ModeDensity) := eLpNorm (weightedMode s f l) 1 volume
  let D (i : Axis) (f : ModeDensity) := eLpNorm (graphDerivative Q s f i l) 1 volume +
    eLpNorm (graphDerivative Q s f i l) 2 volume
  have he : weightedMode s (f-g) l = weightedMode s f l - weightedMode s g l := by
    funext k
    simp only [weightedMode, Pi.sub_apply, mul_sub]
  have hd (i : Axis) : graphDerivative Q s (f-g) i l =
      graphDerivative Q s f i l - graphDerivative Q s g i l := by
    funext k
    simp only [graphDerivative, he, Pi.sub_apply, mul_sub]
  have hB : B (f-g) ≤ B f + B g := by
    simp only [B, he]
    exact eLpNorm_sub_le le_rfl
  have hD (i : Axis) : D i (f-g) ≤ D i f + D i g := by
    simp only [D, hd]
    exact (add_le_add (eLpNorm_sub_le le_rfl) (eLpNorm_sub_le (by norm_num))).trans_eq (by ac_rfl)
  change B (f-g) + (∑ i, D i (f-g)) ≤ B f + (∑ i, D i f) + (B g + ∑ i, D i g)
  refine (add_le_add hB (Finset.sum_le_sum fun i _ => hD i)).trans_eq ?_
  rw [Finset.sum_add_distrib]
  ac_rfl

private theorem valueSolveModes_sub (c : Constants) (Q : ℝ) (f g : AuxiliarySlot → ModeDensity) :
    valueSolveModes c Q (f-g) = valueSolveModes c Q f - valueSolveModes c Q g := by
  funext j l k
  rcases j with ⟨(_ | _), (_ | i)⟩ <;>
    simp only [valueSolveModes, symbolSlot, vacuumAuxInverseSymbol, vacuumRotationInverse,
      scalarInverseSymbol, vectorInverseSymbol, frequencyProjection, frequencyDot, symbolTupleOf,
      Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div] <;> ring

private theorem divergenceModes_sub (Q : ℝ) (F F' : FluxModes) :
    divergenceModes Q (F-F') = divergenceModes Q F - divergenceModes Q F' := by
  funext j l k
  simp only [divergenceModes, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

def residualInverseModes (c : Constants) (Q : ℝ) (G : AuxiliarySlot → ModeDensity) (F : FluxModes) :
    AuxiliarySlot → ModeDensity :=
  valueSolveModes c Q (divergenceModes Q F) - valueSolveModes c Q G

theorem residualInverseModes_sub (c : Constants) (Q : ℝ) (G G' : AuxiliarySlot → ModeDensity) (F F' : FluxModes) :
    residualInverseModes c Q G F - residualInverseModes c Q G' F' =
      residualInverseModes c Q (G-G') (F-F') := by
  rw [residualInverseModes, residualInverseModes, residualInverseModes,
    divergenceModes_sub, valueSolveModes_sub, valueSolveModes_sub]
  abel

/-- The sign is (D\cdot F-G), the negative of the nonlinear weak residual. -/
theorem residualInverseModes_equation (c : Constants) (Q : ℝ) (G : AuxiliarySlot → ModeDensity) (F : FluxModes)
    (l : ℤ) (k : Space3) (hk : shiftedFrequency Q l k ≠ 0) :
    vacuumAuxSymbol c (shiftedFrequency Q l k)
      (symbolTupleOf (fun j => residualInverseModes c Q G F j l k)) =
      symbolTupleOf (fun j => divergenceModes Q F j l k - G j l k) := by
  rw [residualInverseModes, ← valueSolveModes_sub]
  exact valueSolveModes_equation c Q (divergenceModes Q F - G) l k hk

theorem residualInverseCost {c : Constants} {Q : ℝ} {s : ℕ} {G : AuxiliarySlot → ModeDensity} {F : FluxModes}
    {B A : ℝ≥0∞} (hG : ∀ j l, Measurable (G j l)) (hF : ∀ i j l, Measurable (F i j l))
    (hG₁ : modeSourceNorm s 1 (tupleSourceMass G) ≤ B)
    (hG₂ : modeSourceNorm s 2 (tupleSourceMass G) ≤ B)
    (hGInf : modeSourceNorm s ∞ (tupleSourceMass G) ≤ B)
    (hF₁ : modeSourceNorm s 1 (fluxSourceMass F) ≤ A)
    (hF₂ : modeSourceNorm s 2 (fluxSourceMass F) ≤ A)
    (j : AuxiliarySlot) :
    auxModeCost s Q (residualInverseModes c Q G F j) ≤
      residualValueInverseConstant c * B + residualFluxInverseConstant c * A := by
  have hC : 0 ≤ vacuumInverseConstant c := by unfold vacuumInverseConstant; positivity
  have hg := mode_value_source_inverse (s := s) (Q := Q)
    (fun l => (valueSolveModes_measurable c Q hG j l).aestronglyMeasurable)
    (fun l => (tupleSourceMass_measurable hG l).aestronglyMeasurable) hC
    (fun l => Eventually.of_forall (valueSolveModes_bound c Q G j l))
  have hf := mode_divergence_source_inverse (s := s) (Q := Q)
    (fun l => (valueSolveModes_measurable c Q (divergenceModes_measurable Q hF) j l).aestronglyMeasurable)
    (fun l => (fluxSourceMass_measurable hF l).aestronglyMeasurable) hC
    (fun l => Eventually.of_forall (divergenceSolveModes_bound c Q F j l))
  refine (auxModeCost_sub_le _ _).trans ?_
  rw [add_comm]
  apply add_le_add
  · let M₁ := eLpNorm (nearInverse 2) 1 volume
    let M₂ := eLpNorm (nearInverse 1) 2 volume
    refine hg.trans ?_
    calc
      _ ≤ ENNReal.ofReal (vacuumInverseConstant c) *
          ((B + M₁ * B) + 3 * ((B + M₂ * B) + (B + M₂ * B))) := by
        apply mul_le_mul_right
        exact add_le_add (add_le_add hG₁ (mul_le_mul_right hGInf _))
          (mul_le_mul_right (add_le_add (add_le_add hG₁ (mul_le_mul_right hG₂ _))
            (add_le_add hG₂ (mul_le_mul_right hGInf _))) _)
      _ = _ := by unfold residualValueInverseConstant M₁ M₂; ring
  · let M₂ := eLpNorm (nearInverse 1) 2 volume
    refine hf.trans ?_
    calc
      _ ≤ ENNReal.ofReal (vacuumInverseConstant c) * ((A + M₂ * A) + 3 * (A + A)) := by
        apply mul_le_mul_right
        exact add_le_add (add_le_add hF₁ (mul_le_mul_right hF₂ _))
          (mul_le_mul_right (add_le_add hF₁ hF₂) _)
      _ = _ := by unfold residualFluxInverseConstant M₂; ring

def residualInverseGraph {s : ℕ} {Q : ℝ} (c : Constants) (G : AuxiliarySlot → ModeDensity) (F : FluxModes)
    (hc : ∀ j, auxModeCost s Q (residualInverseModes c Q G F j) < ∞) : AuxiliaryModeGraph Q :=
  fun j => graphOfPrice (hc j)

theorem residualInverseGraph_reality {s : ℕ} {Q : ℝ} (c : Constants)
    {G : AuxiliarySlot → ModeDensity} {F : FluxModes}
    (hc : ∀ j, auxModeCost s Q (residualInverseModes c Q G F j) < ∞)
    (hG : ∀ j, ModeConjugateSymmetric (G j)) (hF : ∀ i j, ModeConjugateSymmetric (F i j)) :
    residualInverseGraph c G F hc ∈ RealAuxiliaryModeGraph s Q := by
  intro j l
  have ha := graphDensity_graphOfPrice (hc j) l
  have ha' := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
    (graphDensity_graphOfPrice (hc j) (-l))
  have h₁ := valueSolveModes_conj (c := c) (Q := Q) hG j l
  have h₂ := valueSolveModes_conj (c := c) (Q := Q) (divergenceModes_conj Q hF) j l
  filter_upwards [ha, ha', h₁, h₂] with k h h' hg hf
  change graphDensity s (graphOfPrice (hc j)) (-l) (-k) = star (graphDensity s (graphOfPrice (hc j)) l k)
  change graphDensity s (graphOfPrice (hc j)) (-l) (-k) = residualInverseModes c Q G F j (-l) (-k) at h'
  rw [h', h]
  change valueSolveModes c Q (divergenceModes Q F) j (-l) (-k) - valueSolveModes c Q G j (-l) (-k) =
    star (valueSolveModes c Q (divergenceModes Q F) j l k - valueSolveModes c Q G j l k)
  rw [hg, hf, star_sub]

theorem residualInverseGraph_norm_le {s : ℕ} {Q : ℝ} (c : Constants)
    {G : AuxiliarySlot → ModeDensity} {F : FluxModes}
    (hc : ∀ j, auxModeCost s Q (residualInverseModes c Q G F j) < ∞)
    {B : ℝ≥0∞} (hfinite : B < ∞)
    (hB : ∀ j, auxModeCost s Q (residualInverseModes c Q G F j) ≤ B) :
    ‖residualInverseGraph c G F hc‖ₑ ≤ B := by
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hfinite.ne]
  refine (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr fun j => ?_
  change ‖graphOfPrice (hc j)‖ ≤ B.toReal
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono hfinite.ne ((enorm_graphOfPrice_le (hc j)).trans (hB j))

theorem residualInverseGraph_sub_norm_le {s : ℕ} {Q : ℝ} (c : Constants)
    {G G' : AuxiliarySlot → ModeDensity} {F F' : FluxModes}
    (hc : ∀ j, auxModeCost s Q (residualInverseModes c Q G F j) < ∞)
    (hc' : ∀ j, auxModeCost s Q (residualInverseModes c Q G' F' j) < ∞)
    {B : ℝ≥0∞} (hB : B < ∞)
    (h : ∀ j, auxModeCost s Q (residualInverseModes c Q (G-G') (F-F') j) ≤ B) :
    ‖residualInverseGraph c G F hc - residualInverseGraph c G' F' hc'‖ₑ ≤ B := by
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hB.ne]
  apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr
  intro j
  let y := graphOfPrice (hc j)
  let y' := graphOfPrice (hc' j)
  have hAE (l : ℤ) : graphDensity s (y-y') l =ᵐ[volume]
      residualInverseModes c Q (G-G') (F-F') j l := by
    filter_upwards [graphDensity_sub s y y' l, graphDensity_graphOfPrice (hc j) l,
      graphDensity_graphOfPrice (hc' j) l] with k h₁ h₂ h₃
    have he := congrFun (congrFun (congrFun (residualInverseModes_sub c Q G G' F F') j) l) k
    exact (h₁.trans (by rw [h₂, h₃])).trans (by simpa only [Pi.sub_apply] using he)
  change ‖y-y'‖ ≤ B.toReal
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono hB.ne ((enorm_le_auxModeCost_graphDensity s (y-y')).trans
    ((auxModeCost_congr_ae (s := s) hAE).le.trans (h j)))

end QG.Scalar.Geometry.AuxiliaryPrice
