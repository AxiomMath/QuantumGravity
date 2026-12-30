import QG.Scalar.Integration.Placement.RegisteredVacancyColour
import QG.Scalar.Integration.Splitting.RegisteredConversionFloor
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterPhysicalFloor

/-! The literal interval-compressed outer colour gives three kernel
tests from the same finite energy and count readback. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open RegisteredConversionWindow (narrow wide narrow_borel wide_borel)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

/-- The energy cutoff selects the stage sums and the count cutoff
selects the bounded representative of the common hidden generator. -/
def ColourCompressionReadback (c : Constants) (G : Spectrum completedHilbert)
    (A : Set ℝ) (first : ℕ) (stage : ℕ → ℕ)
    (common subtracted : ℕ → Finset ℕ) (B price : ℕ → ℝ)
    (K : ℕ → ℕ → Op completedHilbert) (near middle T : ℕ → Op completedHilbert)
    (χ χwide : ℕ → ℝ → ℂ) : Prop :=
  ∀ (d n : ℕ) (u : completedHilbert.E), boundedEnergy (base c) d u → finiteCount (base c) n u →
    let E : Spectrum completedHilbert := (base c).F.energy
    let D (j : ℕ) := outerVisibleCarrierProjection completedSectors c first j stage
    let P (j : ℕ) := outerSubtractionProjection completedSectors c first (B j) (price j)
    let R (j : ℕ) (w : completedHilbert.E) :=
      P j (near j (middle j (T j (middle j (near j (P j w))))))
    let w := E.P A u
    Graph G.operator u (E.P A
      ((∑ j ∈ common d, D j (K n j (D j w))) +
        ∑ j ∈ subtracted d, (1/2 : ℂ) •
          (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
            E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w)))))

def ColourKernelTests (c : Constants) (G : Spectrum completedHilbert) (first : ℕ) : Prop :=
  (∀ v : completedHilbert.E, finiteCount (base c) 4 v → Graph G.operator v 0) ∧
  (∀ (d : ℕ) (v : completedHilbert.E), HighLegs c v →
    boundedEnergy (base c) d v → finiteCount (base c) d v → Graph G.operator v 0) ∧
  (∀ v : completedHilbert.E, (base c).F.energy.P (Iio (c.mass * (2 : ℝ)^first)) v = v →
    Graph G.operator v 0)

set_option backward.isDefEq.respectTransparency false in
/-- Any bounded Borel windows in the physical readback give the kernels
with the corresponding subtraction prices. -/
theorem ColourCompressionReadback.kernels {c : Constants} {G : Spectrum completedHilbert}
    {A : Set ℝ} (hA : MeasurableSet A) {first : ℕ} {stage : ℕ → ℕ}
    {common subtracted : ℕ → Finset ℕ} {B price : ℕ → ℝ}
    {K : ℕ → ℕ → Op completedHilbert} {near middle T : ℕ → Op completedHilbert}
    {χ χwide : ℕ → ℝ → ℂ}
    (hRead : ColourCompressionReadback c G A first stage common subtracted B price K near middle T χ χwide)
    (hχ : ∀ d j, j ∈ subtracted d → IsBoundedBorel (χ j) ∧ IsBoundedBorel (χwide j))
    (hB : ∀ d j, j ∈ subtracted d → 1 ≤ B j)
    (hPrice : ∀ d j, j ∈ subtracted d → 0 ≤ price j)
    (hCommon : ∀ d j, j ∈ common d → ∀ u : completedHilbert.E,
      ((relativeEntry_countBandNumber {p | frequency c p < (r j ^ 4)⁻¹}
          (outerHiddenBand_measurable c j)).spectral completedSectors).P (Iio 1) u = u →
        K d j u = 0) :
    ColourKernelTests c G first := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exact rareReturn_outer_physical_colour_kernel (x := base c) completedSectors rfl G first stage hA
      common subtracted B price (K 4) near middle T χ χwide hχ (fun d => hRead d 4) hv
  · intro d v hv hEnergy hCount
    exact hv.colour_kernel G first stage hA d common subtracted B price (K d) near middle T χ χwide
      (hχ d) (hB d) (hPrice d) (hCommon d) (hRead d d) hEnergy hCount
  · intro v hv
    let E : Spectrum completedHilbert := (base c).F.energy
    let I := Iio (c.mass * (2 : ℝ)^first)
    let u (d : ℕ) : completedHilbert.E := (compressionInput (base c) d d v).val
    apply rareReturn_outer_generator_zero_of_limits (G := G) (vCut := u) (gCut := fun _ => 0)
      (collisionCore_project_tendsto (base c) v)
    · refine Eventually.of_forall fun d => ?_
      have hPres {f : ℝ → ℂ} (hf : IsBoundedBorel f) {w : completedHilbert.E}
          (hw : E.P I w = w) : E.P I (E.bounded f w) = E.bounded f w := by
        rw [← boundedInd E measurableSet_Iio, boundedMul E (indBB measurableSet_Iio) hf,
          mul_comm, ← boundedMul E hf (indBB measurableSet_Iio), boundedInd E measurableSet_Iio, hw]
      have hProj {J : Set ℝ} (hJ : MeasurableSet J) {w : completedHilbert.E}
          (hw : E.P I w = w) : E.P I (E.P J w) = E.P J w := by
        rw [← boundedInd E hJ]
        exact hPres (indBB hJ) hw
      let N : Op completedHilbert := (base c).F.number.P (Iic (d : ℝ))
      have hNum : E.P I (N v) = N v := by
        change (E.P I * N) v = N v
        rw [(energy_number_commute (base c) (measurableSet_Iio (a := c.mass * (2 : ℝ)^first))
          (measurableSet_Iic (a := (d : ℝ)))).eq]
        exact congrArg N hv
      let w := E.P A (u d)
      have hw : E.P I w = w := hProj hA (hProj (measurableSet_Iic (a := (d : ℝ))) hNum)
      let D (j : ℕ) := outerVisibleCarrierProjection completedSectors c first j stage
      let P (j : ℕ) := outerSubtractionProjection completedSectors c first (B j) (price j)
      let R (j : ℕ) (w : completedHilbert.E) :=
        P j (near j (middle j (T j (middle j (near j (P j w))))))
      have hLeft : (∑ j ∈ common d, D j (K d j (D j w))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hD : D j w = 0 :=
          (rareReturn_outer_physical_guards_below (x := base c) completedSectors rfl
            first j stage (B j) (price j) hw).1
        simp only [hD, map_zero]
      have hR (j : ℕ) {f : ℝ → ℂ} (hf : IsBoundedBorel f) : R j (E.bounded f w) = 0 := by
        have hP : P j (E.bounded f w) = 0 :=
          (rareReturn_outer_physical_guards_below (x := base c) completedSectors rfl
            first j stage (B j) (price j) (hPres hf hw)).2
        simp only [R, hP, map_zero]
      have hRight : (∑ j ∈ subtracted d, (1/2 : ℂ) •
          (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
            E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w)))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        obtain ⟨hNarrow, hWide⟩ := hχ d j hj
        have hSquare : IsBoundedBorel (fun e => χ j e * χ j e) := bbMul hNarrow hNarrow
        rw [hR j hWide, hR j hSquare, map_zero, map_zero, add_zero, smul_zero]
      have hGraph := hRead d d (u d) (compressionInput_energy (x := base c) d d v)
        (compressionInput_count (x := base c) d d v)
      change Graph G.operator (u d) (E.P A
        ((∑ j ∈ common d, D j (K d j (D j w))) +
          ∑ j ∈ subtracted d, (1/2 : ℂ) •
            (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
              E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w))))) at hGraph
      simpa only [hLeft, hRight, add_zero, map_zero] using hGraph
    · exact Eventually.of_forall fun _ => rfl

/-- Apply the three tests at the registered dyadic scales and stage
prices with the original narrow and wide conversion windows. -/
theorem registeredColourKernels {c : Constants} (s : Schedule) {G : Spectrum completedHilbert}
    {A : Set ℝ} (hA : MeasurableSet A) {first : ℕ} {stage : ℕ → ℕ}
    {common subtracted : ℕ → Finset ℕ} {K : ℕ → ℕ → Op completedHilbert}
    {near middle T : ℕ → Op completedHilbert}
    (hRead : ColourCompressionReadback c G A first stage common subtracted r
      (fun j => (stage j : ℝ)^(-(3/4) : ℝ)) K near middle T (narrow c s) (wide c))
    (hCommon : ∀ d j, j ∈ common d → ∀ u : completedHilbert.E,
      ((relativeEntry_countBandNumber {p | frequency c p < (r j ^ 4)⁻¹}
          (outerHiddenBand_measurable c j)).spectral completedSectors).P (Iio 1) u = u →
        K d j u = 0) :
    ColourKernelTests c G first :=
  hRead.kernels hA (fun _ j _ => ⟨narrow_borel c s j, wide_borel c j⟩)
    (fun _ _ _ => one_le_pow₀ (by norm_num))
    (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hCommon

/-- If the diagonal boundary graph reads the sum of the two compressed
pieces on the same input, their kernel tests give the diagonal tests. -/
theorem ColourKernelTests.of_sum {c : Constants} {first : ℕ}
    {G G₀ G₁ : Spectrum completedHilbert}
    (h₀ : ColourKernelTests c G₀ first) (h₁ : ColourKernelTests c G₁ first)
    (hSum : ∀ v w₀ w₁ : completedHilbert.E, Graph G₀.operator v w₀ → Graph G₁.operator v w₁ →
      Graph G.operator v (w₀ + w₁)) :
    ColourKernelTests c G first := by
  have hZero (v : completedHilbert.E) (H₀ : Graph G₀.operator v 0) (H₁ : Graph G₁.operator v 0) :
      Graph G.operator v 0 := by
    simpa only [zero_add] using hSum v 0 0 H₀ H₁
  exact ⟨fun v hv => hZero v (h₀.1 v hv) (h₁.1 v hv),
    fun d v hv he hc => hZero v (h₀.2.1 d v hv he hc) (h₁.2.1 d v hv he hc),
    fun v hv => hZero v (h₀.2.2 v hv) (h₁.2.2 v hv)⟩

end QG.Scalar.Integration.RegisteredSplitting
