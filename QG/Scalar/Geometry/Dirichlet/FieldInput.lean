import QG.Scalar.Geometry.Dirichlet.RateExpansion
import QG.Scalar.Geometry.Dirichlet.AuxInput
import QG.Scalar.Geometry.Dirichlet.FreeProjection
import QG.Scalar.Geometry.ForwardRates.PositionInput
import QG.Scalar.Geometry.Dirichlet.RateRealization
import QG.Scalar.Geometry.ForwardRates.VelocityInput

/-! The metric, multipliers and rates as linear inputs to the strong density. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.Geometry.Hamiltonian QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048

abbrev FieldInput := Phase × Auxiliary 2

private def freeInput : FieldInput →L[ℝ] Phase :=
  freeProjection ∘L ContinuousLinearMap.fst ℝ Phase (Auxiliary 2)

private def auxInput (i : AuxiliarySlot) : FieldInput →L[ℝ] ScalarCompletion 2 :=
  slot i ∘L ContinuousLinearMap.snd ℝ Phase (Auxiliary 2)

private theorem freeInput_coordinates {y : Amp} (hy : SmoothEnergy y) (p : Auxiliary 2) :
    freeInput (coordinates 2 y, p) = coordinates 2 y := freeProjection_eq (hy 2)

private theorem auxInput_apply (i : AuxiliarySlot) (p : FieldInput) :
    auxInput i p = slot i p.2 := rfl

/-- The correction to the flat metric entry. -/
def metricInput (c : Constants) (i j : Axis) : FieldInput →L[ℝ] ScalarCompletion 2 :=
  kr i j • auxInput (false, none) + c.kappa • (positionInput (tt i j) ∘L freeInput)

def lapseInput : FieldInput →L[ℝ] ScalarCompletion 2 := auxInput (true, none)

def shiftInput (i : Axis) : FieldInput →L[ℝ] ScalarCompletion 2 := auxInput (true, some i)

def fieldValues (c : Constants) (p : FieldInput) (x : Space3) : DensityValues where
  metric := Matrix.of fun i j => kr i j + scalarValue x (metricInput c i j p)
  lapseCorrection := scalarValue x (lapseInput p)
  shift i := scalarValue x (shiftInput i p)

private def momentumInput (c : Constants) (i j : Axis) : FieldInput →L[ℝ] Rate :=
  c.kappa⁻¹ • (velocityInput (tt i j) ∘L freeInput) +
    (gradientRate i ∘L auxInput (false, some j)) +
    (gradientRate j ∘L auxInput (false, some i)) -
    (2 / 3 * kr i j) • ∑ k, gradientRate k ∘L auxInput (false, some k)

def fieldRate (c : Constants) : RateIndex → FieldInput →L[ℝ] Rate
  | .inl (k, i, j) => gradientRate k ∘L metricInput c i j
  | .inr (.inl (i, j)) => momentumInput c i j
  | .inr (.inr (.inl _)) => velocityInput sc ∘L freeInput
  | .inr (.inr (.inr (.inl i))) => gradientRate i ∘L positionInput sc ∘L freeInput
  | .inr (.inr (.inr (.inr (.inl i)))) => gradientRate i ∘L lapseInput
  | .inr (.inr (.inr (.inr (.inr (i, j))))) => gradientRate i ∘L shiftInput j

/-- The reconstructed value entries are the pointwise physical entries. -/
theorem fieldValues_eq_baseDensityValues (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (p : Auxiliary 2) (x : Space3) :
    fieldValues c (coordinates 2 y, p) x = baseDensityValues c y (realizeAux p) x := by
  have hm : (fieldValues c (coordinates 2 y, p) x).metric =
      (baseDensityValues c y (realizeAux p) x).metric := by
    ext i j
    change kr i j + scalarValue x (metricInput c i j (coordinates 2 y, p)) =
      (1 + (realizeAux p).1.1 x) * kr i j + c.kappa * position y (tt i j) x
    simp only [metricInput, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      auxInput_apply, freeInput_coordinates hy p, map_add, map_smul, smul_eq_mul]
    have hu : scalarValue x (slot (false, none) p) = (realizeAux p).1.1 x := rfl
    have hq : scalarValue x (positionInput (tt i j) (coordinates 2 y)) = position y (tt i j) x :=
      positionInput_apply hy (tt i j) x
    rw [hu, hq]
    ring
  change DensityValues.mk _ _ _ = DensityValues.mk _ _ _
  exact congrArg (fun g => DensityValues.mk g ((realizeAux p).2.1 x)
    (fun i => (realizeAux p).2.2 i x)) hm

private theorem metricRate_ae (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (p : Auxiliary 2) (k i j : Axis) :
    ⇑(rateValue (gradientRate k (metricInput c i j (coordinates 2 y, p)))) =ᵐ[volume]
      fun x => (baseDensityRates c y (realizeAux p) x).metricGrad k i j := by
  refine (gradientRate_ae k _).trans (EventuallyEq.of_eq ?_)
  have hm : (fun x => (baseDensityValues c y (realizeAux p) x).metric i j) =
      fun x => kr i j + scalarValue x (metricInput c i j (coordinates 2 y, p)) :=
    funext fun x => congrArg (fun v : DensityValues => v.metric i j)
      (fieldValues_eq_baseDensityValues c hy p x).symm
  change partialD _ k = partialD (fun x => (baseDensityValues c y (realizeAux p) x).metric i j) k
  rw [hm]
  funext x
  simp only [partialD, fderiv_const_add]

private theorem rateValue_velocityInput_ae (i : Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(rateValue (velocityInput i (coordinates 2 y))) =ᵐ[volume] velocity y i :=
  velocityInput_ae i [] (by simp) hy

private theorem momentumRate_ae (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (p : Auxiliary 2) (i j : Axis) :
    ⇑(rateValue (momentumInput c i j (coordinates 2 y, p))) =ᵐ[volume]
      fun x => (baseDensityRates c y (realizeAux p) x).momentum i j := by
  let P := rateValue (velocityInput (tt i j) (coordinates 2 y))
  let Y (k l : Axis) := rateValue (gradientRate k (slot (false, some l) p))
  have hP : ⇑P =ᵐ[volume] velocity y (tt i j) := rateValue_velocityInput_ae (tt i j) hy
  have hY (k l : Axis) : ⇑(Y k l) =ᵐ[volume] partialD ((realizeAux p).1.2 l) k :=
    gradientRate_ae k (slot (false, some l) p)
  simp only [momentumInput, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sum_apply, auxInput_apply, freeInput_coordinates hy p, map_sub, map_add, map_smul, map_sum]
  change ⇑(c.kappa⁻¹ • P + Y i j + Y j i - (2 / 3 * kr i j) • ∑ k, Y k k) =ᵐ[volume] _
  have hdiv : ⇑(∑ k, Y k k) =ᵐ[volume] ∑ k, partialD ((realizeAux p).1.2 k) k :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun k _ => hY k k)
  let A := c.kappa⁻¹ • P
  let B := A + Y i j
  let C := B + Y j i
  let D := (2 / 3 * kr i j) • ∑ k, Y k k
  have hA := (Lp.coeFn_smul c.kappa⁻¹ P).trans (hP.const_smul c.kappa⁻¹)
  have hB := (Lp.coeFn_add A (Y i j)).trans (hA.add (hY i j))
  have hC := (Lp.coeFn_add B (Y j i)).trans (hB.add (hY j i))
  have hD := (Lp.coeFn_smul (2 / 3 * kr i j) (∑ k, Y k k)).trans
    (hdiv.const_smul (2 / 3 * kr i j))
  refine (Lp.coeFn_sub C D).trans ((hC.sub hD).trans (EventuallyEq.of_eq ?_))
  funext x
  simp only [baseDensityRates, densityRates, Fields.momentum, Energy.data, Energy.potentials,
    Matrix.of_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    div_eq_inv_mul]

/-- The strong rate representatives agree with every physical rate entry
for Lebesgue-almost every spatial point. -/
theorem fieldRate_ae (c : Constants) {y : Amp} (hy : SmoothEnergy y) (p : Auxiliary 2)
    (r : RateIndex) : ⇑(rateValue (fieldRate c r (coordinates 2 y, p))) =ᵐ[volume]
      fun x => (baseDensityRates c y (realizeAux p) x).entry r := by
  rcases r with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩
  · exact metricRate_ae c hy p k i j
  · exact momentumRate_ae c hy p i j
  · change ⇑(rateValue (velocityInput sc (freeProjection (coordinates 2 y)))) =ᵐ[volume] velocity y sc
    rw [freeProjection_eq (hy 2)]
    exact rateValue_velocityInput_ae sc hy
  · change ⇑(rateValue (gradientRate i (positionInput sc (freeProjection (coordinates 2 y))))) =ᵐ[volume]
      partialD (position y sc) i
    rw [freeProjection_eq (hy 2)]
    exact (gradientRate_ae i _).trans (EventuallyEq.of_eq (congrArg (fun f => partialD f i)
      (funext (positionInput_apply hy sc))))
  · exact gradientRate_ae i (slot (true, none) p)
  · exact gradientRate_ae i (slot (true, some j) p)

end QG.Scalar.Geometry.Dirichlet
