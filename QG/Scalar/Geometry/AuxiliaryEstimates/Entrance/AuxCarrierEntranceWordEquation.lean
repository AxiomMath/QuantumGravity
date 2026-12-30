import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCommutedEquation
import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetSmoothing

/-! Ordered spatial commutation of the original rescaled Newton equation. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The same ordered derivative in each stationary auxiliary slot. -/
def entranceSpatialAuxWord : List Axis → Aux → Aux
  | [], a => a
  | k :: L, a => spatialDAux (entranceSpatialAuxWord L a) k

theorem auxiliarySlot_entranceSpatialAuxWord (L : List Axis) (a : Aux) (j : AuxiliarySlot) :
    auxiliarySlot (entranceSpatialAuxWord L a) j = spatialDifferentialWord (auxiliarySlot a j) L := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    rw [entranceSpatialAuxWord, auxiliarySlot_spatialDAux, ih]
    rfl

theorem entranceSpatialAuxWord_smooth {a : Aux} (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot a j))
    (L : List Axis) : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (entranceSpatialAuxWord L a) j) := by
  induction L with
  | nil => exact ha
  | cons k L ih =>
    exact spatialDAux_smooth ih k

theorem entranceSpatialWord_partialD_comm {f : Function3} (L : List Axis) (k : Axis)
    (hf : ContDiff ℝ (↑(L.length + 1) : WithTop ℕ∞) f) :
    spatialDifferentialWord (partialD f k) L = partialD (spatialDifferentialWord f L) k := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hlow : ContDiff ℝ (↑(L.length + 1) : WithTop ℕ∞) f :=
      hf.of_le (by simp only [List.length_cons]; exact_mod_cast (Nat.le_succ (L.length + 1)))
    have hword : ContDiff ℝ 2 (spatialDifferentialWord f L) := by
      apply spatialDifferentialWord_contDiff L 2
      rwa [show 2 + L.length = (i :: L).length + 1 by simp only [List.length_cons]; omega]
    exact (congrArg (fun F => partialD F i) (ih hlow)).trans (partialD_comm hword k i)

/-- The flat physical operator commutes with every ordered spatial word. -/
theorem physicalVacuumDivergence_entranceSpatialAuxWord (c : Constants) {a : Aux}
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot a j)) (L : List Axis) (j : AuxiliarySlot) :
    divergence (fun i p => physicalVacuumFlux c (entranceSpatialAuxWord L a) p i j) =
      spatialDifferentialWord (divergence (fun i p => physicalVacuumFlux c a p i j)) L := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    rw [entranceSpatialAuxWord, physicalVacuumDivergence_spatialDAux c
      (fun i => ((entranceSpatialAuxWord_smooth ha L) i).of_le (by simp)), ih]
    rfl

/-- The actual original rescaled equation commuted by an arbitrary
Cartesian word, with the nonlinear flux still differentiated explicitly. -/
theorem CarrierEntranceSlice.dilatedNewtonEquation_word
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t r : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j)) (L : List Axis) (j : AuxiliarySlot) :
    let b := dilatedAux (a t) r
    let Z := fun x => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • x))
    let D := fun x => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • x))
    divergence (fun i p => physicalVacuumFlux c (entranceSpatialAuxWord L b) p i j) =
      spatialDifferentialWord (fun x => valueSource c (perturbValues (Z x)) (D x) (D x) j -
        divergence (fun i p => fluxSource c (perturbValues (Z p)) (D p) (j,i)) x) L := by
  have hb (l : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot (dilatedAux (a t) r) l) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha l).comp (contDiff_id.const_smul r)
  dsimp only
  rw [physicalVacuumDivergence_entranceSpatialAuxWord c hb, funext (E.dilatedNewtonEquation hu t r j)]

end QG.Scalar.Geometry.AuxiliaryPrice
