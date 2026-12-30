import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoff

/-! Cartesian differentiation of the original rescaled Newton equation. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private vacuumFluxCoeff physicalVacuumDivergence_eq_sum from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoff

/-- Apply one Cartesian derivative to every auxiliary slot. -/
def spatialDAux (a : Aux) (k : Axis) : Aux :=
  ((partialD a.1.1 k, fun j => partialD (a.1.2 j) k),
    (partialD a.2.1 k, fun j => partialD (a.2.2 j) k))

theorem auxiliarySlot_spatialDAux (a : Aux) (k : Axis) (j : AuxiliarySlot) :
    auxiliarySlot (spatialDAux a k) j = partialD (auxiliarySlot a j) k := by
  rcases j with ⟨(_ | _), (_ | _)⟩ <;> rfl

theorem spatialDAux_smooth {a : Aux} (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot a j))
    (k : Axis) (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot (spatialDAux a k) j) := by
  rw [auxiliarySlot_spatialDAux]
  exact contDiff_infty.mpr fun n => partialD_smooth (m := n) ((ha j).of_le (by simp)) k

theorem physicalVacuumDivergence_spatialDAux (c : Constants) {a : Aux}
    (ha : ∀ j, ContDiff ℝ 3 (auxiliarySlot a j)) (j : AuxiliarySlot) (k : Axis) :
    divergence (fun i p => physicalVacuumFlux c (spatialDAux a k) p i j) =
      partialD (divergence (fun i p => physicalVacuumFlux c a p i j)) k := by
  have ha₂ (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot a l) := (ha l).of_le (by decide)
  have hd₂ (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (spatialDAux a k) l) := by
    rw [auxiliarySlot_spatialDAux]
    exact partialD_smooth (m := 2) (ha l) k
  have hR (i : Axis) (l : AuxiliarySlot × Axis) : ContDiff ℝ 1
      (fun p => vacuumFluxCoeff c i j l * partialD (partialD (auxiliarySlot a l.1) l.2) i p) :=
    contDiff_const.mul (partialD_smooth (m := 1) (partialD_smooth (m := 2) (ha l.1) l.2) i)
  funext x
  rw [physicalVacuumDivergence_eq_sum c hd₂, funext (physicalVacuumDivergence_eq_sum c ha₂ j)]
  rw [partialD_sum _ (fun i _ => DifferentiableAt.fun_sum fun l _ =>
    (hR i l).differentiable one_ne_zero x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [partialD_sum _ (fun l _ => (hR i l).differentiable one_ne_zero x)]
  apply Finset.sum_congr rfl
  intro l _
  rw [auxiliarySlot_spatialDAux, partialD_scale]
  have h₁ := partialD_comm (partialD_smooth (m := 2) (ha l.1) l.2) i k
  have h₂ := partialD_comm (ha₂ l.1) l.2 k
  rw [h₁, h₂]

theorem CarrierEntranceSlice.dilatedNewtonEquation_spatialD
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t r : ℝ)
    (ha : ∀ j, ContDiff ℝ 3 (auxiliarySlot (a t) j)) (j : AuxiliarySlot) (k : Axis) :
    let Z := fun x => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • x))
    let D := fun x => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • x))
    divergence (fun i p => physicalVacuumFlux c (spatialDAux (dilatedAux (a t) r) k) p i j) =
      partialD (fun x => valueSource c (perturbValues (Z x)) (D x) (D x) j -
        divergence (fun i p => fluxSource c (perturbValues (Z p)) (D p) (j,i)) x) k := by
  have hb (l : AuxiliarySlot) : ContDiff ℝ 3 (auxiliarySlot (dilatedAux (a t) r) l) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha l).comp (contDiff_id.const_smul r)
  dsimp only
  rw [physicalVacuumDivergence_spatialDAux c hb, funext (E.dilatedNewtonEquation hu t r j)]

end QG.Scalar.Geometry.AuxiliaryPrice
