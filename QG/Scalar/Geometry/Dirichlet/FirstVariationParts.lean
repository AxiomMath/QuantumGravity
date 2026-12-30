import QG.Scalar.Geometry.Dirichlet.PerturbAction
import QG.Scalar.Geometry.Dirichlet.SmoothPoint

/-! The separate summands whose integrability defines the canonical action
are continuous functions of the field values and first-order rates. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

def noShiftValues (H : DensityValues) (n : ℝ) : DensityValues :=
  ⟨H.metric,n,0⟩

def noShiftRates (D : DensityRates) (n : Axis → ℝ) : DensityRates :=
  { D with lapseGrad := n, shiftGrad := 0 }

def canonicalBulkPart (c : Constants) (H : DensityValues) (D : DensityRates) :=
  densityRatePair c (noShiftValues H 0) (noShiftRates D 0) (noShiftRates D 0)

def canonicalLapsePart (c : Constants) (H : DensityValues) (D : DensityRates) :=
  densityRatePair c (noShiftValues H H.lapseCorrection)
    (noShiftRates D D.lapseGrad) (noShiftRates D D.lapseGrad) - canonicalBulkPart c H D

def canonicalShiftPart (H : DensityValues) (D : DensityRates) (i : Axis) :=
  H.shift i * (D.scalarMomentum * D.scalarGrad i + ∑ k, ∑ l, D.momentum k l * D.metricGrad i k l) +
    2 * ∑ k, D.shiftGrad k i * (∑ j, H.metric i j * D.momentum j k)

theorem bulk_eq_canonicalPart (c : Constants) (y : Amp) (a : Aux) (x : Space3) :
    Energy.bulk c (Energy.data y) (Energy.potentials a) x =
      canonicalBulkPart c (baseDensityValues c y a x) (baseDensityRates c y a x) := by
  unfold Energy.bulk canonicalBulkPart densityRatePair Fields.kinetic
  simp only [baseDensityValues, baseDensityRates, densityValues, densityRates, noShiftValues,
    noShiftRates, connectionOfRates, gamma_formula, flatGamma, connectionPair, connBulk, connFlux,
    densInv, metricLieOfRates, Matrix.of_apply, Pi.zero_apply, pow_two, add_zero, zero_mul,
    mul_zero, one_mul, Finset.sum_const_zero, zero_div, dot3]

theorem lapse_eq_canonicalPart (c : Constants) (y : Amp) (a : Aux) (x : Space3) :
    Energy.lapse c (Energy.data y) (Energy.potentials a) (Energy.multipliers a).u x =
      canonicalLapsePart c (baseDensityValues c y a x) (baseDensityRates c y a x) := by
  unfold Energy.lapse canonicalLapsePart
  simp_rw [mul_comm (partialD _ _ _) (Energy.flux _ _ _)]
  rw [bulk_eq_canonicalPart c y a x]
  unfold canonicalBulkPart densityRatePair Energy.flux
  simp only [baseDensityValues, baseDensityRates, densityValues, densityRates, noShiftValues,
    noShiftRates, connectionOfRates, gamma_formula, flatGamma, connectionPair, connFlux, densInv,
    metricLieOfRates, Matrix.of_apply, Pi.zero_apply, add_zero, zero_mul, mul_zero, one_mul,
    Finset.sum_const_zero, zero_div, dot3]
  ring

theorem shift_eq_canonicalPart (c : Constants) (y : Amp) (a : Aux) (i : Axis) (x : Space3) :
    Energy.shift c (Energy.data y) (Energy.potentials a) i ((Energy.multipliers a).Y i) x =
      canonicalShiftPart (baseDensityValues c y a x) (baseDensityRates c y a x) i := rfl

theorem compactVariation_zero : QG.ScalarModel.variation (0 : Aux) := by
  intro f hf
  have he : f = 0 := by simpa [auxFields,List.mem_ofFn] using hf
  subst f
  exact ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩

theorem pointwiseBaseCoords_continuous_of_contDiff_two {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) :
    Continuous (fun x => (baseDensityValues c y a x).coords) ∧
    Continuous (fun x => (baseDensityRates c y a x).coords) := by
  have hc := planeInputs_continuous hr hy ha
    compactVariation_zero compactVariation_zero
  exact ⟨hc.fst,hc.snd.fst⟩

private theorem contDiffAt_zero_of_continuous {f : Space3 → ℝ} (h : Continuous f) (x : Space3) :
    ContDiffAt ℝ 0 f x := (contDiff_zero.mpr h).contDiffAt

private theorem ratePair_continuous {H : Space3 → DensityValues} {D : Space3 → DensityRates}
    (hH : Continuous (fun x => (H x).coords)) (hD : Continuous (fun x => (D x).coords))
    (hp : ∀ x, 0 < (H x).metric.det) (c : Constants) :
    Continuous (fun x => densityRatePair c (H x) (D x) (D x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hV : DensityValuesSmoothAt H 0 x := by
    constructor
    · intro i j
      exact contDiffAt_zero_of_continuous ((continuous_apply j).comp ((continuous_apply i).comp hH.fst)) x
    · exact contDiffAt_zero_of_continuous hH.snd.fst x
    · intro i
      exact contDiffAt_zero_of_continuous ((continuous_apply i).comp hH.snd.snd) x
  have hR : DensityRatesSmoothAt D 0 x := by
    constructor
    · intro k i j
      exact contDiffAt_zero_of_continuous ((continuous_apply j).comp
        ((continuous_apply i).comp ((continuous_apply k).comp hD.fst))) x
    · intro i j
      exact contDiffAt_zero_of_continuous ((continuous_apply j).comp ((continuous_apply i).comp hD.snd.fst)) x
    · exact contDiffAt_zero_of_continuous hD.snd.snd.fst x
    · intro i
      exact contDiffAt_zero_of_continuous ((continuous_apply i).comp hD.snd.snd.snd.fst) x
    · intro i
      exact contDiffAt_zero_of_continuous ((continuous_apply i).comp hD.snd.snd.snd.snd.fst) x
    · intro i j
      exact contDiffAt_zero_of_continuous ((continuous_apply j).comp
        ((continuous_apply i).comp hD.snd.snd.snd.snd.snd)) x
  exact (densityRatePair_smooth c hV hR hR (hp x)).continuousAt

theorem canonicalParts_continuous_of_contDiff_two {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) :
    Continuous (Energy.bulk c (Energy.data y) (Energy.potentials a)) ∧
    Continuous (Energy.lapse c (Energy.data y) (Energy.potentials a) (Energy.multipliers a).u) ∧
    ∀ i, Continuous (Energy.shift c (Energy.data y) (Energy.potentials a) i ((Energy.multipliers a).Y i)) := by
  obtain ⟨hV,hD⟩ := pointwiseBaseCoords_continuous_of_contDiff_two hr hy ha
  let V := baseDensityValues c y a
  let D := baseDensityRates c y a
  have hp (x : Space3) : 0 < (V x).metric.det := (hr.positive x).det_pos
  have hvc {n : Space3 → ℝ} (hn : Continuous n) :
      Continuous (fun x => (noShiftValues (V x) (n x)).coords) :=
    hV.fst.prodMk (hn.prodMk continuous_const)
  have hdc {n : Space3 → Axis → ℝ} (hn : Continuous n) :
      Continuous (fun x => (noShiftRates (D x) (n x)).coords) :=
    hD.fst.prodMk (hD.snd.fst.prodMk (hD.snd.snd.fst.prodMk
      (hD.snd.snd.snd.fst.prodMk (hn.prodMk continuous_const))))
  have hbulk : Continuous (fun x => canonicalBulkPart c (V x) (D x)) :=
    ratePair_continuous (hvc continuous_const) (hdc continuous_const) hp c
  have hlapse : Continuous (fun x => canonicalLapsePart c (V x) (D x)) :=
    (ratePair_continuous (hvc hV.snd.fst) (hdc hD.snd.snd.snd.snd.fst) hp c).sub hbulk
  have hshift (i : Axis) : Continuous (fun x => canonicalShiftPart (V x) (D x) i) := by
    have hφ (i : Axis) : Continuous (fun x => (D x).scalarGrad i) :=
      (continuous_apply i).comp hD.snd.snd.snd.fst
    have hY (k i : Axis) : Continuous (fun x => (D x).shiftGrad k i) :=
      (continuous_apply i).comp ((continuous_apply k).comp hD.snd.snd.snd.snd.snd)
    have hP (k l : Axis) : Continuous (fun x => (D x).momentum k l) :=
      (continuous_apply l).comp ((continuous_apply k).comp hD.snd.fst)
    have hm (i j : Axis) : Continuous (fun x => (V x).metric i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hV.fst)
    have hgrad (i k l : Axis) : Continuous (fun x => (D x).metricGrad i k l) :=
      (continuous_apply l).comp ((continuous_apply k).comp ((continuous_apply i).comp hD.fst))
    have hπ : Continuous (fun x => (D x).scalarMomentum) := hD.snd.snd.fst
    have hν : Continuous (fun x => (V x).shift i) := (continuous_apply i).comp hV.snd.snd
    exact (hν.mul ((hπ.mul (hφ i)).add (continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun l _ => (hP k l).mul (hgrad i k l)))).add
      (continuous_const.mul (continuous_finsetSum _ fun k _ => (hY k i).mul
        (continuous_finsetSum _ fun j _ => (hm i j).mul (hP j k))))
  exact ⟨(funext (bulk_eq_canonicalPart c y a)).symm ▸ hbulk,
    (funext (lapse_eq_canonicalPart c y a)).symm ▸ hlapse,
    fun i => (funext (shift_eq_canonicalPart c y a i)).symm ▸ hshift i⟩

theorem pointwiseBaseCoords_continuous {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f) :
    Continuous (fun x => (baseDensityValues c y a x).coords) ∧
    Continuous (fun x => (baseDensityRates c y a x).coords) :=
  pointwiseBaseCoords_continuous_of_contDiff_two hr hy (fun f hf => ha f hf 2)

theorem canonicalParts_continuous {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f) :
    Continuous (Energy.bulk c (Energy.data y) (Energy.potentials a)) ∧
    Continuous (Energy.lapse c (Energy.data y) (Energy.potentials a) (Energy.multipliers a).u) ∧
    ∀ i, Continuous (Energy.shift c (Energy.data y) (Energy.potentials a) i ((Energy.multipliers a).Y i)) :=
  canonicalParts_continuous_of_contDiff_two hr hy (fun f hf => ha f hf 2)

end QG.Scalar.Geometry
