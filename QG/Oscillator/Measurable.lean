import QG.Oscillator.Orient
import QG.Spectral.Atoms
import QG.Spectral.Comparison

/-! Measurability of the actual oscillator bottom and its oriented ground choice. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Oscillator
open ScalarModel Spectral Recognition

variable {H : Hilbert} {hbar : ℝ} {g s : ℕ} {Y : Type*} [MeasurableSpace Y]

private theorem stronglyMeasurable_apply_field (P : Y → Op H)
    (hP : ∀ x, StronglyMeasurable fun y => P y x) {r : Y → H.E}
    (hr : StronglyMeasurable r) : StronglyMeasurable fun y => P y (r y) := by
  classical
  borelize H.E
  refine stronglyMeasurable_of_tendsto atTop (f := fun k y => P y (hr.approx k y))
    (fun k => ?_) (tendsto_pi_nhds.mpr fun y =>
      ((P y).continuous.tendsto _).comp (hr.tendsto_approx y))
  apply Measurable.stronglyMeasurable
  intro S hS
  have hpre : (fun y => P y (hr.approx k y)) ⁻¹' S =
      ⋃ v : (hr.approx k).range, (hr.approx k) ⁻¹' {v.val} ∩ (fun y => P y v.val) ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hy
      exact ⟨⟨hr.approx k y, SimpleFunc.mem_range_self _ _⟩, rfl, hy⟩
    · rintro ⟨v, hv, hy⟩
      rwa [hv]
  rw [hpre]
  exact MeasurableSet.iUnion fun v =>
    ((hr.approx k).measurableSet_fiber v.val).inter ((hP v.val).measurable hS)

/-- Strong resolvent continuity makes the exact reference orientation
measurable, including the first encoded Hermite occupation fallback. -/
theorem measurable_oriented [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) (O : Y → ScalarModel.Oscillator H hbar g s)
    {r : Y → H.E} (hr : ∀ v, Continuous (fun y => ScalarModel.resolvent (O y) v))
    (hr' : StronglyMeasurable r)
    (hex : ∀ y, ∃ v, v ≠ 0 ∧ Graph (O y).dyn.energy.operator v 0) :
    Measurable (fun y => (O y).bottom) ∧
      StronglyMeasurable (fun y => oriented hh U (O y).dyn.energy (hex y) (r y)) := by
  classical
  let b (y : Y) := (O y).bottom
  let A (y : Y) := addSpectrum (O y).dyn.energy (b y)
  have hA : ∀ v, Continuous fun y => (A y).bounded (inverseShift id) v := by
    intro v
    simpa only [A, b, rawSpectrumResolvent] using hr v
  have hb : Measurable b := by
    apply measurableMinimum hA
    · intro y v w h
      have ht : Graph (O y).raw v w := by
        simpa only [A, b, rawSpectrum] using h
      have hl := (O y).lower ⟨v, ht.choose⟩
      rw [graphValue ht ht.choose] at hl
      exact hl
    · intro y
      obtain ⟨v, hv, hz⟩ := hex y
      refine ⟨v, hv, ?_⟩
      simpa only [zero_add] using (addSpectrumGraph (O y).dyn.energy (b y) v 0).mpr hz
  have hP (y : Y) : (A y).P {b y} = (O y).dyn.energy.P {0} := by
    change (O y).dyn.energy.P ((fun e : ℝ => e + b y) ⁻¹' {b y}) = _
    congr 1
    ext e
    simp
  let i (y : Y) := firstGroundOccupation hh U (O y).dyn.energy (hex y)
  have hf : StronglyMeasurable
      (fun y => NormedSpace.normalize ((O y).dyn.energy.P {0} (occupationBasis hh U (i y)))) := by
    simp_rw [← hP]
    refine stronglyMeasurableFirstAtom hA hb (occupationBasis hh U)
      (code := Encodable.encode) Encodable.encode_injective i ?_ ?_
    · intro y
      rw [hP]
      exact (firstGroundOccupation_spec hh U (O y).dyn.energy (hex y)).1
    · intro y j h
      rw [hP] at h
      exact (firstGroundOccupation_spec hh U (O y).dyn.energy (hex y)).2 j h
  let p (y : Y) := (O y).dyn.energy.P {0} (r y)
  have hp : StronglyMeasurable p := by
    apply stronglyMeasurable_apply_field (fun y => (O y).dyn.energy.P {0}) _ hr'
    intro v
    simpa only [hP] using stronglyMeasurableAtom hA hb v
  borelize H.E
  have hne : MeasurableSet {y | p y ≠ 0} :=
    (measurableSet_eq_fun hp.measurable measurable_const).compl
  refine ⟨hb, ?_⟩
  unfold oriented
  exact StronglyMeasurable.ite hne (hp.norm.measurable.inv.stronglyMeasurable.smul hp) hf

end QG.Oscillator
