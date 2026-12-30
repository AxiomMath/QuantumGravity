import QG.Scalar.Fields.Flight.Columns.FlightFrameOrbit
import QG.Scalar.Geometry.Dirichlet.ScalarCalculus

/-! Coefficients of the separated corrections. Retain the translated
strong representative so one differentiation accounts for either a
spatial or a parameter derivative, with all gradient moments. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}

/-- The decaying part of a real coefficient, including all spatial
translates on the open parameter chart. -/
def FlightFrameCoefficient (I : Set E) (f : E → Function3) : Prop :=
  ∃ u : E × Space3 → ScalarCompletion 2, ContDiffOn ℝ ∞ u (I ×ˢ univ) ∧
    ∀ t ∈ I, ∀ x r, scalarValue r (u (t,x)) = f t (r+x)

theorem FlightFrameCoefficient.congr (hf : FlightFrameCoefficient I f) (h : EqOn g f I) :
    FlightFrameCoefficient I g := by
  obtain ⟨u,hu,hf⟩ := hf
  exact ⟨u,hu,fun t ht x r => by rw [h ht]; exact hf t ht x r⟩

theorem FlightFrameCoefficient.mono {J : Set E} (hf : FlightFrameCoefficient I f) (h : J ⊆ I) :
    FlightFrameCoefficient J f := by
  obtain ⟨u,hu,hf⟩ := hf
  exact ⟨u,hu.mono (prod_mono h Subset.rfl),fun t ht => hf t (h ht)⟩

theorem FlightFrameCoefficient.zero : FlightFrameCoefficient I 0 :=
  ⟨0,contDiffOn_const,fun _ _ _ _ => by rw [Pi.zero_apply,map_zero]; rfl⟩

theorem FlightFrameCoefficient.add (hf : FlightFrameCoefficient I f)
    (hg : FlightFrameCoefficient I g) : FlightFrameCoefficient I (f+g) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,hd⟩ := hg
  exact ⟨u+v,hu.add hv,fun t ht x r => by rw [Pi.add_apply,map_add,he t ht,hd t ht]; rfl⟩

theorem FlightFrameCoefficient.scale (hf : FlightFrameCoefficient I f) (a : ℝ) :
    FlightFrameCoefficient I (a • f) := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨a • u,contDiffOn_const.smul hu,fun t ht x r => by
    rw [Pi.smul_apply,map_smul,he t ht]; rfl⟩

theorem FlightFrameCoefficient.mul (hf : FlightFrameCoefficient I f)
    (hg : FlightFrameCoefficient I g) : FlightFrameCoefficient I (f*g) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,hd⟩ := hg
  refine ⟨fun q => scalarMul (u q) (v q),
    (contDiffOn_const.clm_apply hu).clm_apply hv,?_⟩
  intro t ht x r
  exact (scalarMul_apply _ _ _).trans (congrArg₂ (· * ·) (he t ht x r) (hd t ht x r))

theorem FlightFrameCoefficient.smooth (hf : FlightFrameCoefficient I f) :
    ContDiffOn ℝ ∞ (fun p : E × Space3 => f p.1 p.2) (I ×ˢ univ) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ((scalarValue 0).contDiff.comp_contDiffOn hu).congr ?_
  rintro ⟨t,x⟩ hp
  simpa only [zero_add, Function.comp_apply] using (he t hp.1 x 0).symm

theorem FlightFrameCoefficient.strong (hf : FlightFrameCoefficient I f) :
    ∃ u : E → ScalarCompletion 2, ContDiffOn ℝ ∞ u I ∧ ∀ t ∈ I,
      f t = ⇑(scalarDerivativeBCF [] (by simp) (u t)) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨fun t => u (t,0),hu.comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ ht => ⟨ht,mem_univ _⟩),?_⟩
  exact fun t ht => funext fun r => by
    change f t r = scalarValue r (u (t,0))
    simpa only [add_zero] using (he t ht 0 r).symm

end QG.Scalar.Fields
