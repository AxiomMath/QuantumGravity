import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
import QG.Spectral.Core

/-! A weak intertwining identity on the two graph cores extends to the Stone groups. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Spectral QG.Recognition QG.Scalar.Scattering

set_option autoImplicit false

variable {H : Hilbert}

theorem stationGradedWeyl (E : Submodule ℂ H.E)
    {G F : Spectrum H} {U V : ℝ → Unitary H H}
    (hu : Stone G U) (hv : Stone F V)
    (hG : IsGraphCore G.operator (E : Set H.E))
    (hF : IsGraphCore F.operator (E : Set H.E))
    (A B : Module.End ℂ H.E)
    (ha : ∀ v ∈ E, Graph G.operator v (A v))
    (hb : ∀ v ∈ E, Graph F.operator v (B v))
    (P : Op H) (hw : ∀ x ∈ E, ∀ z ∈ E, ⟪z,P (A x)⟫_ℂ = ⟪B z,P x⟫_ℂ) :
    (∀ v w, Graph G.operator v w → Graph F.operator (P v) (P w)) ∧
    ∀ t v, P (U t v) = V t (P v) := by
  have hFsa : IsSelfAdjoint F.operator := F.real id measurable_id
  have hcore (x : H.E) (hx : x ∈ E) : Graph F.operator (P x) (P (A x)) := by
    apply (hF.test hFsa _ _).mpr
    intro z hz y hy
    rw [← graphUnique (hb z hz) hy]
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (hw x hx z hz)
  have hgraph (v w : H.E) (hg : Graph G.operator v w) :
      Graph F.operator (P v) (P w) := by
    obtain ⟨x, y, hxy, hx, hy⟩ := hG.approximate hg
    refine graphLimit hFsa.isClosed ((P.continuous.tendsto _).comp hx)
      ((P.continuous.tendsto _).comp hy) (Filter.Eventually.of_forall fun n => ?_)
    change Graph F.operator (P (x n)) (P (y n))
    rw [← graphUnique (ha (x n) (hxy n).1) (hxy n).2]
    exact hcore (x n) (hxy n).1
  refine ⟨hgraph, fun t v => ?_⟩
  simpa only [one_mul] using stone_group_intertwines hu hv P 1
    (fun x y h => by simpa only [one_smul] using hgraph x y h) t v

end QG.Scalar.Measurements.Stations
