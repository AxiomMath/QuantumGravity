import QG.ScalarModel.PassiveChanges

/-! Transport of passive tests on the chosen section changes. -/

noncomputable section
namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.Transport

variable {c : Constants} {A B C : SectionChange}

theorem inverse_composite (h : second A B C) {z : Label} (hz : z ∈ A.source)
    (hy : A.chart z ∈ B.source) (v : Label) :
    (C.tangent z).symm v = (A.tangent z).symm ((B.tangent (A.chart z)).symm v) := by
  apply (C.tangent z).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, (h z hz hy).2.2]
  simp

theorem passiveSections (x : Realized c) : passive x := by
  refine ⟨fun A _ z _ T v => ⟨by simp [inSection], fun B _ y _ P => inverseAt A B z y v P⟩,
    ?_, ?_⟩
  · intro A _ B _ C _ h z hz hy T v
    have hC := (h z hz hy).2.1
    simp only [inSection, Equiv.symm_apply_apply, inverse_composite h hz hy]
    rw [hC]
    simp
  · intro u Q z _ T p
    simp [inGauge]

/-- The selection of all overlaps is the only condition on the installation. -/
theorem transportSections_iff (x : Realized c) :
    transportSections x ↔ x.θ.classical.transitions = {A | overlap A} := by
  constructor
  · exact fun h => Set.ext h.1
  · intro h
    refine ⟨fun A => by rw [h]; rfl, ?_, ?_⟩
    · intro A _ z hz u v
      refine ⟨A.symplectic z hz u v, fun F => ⟨fun y w =>
        F (A.chart.symm y) ((A.tangent (A.chart.symm y)).symm w), ?_⟩⟩
      intro y _ w
      simp
    · intro A _ B _ C _ hABC z hz hy v
      exact inverse_composite hABC hz hy v

theorem proper_charge {x : Realized c} {u : Four ≃ Four} {Q : Label → Four} {z : Label}
    (h : proper x u Q z) :
    Q z = surface x z ∧ ∀ v : Label,
      HasDerivAt (fun t : ℝ => Q (z + t • v) - surface x (z + t • v)) 0 0 :=
  ⟨(sub_eq_zero.mp h.1.2.1).symm, h.2⟩

end QG.Scalar.Geometry
