import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedSpectrum

/-! Graph core of finite ordinary complementary Weyl vacuum columns. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.ScalarModel.Null QG.Canonical.Null
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

variable {H : Hilbert} {hbar : ℝ}

set_option maxHeartbeats 2200000

/-- The closed amplified weight has the finite ordinary Weyl vacuum span
as a graph core on the original Fock carrier. -/
theorem amplifiedWeight_spectrum_core (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (S : ClosedSubmodule ℝ dialScreen)
    (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hHalf : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.symplComp.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (1/2))) v (J.symm a)) :
    ∃ D : Spectrum H, D.nonnegative ∧
      coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) =
        (D.operator.graph : Set (H.E × H.E)) ∧
      IsGraphCore D.operator
        (Submodule.span ℂ (range fun a : S.symplComp => screenCoherentWeyl F a F.o) : Set H.E) := by
  obtain ⟨D,hD,hEq⟩ := positive_coherentWeight_spectrum
    F KR amplifiedWeight amplifiedWeight_measurable amplifiedWeight_ge_one
  have he := amplifiedWeight_real_graph_core F KR S J hHalf
  let A := KR.mult (fun k => (amplifiedWeight k : ℂ))
  let P := realWeightedSpan F A S.symplComp.toSubmodule
  let E := Submodule.span ℂ (range fun a : S.symplComp => screenCoherentWeyl F a F.o)
  have hFst : P.map (LinearMap.fst ℂ H.E H.E) = E := by
    change (Submodule.span ℂ _).map _ = Submodule.span ℂ _
    rw [Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨_,⟨a,ha,b,_,rfl⟩,rfl⟩
      exact ⟨⟨a,ha⟩,screenCoherentWeyl_vacuum F a⟩
    · rintro ⟨a,rfl⟩
      have hFix : ((a : dialScreen),(a : dialScreen)) ∈ tomitaGraph S.symplComp.toSubmodule :=
        ⟨a,a.property,0,S.symplComp.zero_mem,by simp,by simp⟩
      obtain ⟨b,hb⟩ := graphExists.mp (amplifiedWeight_domain_of_half KR ((hHalf a a).mp hFix))
      exact ⟨(screenExp F a,screenExp F b),⟨a,a.property,b,hb,rfl⟩,(screenCoherentWeyl_vacuum F a).symm⟩
  have hGraph : (P.topologicalClosure : Set (H.E × H.E)) = D.operator.graph :=
    he.symm.trans hEq
  have hP (p : H.E × H.E) (hp : p ∈ P) : p ∈ D.operator.graph := by
    change p ∈ (D.operator.graph : Set (H.E × H.E))
    rw [← hGraph]
    exact Submodule.le_topologicalClosure _ hp
  have hRestrict : {p : H.E × H.E | p.1 ∈ E ∧ Graph D.operator p.1 p.2} =
      (P : Set (H.E × H.E)) := by
    ext ⟨v,w⟩
    constructor
    · rintro ⟨hv,hw⟩
      rw [← hFst] at hv
      obtain ⟨⟨u,b⟩,hp,hu⟩ := hv
      change u = v at hu
      subst u
      have hgw : Graph D.operator v w := hw
      have hgb := graphMem.mpr (hP (v,b) hp)
      rwa [graphUnique hgw hgb]
    · intro hp
      exact ⟨hFst ▸ ⟨(v,w),hp,rfl⟩,graphMem.mpr (hP _ hp)⟩
  refine ⟨D,hD,by rw [← amplifiedWeight_eq]; exact hEq,?_⟩
  intro v w
  change Graph D.operator v w ↔ (v,w) ∈ closure {p : H.E × H.E | p.1 ∈ E ∧ Graph D.operator p.1 p.2}
  rw [hRestrict]
  calc
    _ ↔ (v,w) ∈ (D.operator.graph : Set (H.E × H.E)) := graphMem
    _ ↔ _ := by rw [← hGraph]; rfl

/-- Physical specialization with the exact enlarged interval algebra
and the original displacement conventions. -/
theorem physical_amplifiedWeight_spectrum_core {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {L : Harmonics} {I : Band}
    (B : FlatInverse e L I) (t R : ℝ) (hR : 1 ≤ R) :
    let S := (physical_enlargedStandard B t R hR).toClosedSubmodule
    ∃ (KR : Spectrum areaEnclosureScreenHilbert) (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
        (D : Spectrum x.H),
      (∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toSubmodule ↔
        Graph (KR.mult (enclosureExpSymbol (-(1/2)))) v (J.symm a)) ∧
      D.nonnegative ∧
      coherentWeightGraph x.F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) =
        (D.operator.graph : Set (x.H.E × x.H.E)) ∧
      IsGraphCore D.operator
        (Submodule.span ℂ (range fun a : S.symplComp => screenCoherentWeyl x.F a x.F.o) : Set x.H.E) := by
  intro S
  obtain ⟨KR,J,hOrig,hHalf,_⟩ := physical_enlarged_complementary_half_quarter B t R hR
  obtain ⟨D,hD,hEq,hCore⟩ := amplifiedWeight_spectrum_core x.F KR S J hHalf
  exact ⟨KR,J,D,hOrig,hD,hEq,hCore⟩

end QG.Scalar.Laboratory.Enlargement
