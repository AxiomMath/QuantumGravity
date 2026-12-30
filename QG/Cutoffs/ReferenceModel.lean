import QG.Approximation.Regulators.Benchmark
import QG.Approximation.Regulators.ReadProduct
import QG.Oscillator.MatrixRuns

/-! Fix the reference dynamics and all their mixed columns before
choosing the induction precision or the coefficient series. The
level cutoff in the matrix describes the perturbation of a diagonal
operator on the full Hermite space. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral QG.Approximation

variable {c : Constants} {L : Bands} {A : Counts}
    {θ : Parameter × Parameter} {B : Resolution A.g A.s}

structure ReferenceModel (c : Constants) (L : Bands) (A : Counts)
    (θ : Parameter × Parameter) (B : Resolution A.g A.s)
    (O : ScalarModel.Oscillator (oscillatorSpace (A.g+A.s)) c.hbar A.g A.s) : Prop where
  benchmark : (L.input A).Benchmark c (L.δ A) θ (outcome O)
  axes : O.B = B
  coord : O.coord = coordinates (A.g+A.s)
  displacement : ∀ z, O.dyn.S.act (.disp z) = disp c.quantum B (coordinates (A.g+A.s)) z
  field : O.dyn.field = fields c.quantum B (coordinates (A.g+A.s))
  simple : O.dyn.simple
  compact : IsCompactOperator (resolvent O)
  core : IsGraphCore O.dyn.energy.operator
    (Submodule.span ℂ (Set.range (occupationBasis c.quantum (coordinates (A.g+A.s)))) : Set _)
  runs : Runs O.dyn (computed c.quantum B (coordinates (A.g+A.s)) (outcome O))
  smooth : ∀ n w, SmoothFamily c.quantum (coordinates (A.g+A.s))
    (computed c.quantum B (coordinates (A.g+A.s)) (outcome O) n w)

theorem referenceModel (c : Constants) (L : Bands) (A : Counts) (θ : Parameter × Parameter)
    (B : Resolution A.g A.s) : ∃ O, ReferenceModel c L A θ B O := by
  obtain ⟨g,h⟩ := θ
  obtain ⟨j,u,rfl⟩ := as_box g
  obtain ⟨k,v,rfl⟩ := as_box h
  have hp : RealEven (scalarSigns A.g A.s) 0 :=
    ⟨map_zero _,map_zero _,map_zero _⟩
  obtain ⟨D,F,hfit⟩ := graph_fit c.quantum (coordinates (A.g+A.s)) A.both
    (scalarSigns_sq _ _) 4 (h := 1) le_rfl (L.family A j k)
    (SymbolFamily.const 0) (fun _ => hp) (a := 1) (R := 0) zero_lt_one le_rfl
  obtain ⟨d,M,E,_,h⟩ := hfit 1 zero_lt_one
  have hm := h (u,v)
  obtain ⟨O,V,hO,hV⟩ := hm.models le_rfl B
  obtain ⟨_,Y,_,hy,_,hs⟩ := hm.runs zero_le_one hV hO
  have he := computed_run hy hO.displacement hO.field
  refine ⟨O,?_,hO.axes,hO.coord,hO.displacement,hO.field,hO.simple,hO.compact,?_,?_,?_⟩
  · have hf : L.Fit c A 4 1 1 0 1 D d (fun _ => 0) M F E := h
    show (L.input A).Benchmark c _ _ ⟨O.bottom,O.dyn.energy,O.dyn.S.vacuum⟩
    rw [hO.bottom,hO.energy,hO.vacuum]
    exact hf.benchmark (u,v)
  · rw [hO.energy]
    exact addSpectrum_core _ hm.referenceLaw.core
  · rwa [he]
  · rwa [he]

variable (c : Constants) (P : WeightedAxes) (L : Bands)

def bandLaw (a : Site) : SiteModel c a :=
  (referenceModel c L (counts a) (siteParameters a) (P.basis a)).choose

theorem bandModel (a : Site) :
    ReferenceModel c L (counts a) (siteParameters a) (P.basis a) (bandLaw c P L a) :=
  (referenceModel c L (counts a) (siteParameters a) (P.basis a)).choose_spec

def bandColumns (a : Site) : Values (oscillatorSpace (a.g+a.s)) :=
  computed c.quantum (P.basis a) (coordinates (a.g+a.s)) (outcome (bandLaw c P L a))

theorem bandRuns (a : Site) : Runs (bandLaw c P L a).dyn (bandColumns c P L a) :=
  (bandModel c P L a).runs

end QG.Cutoffs
