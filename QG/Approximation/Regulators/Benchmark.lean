import QG.Approximation.Regulators.SiteOrders
import QG.Approximation.Regulators.MatrixTest
import QG.Approximation.Regulators.BareModel

/-! Pin the benchmark by its subtracted matrix on all occupations and its real even unit vector. The fitted and reference spectra may depend on the fit. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {c : Constants} {P : WeightedAxes} {A : Counts} {L : Bands}
    {a b J h : ℕ} {D : GraphConstants (L.input A).r} {α R δ : ℝ}
    {d : Occupation (A.g+A.s) → ℝ}
    {V M : AtCounts a b A} {F E : Box a b → Spectrum (oscillatorSpace (A.g+A.s))}

abbrev SiteModel (c : Constants) (s : Site) :=
  ScalarModel.Oscillator (oscillatorSpace (s.g+s.s)) c.hbar s.g s.s

namespace BandList
variable (I : BandList A)

def vectorAt (c : Constants) (t : Parameter × Parameter) :=
  bandVector (occupationBasis c.quantum (coordinates (A.g+A.s))) I.r (I.f t)

def shifted (δ : ℝ) (t : Parameter × Parameter) :=
  translateEntries (raisedReference I.r δ (I.matrix t) (I.f t)) (-bandEnergy I.r δ)

structure Benchmark (c : Constants) (δ : ℝ) (t : Parameter × Parameter)
    (x : Outcome (oscillatorSpace (A.g+A.s))) : Prop where
  bottom : x.bottom = bandEnergy I.r δ
  vacuum : x.vacuum = I.vectorAt c t
  positive : x.energy.nonnegative
  columns : MatrixColumns x.energy.operator (occupationBasis c.quantum (coordinates _)) (I.shifted δ t)

end BandList

namespace Bands

def Approx (L : Bands) (c : Constants) (s : Site) (t : WordTest) (T : SiteOp s) (ε : ℝ) :=
  ∃ x, (L.input (counts s)).Benchmark c (L.δ (counts s)) (siteParameters s) x ∧
    ∀ O : SiteModel c s, ((L.permanent c).ref s).Sees T O →
      Charge c.quantum (coordinates (s.g+s.s)) t (outcome O) x ε

namespace Fit

variable (hm : L.Fit c A J h α R δ D d V M F E)
include hm

theorem sees (hh : 1 ≤ h) (P : WeightedAxes) (θ : Box a b) :
    ∃ O : SiteModel c (A.box θ),
      ((L.permanent c).here A θ).Sees (weyl c.hbar (M θ)) O ∧
      O.bottom = L.κ A ∧ O.dyn.energy = addSpectrum (E θ) (-L.κ A) ∧
      O.dyn.S.vacuum = (L.input A).vectorAt c (boxParameters θ) := by
  obtain ⟨_,O,_,ho⟩ := (hm θ).models hh (P.basis (A.box θ))
  refine ⟨O, (hm.trial θ).sees ?_ ?_ ?_,ho.bottom,ho.energy,ho.vacuum⟩
  · rw [ho.raw]
    exact (hm θ).law.form.columns
  · rw [ho.raw]
    exact (hm θ).law.core
  have he : core c.quantum (coordinates (A.g+A.s)) ((L.permanent c).here A θ).r =
      O.dyn.S.vacuum := (L.vector c (A.box θ)).trans ho.vacuum.symm
  rw [he]
  intro _
  rw [Cutoffs.lineProjection ho.simple,O.dyn.S.normalized,one_smul,
    NormedSpace.normalize,Cutoffs.vacuumNorm,inv_one,one_smul]

theorem benchmark (θ : Box a b) :
    (L.input A).Benchmark c (L.δ A) (boxParameters θ)
      ⟨L.κ A,addSpectrum (F θ) (-L.κ A),(L.input A).vectorAt c (boxParameters θ)⟩ := by
  exact ⟨rfl,rfl,(hm θ).referenceGround.minimum.positive,
    translateEntries_columns (-L.κ A) (hm θ).referenceLaw.form.columns⟩

end Fit
end Bands

end QG.Approximation
