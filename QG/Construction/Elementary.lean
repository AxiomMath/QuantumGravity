import QG.Construction.Boundary
import QG.Construction.Convergence

/-! Assign the elementary prescription in Volume I. Use the ordinary transverse projector,
unit field normalization, dyadic resolutions, zero collision generator and identity
comparison phases. There are no calibration rows or changes of chart in this example.
Global availability concerns the mathematical kernels. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Construction
open ScalarModel

variable {c : Constants} {H : Hilbert}

/-- The free evolution uses F.energy. The prescribed collision uses the point mass at zero,
obtained on the very same space. -/
def zeroCollision (A : Spectrum H) : Spectrum H :=
  (Recognition.marginal A (q := fun _ => (0 : ℝ)) measurable_const).spectral

theorem zeroCollisionPhase (A : Spectrum H) (t : ℝ) (v : H.E) :
    (zeroCollision A).bounded (Recognition.wave t) v = v := by
  rw [zeroCollision, Recognition.marginalBounded _ _ (Recognition.waveBB t)]
  simp [Function.comp_def, Recognition.wave]
  exact Recognition.boundedOne A v

def freeComparison (F : Fock H c.hbar) : Comparison H where
  inject _ := (LinearIsometryEquiv.refl ℂ H.E).toLinearIsometry
  phaseShift _ _ := LinearIsometryEquiv.refl ℂ H.E
  polarizations k j := axis j - (k j / ‖k‖ ^ 2) • k
  normalization _ := 1
  resolution n := (2 : ℝ)⁻¹ ^ n
  generator := zeroCollision F.energy

def elementaryPrescription (B : BoundaryData c H) (r : Regulator c) : Prescription c H where
  classical := ⟨r.chart, ∅⟩
  tests := ⟨r.original, r.flow⟩
  finiteLaw := r.series
  identify := ⟨LinearIsometryEquiv.refl ℂ H.E, LinearIsometryEquiv.refl ℂ H.E⟩
  boundary := B
  comparison := freeComparison (c := c) B.fock
  calibrate := []
  available _ := true

variable {B : BoundaryData c H} (T : FreeOrbit B.fock) (L : CutLaws B)
    {r : Regulator c} (U : Placement r (elementaryContinuum T L))

def elementarySolution : Solution (elementaryContinuum T L) (elementaryPrescription B r) where
  cutoff := r
  reductions := rfl
  lists := rfl
  changes := rfl
  coefficients := rfl
  embed := U
  vacuum := rfl
  fields _ _ := rfl
  charges _ _ _ := rfl
  boosts := B.fock.boost
  action _ _ := rfl
  comparison _ := (LinearIsometryEquiv.refl ℂ H.E).toLinearIsometry
  injections := rfl
  readings := []
  selected := rfl
  operation req := some req.proposed
  implements _ := rfl

def elementaryRealization : Realized c :=
  ⟨elementaryContinuum T L, elementaryPrescription B r, elementarySolution T L U⟩

theorem freeReturn (out : Bool) (t : ℝ) (v : H.E) :
    let x := elementaryRealization T L U
    x.wait (-t) (x.Q.comparison out (x.θ.comparison.phaseShift out t (x.F.free t v))) = v := by
  change T.V (- -t, 0) (B.fock.free t v) = v
  rw [← T.time, T.groupLaw, show ((- -t, 0) : Four) + (-t, 0) = 0 by ext <;> simp, T.identity]

theorem freeInverse (out : Bool) (t : ℝ) (v : H.E) :
    let x := elementaryRealization T L U
    x.F.free (-t) ((x.θ.comparison.phaseShift out t).symm
      ((x.Q.comparison out).toContinuousLinearMap.adjoint (x.wait t v))) = v := by
  let I : Iso H H := (LinearIsometryEquiv.refl ℂ H.E).toLinearIsometry
  change B.fock.free (-t) (I.toContinuousLinearMap.adjoint (I (T.V (-t, 0) v))) = v
  rw [Recognition.adjointIso, ← T.time, T.groupLaw, show ((- -t, 0) : Four) + (-t, 0) = 0 by ext <;> simp, T.identity]

theorem point (h : Inequivalent B.cut) : ElementaryPoint (elementaryRealization T L U) :=
  ⟨fun _ => rfl, fun _ => rfl, ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ => rfl, h⟩

/-- A plan and oriented operators for the specified continuum. There is just one placement
at a site, even for the infinite-degree law. -/
structure Approximation (c : Constants) (C : Continuum c.hbar) where
  plan : Plan c
  operators : SiteOperators plan
  place : Placement operators.regulator C
  degree : DegreeEstimates operators.regulator
  finite : ∀ bg bs, Rectangle operators.regulator C place bg bs actualLevel
  entire : ∀ bg bs, Rectangle operators.regulator C place bg bs (fun _ => none)

theorem Approximation.fit {C : Continuum c.hbar} (a : Approximation c C) :
    FullFit a.operators.regulator C a.place :=
  fullFitOfEstimates a.operators.controls a.degree a.finite a.entire

structure ElementaryInputs (c : Constants) where
  H : Hilbert
  boundary : BoundaryData c H
  free : FreeOrbit boundary.fock
  laws : CutLaws boundary
  inequivalent : Inequivalent boundary.cut
  approximation : Approximation c (elementaryContinuum free laws)

def ElementaryInputs.witness (a : ElementaryInputs c) : Realized c :=
  elementaryRealization a.free a.laws a.approximation.place

theorem ElementaryInputs.realizes (a : ElementaryInputs c) :
    ElementaryPoint a.witness ∧ FullFit a.witness.Q.cutoff a.witness.C a.witness.Q.embed :=
  ⟨point a.free a.laws a.approximation.place a.inequivalent, a.approximation.fit⟩

/-- Existence of the construction data for each positive pair of constants. -/
def Suppliers : Prop := ∀ c : Constants, Nonempty (ElementaryInputs c)

theorem elementaryOfSuppliers (h : Suppliers) : Elementary := by
  intro c
  obtain ⟨a⟩ := h c
  exact ⟨a.witness, a.realizes⟩

end QG.Construction
