import QG.Scalar.Measurements.Area.Traces.ScalarDuality
import QG.Scalar.Measurements.Area.Traces.Moving
import QG.Scalar.Measurements.Area.Traces.Flat

/-! Join the physical flux and trace tests on the single marked inverse.
The annular observer and the nonlinear observer use their own physical metrics. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory Barriers

variable {c : Constants} {x : Realized c} {I : Band}

namespace Cone

def TensorFlux (c : Constants) (I : Band) : Prop :=
  ∀ {z : Amp}, Annular z → ∀ {U}, Canonical.FlatCone.RaysAt c I z U →
    ∀ {Y}, smoothList Y I.range → ∀ {j : ModeIndex}, j.type ≠ .scalar →
      let g := transformShape Y j
      let f := fun r => deriv (Canonical.FlatCone.profile c modes z U j) r * g r
      IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), f r) =
        c.hbar * (pairAmp z ((markedModeInverse c I).mode j g)).im

theorem duality (flux : TensorFlux c I) : (markedModeInverse c I).ModeDuality modes := by
  intro z hz
  obtain ⟨U,hU⟩ := Sky.annular_rays c I hz
  refine ⟨U,hU,fun Y hY j => ?_⟩
  by_cases hj : j.type = .scalar
  · exact markedModeInverse_scalarFlux c I hz hU hY hj
  · exact flux hz hU hY hj

end Cone

namespace Sky

def datum (c : Constants) (I : Band) (Y : Profile) : Amp :=
  (Cone.markedModeInverse c I).inverse (transformShape Y)

def observerRays (e : Canonical.Background x) (I : Band) (Y : Profile) : ℝ → Rays :=
  bundle e (toEnergy c (datum c I Y)) (2*I.center,0)

def ScalarRead (c : Constants) (I : Band) : Prop :=
  ∀ {Y}, smoothList Y I.range → SmoothEnergy (toEnergy c (datum c I Y)) →
    ∀ {t : ℝ}, 0 < t → ∀ {j : ModeIndex}, j.type = .scalar →
      flatScalarModeTrace c modes I (datum c I Y) j t = Y j t

def TensorRead (e : Canonical.Background x) (I : Band) : Prop :=
  ∀ {Y}, smoothList Y I.range → SmoothEnergy (toEnergy c (datum c I Y)) →
    ∀ {t : ℝ}, 0 < t → ∀ {j : ModeIndex}, j.type ≠ .scalar →
      let y := toEnergy c (datum c I Y)
      t / c.kappa * readTensor modes j (fun n =>
        deriv (fun a => shape (metric e y a) (observerRays e I Y a) n t) 0) = Y j t

variable (e : Canonical.Background x)

theorem weak_bundle (hs : ScalarRead c I) (ht : TensorRead e I)
    {Y : Profile} (hY : smoothList Y I.range) (hy : SmoothEnergy (toEnergy c (datum c I Y))) :
    Canonical.Null.WeakBundle e modes I Y (datum c I Y) (observerRays e I Y) := by
  have hu := geometric_bundle e hy (2*I.center,0)
  refine ⟨hu.1,hu.2.1,fun B hB => ⟨hu.2.2 B hB,?_⟩⟩
  intro t ht' j
  by_cases hj : j.type = .scalar
  · exact (scalar_trace (I := I) e hy hu modes hj ht'.1).trans (hs hY hy ht'.1 hj)
  · simp only [variationTrace,hj,ite_false]
    exact ht hY hy ht'.1 hj

def flatInverse (flux : Cone.TensorFlux c I) (hs : ScalarRead c I) (ht : TensorRead e I) :
    FlatInverse e modes I :=
  (Cone.markedModeInverse c I).toFlatInverse (observerRays e I) (Cone.duality flux)
    (fun _ hY hy => weak_bundle e hs ht hY hy)

end Sky
end QG.Scalar.Measurements.Area
