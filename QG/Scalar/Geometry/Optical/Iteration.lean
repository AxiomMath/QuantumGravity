import QG.Scalar.Geometry.Optical.Implicit
import QG.Scalar.Geometry.Optical.Segments
import QG.Scalar.Measurements.Stations.Cells.StationCellLift
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Units

/-! Analytic equations for the incoming area derivative, the differentiated
scalar and the logarithmic derivative of the incoming slope. -/

noncomputable section
open Set Filter
open scoped Topology

namespace QG.Scalar.Geometry.Optical

open QG.Scalar.Measurements.Stations (stationCellLift)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The equatorial functions of signed amplitude, shape and v. -/
structure Initial where
  B : Plane × ℝ → ℝ
  h : Plane × ℝ → ℝ
  slope : AnalyticAt ℝ B 0
  jet : AnalyticAt ℝ h 0
  flat : B 0 = 1

/-- Analytic parameters (amplitude, shape) and the two null coordinates. -/
abbrev Argument := Plane × Plane

abbrev State := Profile × Profile × Profile

private def traceArg : Argument →L[ℝ] C(Segment, Plane × ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => ⟨fun x => (a.1,x.2.val a.2), by fun_prop⟩
    map_add' := fun a b => ContinuousMap.ext fun x => Prod.ext rfl (x.2.val.map_add a.2 b.2)
    map_smul' := fun c a => ContinuousMap.ext fun x => Prod.ext rfl (x.2.val.map_smul c a.2) }

private theorem trace_lift {f : Plane × ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    ∃ g : Argument → Profile, AnalyticAt ℝ g 0 ∧
      ∀ᶠ a in 𝓝 (0 : Argument), ∀ x, g a x = f (a.1,(point a.2 x).2) := by
  obtain ⟨A,hA,hg⟩ := stationCellLift (X := Segment) h
  refine ⟨fun a => A (traceArg a),hA.fun_comp_of_eq (ContinuousLinearMap.analyticAt (F := C(Segment, Plane × ℝ)) traceArg (0 : Argument)) (map_zero _),?_⟩
  have ht : Tendsto traceArg (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (traceArg.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually hg] with a ha
  intro x
  rw [ha x,zero_add]
  rfl

/-- The harmless inverse is the inverse of the mean slope at the
regular axis, which equals one at the flat seed. -/
def scalarSlope (s : State) : Profile :=
  (-2 : ℝ) • (alongAxis 1 (alongAxis 0 s.1 * s.2.1) * (Ring.inverse (alongAxis 0 s.1))^2)

def timeSpan (p : Plane) : Profile := first p + second p

def offset (p : Plane) : Profile := (1/2 : ℝ) • (first p - second p)

def signedArea (p : Plane) (s : State) : Profile := offset p * alongAxis 0 s.1

def coefficient (p : Plane) (s : State) : Profile :=
  s.1 * (exchange s.1 + (2 : ℝ) • (signedArea p s * s.2.2))

def scalarSource (γ : ℝ) (p : Plane) (s : State) : Profile :=
  (γ/16) • (coefficient p s * signedArea p s * scalarSlope s ^ 3) -
    (3/2 : ℝ) • (s.1 * s.2.2 * scalarSlope s) - s.2.2 * s.2.1

def focusing (γ : ℝ) (p : Plane) (s : State) : Profile :=
  (γ/8) • (offset p * alongAxis 2
    (coefficient p s * (alongAxis 0 s.1 * scalarSlope s)^2) * (Ring.inverse (alongAxis 0 s.1))^2)

def iterate (γ : ℝ) (B h : Argument → Profile) (w : Argument × State) : State :=
  (B w.1 + timeSpan w.1.2 * fromInitial (w.2.1 * w.2.2.2),
    h w.1 + timeSpan w.1.2 * fromInitial (scalarSource γ w.1.2 w.2),
    focusing γ w.1.2 w.2)

theorem iterate_axis (γ : ℝ) (B h : Argument → Profile) (a : Plane) (s : State) :
    iterate γ B h ((a,0),s) = (B (a,0),h (a,0),0) := by
  simp [iterate,timeSpan,focusing,offset]

private theorem iterate_analytic (γ : ℝ) {B h : Argument → Profile} (hB : AnalyticAt ℝ B 0)
    (hh : AnalyticAt ℝ h 0) (s : State) (hs : s.1 = 1) :
    AnalyticAt ℝ (iterate γ B h) (0,s) := by
  let w : Argument × State := (0,s)
  have ha : AnalyticAt ℝ (fun q : Argument × State => q.1) w := analyticAt_fst
  have hp := analyticAt_snd.fun_comp ha
  have hu := (ContinuousLinearMap.analyticAt (E := Plane) (F := Profile) first _).fun_comp hp
  have hv := (ContinuousLinearMap.analyticAt (E := Plane) (F := Profile) second _).fun_comp hp
  have hd : AnalyticAt ℝ (fun q : Argument × State => timeSpan q.1.2) w := hu.fun_add hv
  have hx : AnalyticAt ℝ (fun q : Argument × State => offset q.1.2) w :=
    analyticAt_const.fun_smul (hu.fun_sub hv)
  have hS : AnalyticAt ℝ (fun q : Argument × State => q.2) w := analyticAt_snd
  have hb := analyticAt_fst.fun_comp hS
  have hj := analyticAt_fst.fun_comp (analyticAt_snd.fun_comp hS)
  have hl := analyticAt_snd.fun_comp (analyticAt_snd.fun_comp hS)
  have lin (L : Profile →L[ℝ] Profile) := ContinuousLinearMap.analyticAt
    (E := Profile) (F := Profile) L
  have m {f g : Argument × State → Profile} (hf : AnalyticAt ℝ f w) (hg : AnalyticAt ℝ g w) :
      AnalyticAt ℝ (fun q => f q * g q) w :=
    AnalyticAt.fun_mul (𝕜 := ℝ) (A := Profile) hf hg
  have pow {f : Argument × State → Profile} (hf : AnalyticAt ℝ f w) (i : ℕ) :
      AnalyticAt ℝ (fun q => f q ^ i) w :=
    AnalyticAt.fun_pow (𝕜 := ℝ) (A := Profile) hf i
  have sm (k : ℝ) {f : Argument × State → Profile} (hf : AnalyticAt ℝ f w) :
      AnalyticAt ℝ (fun q => k • f q) w := analyticAt_const.fun_smul hf
  have hP := (lin (alongAxis 0) _).fun_comp hb
  have hInv : AnalyticAt ℝ Ring.inverse (1 : Profile) :=
    analyticAt_inverse (𝕜 := ℝ) (A := Profile) 1
  have hI := pow (hInv.fun_comp_of_eq hP
    (show alongAxis 0 s.1 = (1 : Profile) by rw [hs,alongAxis_one])) 2
  have hT : AnalyticAt ℝ (fun q : Argument × State => scalarSlope q.2) w :=
    sm (-2) (m ((lin (alongAxis 1) _).fun_comp (m hP hj)) hI)
  have hr := m hx hP
  have hE : AnalyticAt ℝ (fun q : Argument × State => coefficient q.1.2 q.2) w :=
    m hb (((lin exchange _).fun_comp hb).fun_add (sm 2 (m hr hl)))
  have hg : AnalyticAt ℝ (fun q : Argument × State => scalarSource γ q.1.2 q.2) w :=
    ((sm (γ/16) (m (m hE hr) (pow hT 3))).fun_sub
      (sm (3/2) (m (m hb hl) hT))).fun_sub (m hl hj)
  refine ((hB.fun_comp_of_eq ha rfl).fun_add (m hd ((lin fromInitial _).fun_comp (m hb hl)))).prod
    (((hh.fun_comp_of_eq ha rfl).fun_add (m hd ((lin fromInitial _).fun_comp hg))).prod ?_)
  exact sm (γ/8) (m (m hx ((lin (alongAxis 2) _).fun_comp (m hE (pow (m hP hT) 2)))) hI)

def Initial.base (d : Initial) : State := (1,ContinuousMap.const Segment (d.h 0),0)

theorem Initial.iteration (d : Initial) (γ : ℝ) :
    ∃ (B h : Argument → Profile) (g : Argument → State), g 0 = d.base ∧ AnalyticAt ℝ g 0 ∧
      ∀ᶠ a in 𝓝 (0 : Argument), Branch (iterate γ B h) g a ∧
        (∀ x, B a x = d.B (a.1,(point a.2 x).2)) ∧
        (∀ x, h a x = d.h (a.1,(point a.2 x).2)) := by
  obtain ⟨B,hB,hBe⟩ := trace_lift d.slope
  obtain ⟨h,hh,hhe⟩ := trace_lift d.jet
  have h0 (s : State) : iterate γ B h (0,s) = d.base := by
    change iterate γ B h ((0,0),s) = d.base
    rw [iterate_axis]
    have hB₀ : B 0 = 1 := by
      ext x
      simp only [hBe.self_of_nhds x,Prod.fst_zero,Prod.snd_zero,point_zero]
      exact d.flat
    have hh₀ : h 0 = ContinuousMap.const Segment (d.h 0) := by
      ext x
      simp only [hhe.self_of_nhds x,Prod.fst_zero,Prod.snd_zero,point_zero]
      rfl
    exact Prod.ext hB₀ (Prod.ext hh₀ rfl)
  obtain ⟨g,hg₀,hg,hge⟩ := analytic_fixed (iterate_analytic γ hB hh d.base rfl) h0
  exact ⟨B,h,g,hg₀,hg,hge.and (hBe.and hhe)⟩

end QG.Scalar.Geometry.Optical
