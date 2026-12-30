import QG.Cutoffs.Counts

/-! Recover the continuum action from the bounded calibration sample.
All tests use the same site unitary as the mixed columns. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Recognition

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {Z : Values H}

def waitSample (f : Label) (t : ℝ) : Sample 1 :=
  (fun _ => (f,0,⟨0,le_rfl⟩),fun _ => t)

def Calibrated (D : Dynamics H hbar) (Z : Values H) : Prop :=
  ∀ f t, Z 1 [.heat 0,.disp 0] (waitSample f t) = D.S.act (.wait t) (D.displaced f)

theorem Runs.calibrated (h : Runs D Z) : Calibrated D Z := by
  intro f t
  have he : labelAt (waitSample f t) 0 = f := by simp [labelAt, waitSample]
  rw [h.heat,h.disp,h.start,he]
  change flight D ⟨0,le_rfl⟩ t (D.displaced f) = _
  rw [← zero_add t, flightAdd, flightZero, zero_add]

theorem displacedZero (D : Dynamics H hbar) : D.displaced 0 = D.S.vacuum := by
  have h : D.S.act (.disp ((0:ℝ) • (0:Label))) D.S.vacuum =
      (D.field 0).bounded (wave 0) D.S.vacuum := (D.stone 0).1 0 _
  rw [zero_smul, waveZero, boundedOne] at h
  exact h

variable {A : Arrays hbar} {C : Continuum hbar} {J : ∀ i, Unitary (A.H i) C.H}

/-- These single waits on single translates suffice on the dense
continuum domain. The case t=0 includes the vacuum comparison. -/
def WaitLimits (A : Arrays hbar) (C : Continuum hbar) (J : ∀ i, Unitary (A.H i) C.H) : Prop :=
  ∀ f t, Tendsto (fun i => J i ((A.osc i).dyn.S.act (.wait t) ((A.osc i).dyn.displaced f)))
    A.grid.tail (𝓝 (C.D.S.act (.wait t) (C.D.displaced f)))

namespace WaitLimits

variable (h : WaitLimits A C J)
include h

theorem translates (f : Label) :
    Tendsto (fun i => J i ((A.osc i).dyn.displaced f)) A.grid.tail (𝓝 (C.D.displaced f)) := by
  simpa only [waitZero] using h f 0

theorem vacuum :
    Tendsto (fun i => J i (A.osc i).dyn.S.vacuum) A.grid.tail (𝓝 C.D.S.vacuum) := by
  simpa only [displacedZero] using h.translates 0

/-- The second displacement follows from the projected symplectic
phases on the original rectangular filter. -/
theorem onTranslate (b : Letter Label) (f : Label) :
    Tendsto (fun i => J i ((A.osc i).dyn.S.act b ((A.osc i).dyn.displaced f)))
      A.grid.tail (𝓝 (C.D.S.act b (C.D.displaced f))) := by
  cases b with
  | wait t => exact h f t
  | disp z =>
    have hp := continuous_phase hbar
    have he := ((hp.tendsto _).comp (A.pairing z f)).smul (h.translates (z+f))
    simpa only [Dynamics.displaced,System.weyl,map_smul,C.skew,Function.comp_apply] using he

theorem strong (b : Letter Label) (x : C.H.E) :
    Tendsto (fun i => conjugate (J i) ((A.osc i).dyn.S.act b) x)
      A.grid.tail (𝓝 (C.D.S.act b x)) := by
  let V i := conjugate (J i) ((A.osc i).dyn.S.act b)
  apply strongOnTotal (coreTotal C.core) V (C.D.S.act b) _ x
  intro f
  have ht : Tendsto (fun i => V i (J i ((A.osc i).dyn.displaced f))) A.grid.tail
      (𝓝 (C.D.S.act b (C.D.displaced f))) := by
    simp only [V, conjugate_apply]
    exact h.onTranslate b f
  refine ht.congr_dist ?_
  simp only [show ∀ i u v, dist (V i u) (V i v) = dist u v from fun i => (V i).isometry.dist_eq]
  exact tendsto_iff_dist_tendsto_zero.mp (h.translates f)

theorem energy : CharLimits (fun i => (A.osc i).dyn.energy) C.D.energy J A.grid.tail := by
  intro v t
  simp only [energyLaw]
  exact ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (h.strong (.wait (-t*hbar)) v)).congr
    fun i => transportedInner (J i) _ _

theorem field (z : Label) :
    CharLimits (fun i => (A.osc i).dyn.field z) (C.D.field z) J A.grid.tail := by
  intro v t
  simp only [fieldLaw]
  exact ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (h.strong (.disp (t • z)) v)).congr
    fun i => transportedInner (J i) _ _

end WaitLimits
end QG.Cutoffs
