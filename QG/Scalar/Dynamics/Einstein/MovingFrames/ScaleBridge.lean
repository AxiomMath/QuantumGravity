import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingNormal
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleSteps

/-! A single flight between two moving changes of frame. The
comparison uses the value of each frame on either side. Only
the clock with free propagation varies in the ideal calculation. -/

noncomputable section
open Filter
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {U V : ℕ → Unitary H H} {A B : ℕ → ℝ → Unitary H H}

/-- Bounds for the two directions of a single frame apply to pairs,
by taking the difference before acting with that common frame. -/
theorem ScaleTransport.same
    (h : ∀ {p u}, ScaleColumn E s p u →
      ScaleColumn E s p (fun n => U n (u n)) ∧
      ScaleColumn E s p (fun n => (U n).symm (u n))) :
    ScaleTransport E s U U := by
  constructor
  · intro p u v hp
    exact ⟨(h hp.actual).1,(h hp.ideal).1,by simpa only [map_sub] using (h hp.gap).1⟩
  · intro p u v hp
    exact ⟨(h hp.actual).2,(h hp.ideal).2,by simpa only [map_sub] using (h hp.gap).2⟩

theorem ScaleTransport.ideal (h : ScaleTransport E s U V) : ScaleTransport E s V V :=
  ScaleTransport.same (fun hu =>
    ⟨(h.forward (ScalePair.same hu)).ideal,(h.backward (ScalePair.same hu)).ideal⟩)

theorem ScaleMoving.inverse (h : ScaleMoving E s A) :
    ScaleMoving E s (fun n t => (A n t).symm) := by
  obtain ⟨c,hc,h₁,h₂⟩ := h
  refine ⟨fun n t => conj (c n t),fun n t => by rw [Complex.norm_conj,hc],h₂,?_⟩
  simpa only [starRingEnd_self_apply,LinearIsometryEquiv.symm_symm] using h₁

theorem ScaleMoving.transport (h : ScaleMoving E s A) :
    ScaleTransport E s (fun n => A n 0) (fun n => A n 0) :=
  ScaleTransport.same h.values

theorem ScaleTransport.between (h : ScaleTransport E s U V)
    (ha : ScaleMoving E s A) (hb : ScaleMoving E s B) :
    let D (W : ℕ → Unitary H H) (n : ℕ) (t : ℝ) :=
      ((A n t).trans (W n)).trans (B n t).symm
    ScaleTransport E s (fun n => D U n 0) (fun n => D V n 0) ∧ ScaleMoving E s (D V) :=
  ⟨(ha.transport.trans h).trans hb.inverse.transport,
    (ha.trans (ScaleMoving.fixed h.ideal)).trans hb.inverse⟩

end QG.Scalar.Fields
