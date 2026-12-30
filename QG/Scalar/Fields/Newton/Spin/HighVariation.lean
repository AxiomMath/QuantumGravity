import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSandwich
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileHessian
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadDifferentialAlgebra

/-! The linear and quadratic displacement identities at fixed scale.
The unbounded part of the differential is a scalar time change. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local notation "EndJ[" c "]" =>
  Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1))

/-- The free part may act on the entire frequency axis. The remaining
differential is continuous on the screened amplitude space. -/
def HighHessian (c : Constants) (I : Set ℝ) (Q : ℝ → EndJ[c]) : Prop :=
  ∃ (rate : ℝ → ℝ) (R : ℝ → ValidAmp → Amp), ContinuousOn rate I ∧
    BroadDifferential I R ∧ ∀ s ∈ I, BroadHessianAt c
      (fun v => rate s • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) v.val) + R s v) (Q s)

/-- The two ordinary variations of the displaced physical row. -/
def HighVariation (c : Constants) (I : Set ℝ) (B Q : ℝ → EndJ[c]) : Prop :=
  (∃ p : ℝ → Amp, BroadSmoothCurve I p ∧ ∀ s ∈ I, BroadLine c (p s) (B s)) ∧
    HighHessian c I Q

variable {c : Constants} {I : Set ℝ} {A B D Q : ℝ → EndJ[c]}

theorem HighHessian.regular {R : ℝ → ValidAmp → Amp} (hR : BroadDifferential I R)
    (hD : ∀ s ∈ I, BroadHessianAt c (R s) (D s)) : HighHessian c I D := by
  refine ⟨fun _ => 0,R,continuousOn_const,hR,fun s hs => ?_⟩
  simp only [zero_smul,zero_add]
  exact hD s hs

theorem HighHessian.add (hA : HighHessian c I A) (hB : HighHessian c I B) :
    HighHessian c I (fun s => A s + B s) := by
  obtain ⟨a,R,ha,hR,hA⟩ := hA
  obtain ⟨b,S,hb,hS,hB⟩ := hB
  refine ⟨fun s => a s+b s, fun s x => R s x+S s x,ha.add hb,hR.add hS,fun s hs => ?_⟩
  simpa only [add_smul,add_add_add_comm] using (hA s hs).add (hB s hs)

theorem HighHessian.smul (h : HighHessian c I Q) {a : ℝ → ℝ} (ha : ContinuousOn a I) :
    HighHessian c I (fun s => (a s : ℂ) • Q s) := by
  obtain ⟨b,R,hb,hR,h⟩ := h
  refine ⟨fun s => a s*b s,fun s x => a s • R s x,ha.mul hb,hR.smul ha,fun s hs => ?_⟩
  simpa only [smul_add,smul_smul] using (h s hs).smul (a s)

theorem HighHessian.product {p q : ℝ → Amp} (hp : BroadSmoothCurve I p)
    (hq : BroadSmoothCurve I q) (hA : ∀ s ∈ I, BroadLine c (p s) (A s))
    (hB : ∀ s ∈ I, BroadLine c (q s) (B s)) : HighHessian c I (fun s => A s * B s) :=
  .regular (hp.product hq) (fun s hs => (hA s hs).productAt (hB s hs))

namespace HighVariation

theorem zero (c : Constants) (I : Set ℝ) : HighVariation c I (fun _ => 0) (fun _ => 0) :=
  ⟨⟨fun _ => 0, (BroadDifferential.zero I).curve (fun _ => ⟨0,zero_amplitude⟩)
    continuousOn_const,fun _ _ => BroadLine.zero c⟩, HighHessian.regular
    (BroadDifferential.zero I) (fun _ _ v _ => BroadHessian.zero c v.val)⟩

theorem add (h : HighVariation c I A D) (g : HighVariation c I B Q) :
    HighVariation c I (fun s => A s + B s) (fun s => D s + Q s) := by
  obtain ⟨p,hp,hA⟩ := h.1
  obtain ⟨q,hq,hB⟩ := g.1
  exact ⟨⟨_,hp.add hq,fun s hs => (hA s hs).add (hB s hs)⟩, h.2.add g.2⟩

theorem smul (h : HighVariation c I A D) {a : ℝ → ℝ} (ha : ContinuousOn a I) :
    HighVariation c I (fun s => (a s : ℂ) • A s) (fun s => (a s : ℂ) • D s) := by
  obtain ⟨p,hp,hA⟩ := h.1
  exact ⟨⟨_,hp.smul ha,fun s hs => (hA s hs).smul (a s)⟩, h.2.smul ha⟩

/-- Differentiate the ordered sandwich on the common core. Both
orders of its mixed product occur before taking any estimates. -/
theorem sandwich (h : HighVariation c I A D) (g : HighVariation c I B Q)
    {φ α : ℝ → ℝ} (hφ : ContinuousOn φ I) (hα : ContinuousOn α I) :
    HighVariation c I
      (fun s => newtonCubicFirst (φ s) (α s) (A s) (B s))
      (fun s => newtonCubicSecond (φ s) (α s) (A s) (D s) (B s) (Q s)) := by
  have hTwo : ContinuousOn (fun s => 2 * φ s) I := continuousOn_const.mul hφ
  have hFirst := ((h.smul (hTwo.mul hα)).add (g.smul (hφ.pow 2))).1
  obtain ⟨p,hp,hA⟩ := h.1
  obtain ⟨q,hq,hB⟩ := g.1
  have hMix := (HighHessian.product hp hq hA hB).add (HighHessian.product hq hp hB hA)
  have hLast := (HighHessian.product hp hp hA hA).add (h.2.smul hTwo)
  exact ⟨hFirst, ((g.2.smul (hφ.pow 2)).add (hMix.smul hφ)).add (hLast.smul hα)⟩

end HighVariation

end QG.Scalar.Fields
