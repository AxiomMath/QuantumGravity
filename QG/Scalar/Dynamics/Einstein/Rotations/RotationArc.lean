import QG.Scalar.Dynamics.Einstein.MarkedWords.CutArc
import QG.Scalar.Dynamics.Einstein.Rotations.RotationScreen
import QG.Scalar.Dynamics.Einstein.Rotations.ScreenFitted
import QG.Scalar.Dynamics.Radiation.Profiles.BroadQuadraticForms
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentSmall

/-! `sp:II:dy:global-motion`. Use the joint quadratic flow on the retained colour, together
with its own symplectic implementer. The centre can have a nonzero limiting energy. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {δ a t : ℝ} {j : ℕ → ℕ} {b : Bool} {L : ℕ → ℝ}
    {y g : ℕ → ℝ → Amp} {α : ℕ → ℝ → ℝ}
    {G : ℕ → Spectrum completedHilbert}
    {U : ℕ → ℝ → Unitary completedHilbert completedHilbert}

/-- The size test here is on the actual colour path. The small
Hessian estimate treats its multiplier in the weighted tangent norm. -/
theorem rotation_arc (hw : Scheduled W j₀ w)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hm : ∀ᶠ n in atTop, (r (j n))^(2/3:ℝ) ≤ (L n)^(98/100:ℝ))
    (hδ : 0 < δ) (ha : 0 < a)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) b (L n) t (y n) (g n) (α n))
    (hD : BroadExtra c L t y)
    {H : ℝ} (hB : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      xNorm 2 (y n s) ≤ H ∧ normAmp (toAmp c (y n s)) ≤ H)
    (hU : ∀ n, Stone (G n) (U n))
    (hDefect : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 t) →
      BroadJointDefect C w δ a j b L (fun n => y n (q n)) G) :
    RotationCut c L (fun n => broadLabel c (L n) (y n) 0)
      (fun n => broadLabel c (L n) (y n) t) (fun n => U n ((-1/c.hbar)*t)) := by
  obtain ⟨A,hA,hForms⟩ := broad_quadratic_forms hw hPay hL hδ ha hc hD
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨V,hV⟩ := broad_joint_evolution hJ hL (-1/c.hbar) A
    (hA.mono fun _ h => h.1) (hForms _ (.inl rfl))
  have hLift := hA.mono fun _ h => h.2
  have hScreen : ScreenFlow completedSectors (fun n => V n 0 t) := by
    refine screen_fitted hδ ha hc ?_ A V hLift hV
    intro ε hε
    filter_upwards [hc,hB,broad_tangent_small C hw hPay hL hj hm hδ ha H hε] with n hn hb hs
    intro s hMem hl hf I hI
    obtain ⟨hY,_,hS⟩ := hn.symbol s hMem
    exact (hs hY (hb s hMem).1 (hb s hMem).2 hS).2 I hI
  obtain ⟨R,hR,hImpl⟩ := hScreen.rotation
  obtain ⟨R',he,hCut⟩ := cut_arc hL hc hLift hV hU hDefect hImpl
  exact ⟨R',hR.congr he.symm,hCut⟩

end QG.Scalar.Dynamics.Einstein
