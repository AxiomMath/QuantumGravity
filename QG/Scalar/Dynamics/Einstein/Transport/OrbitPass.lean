import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcEntry
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

/-! The signed pair of classical paths on the physical dyad. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private pass_time from QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {W : Windows} {N j₀ : ℕ} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {δ a : ℝ} {j : ℕ → ℕ} {sign : Bool}
    {L : ℕ → ℝ} {x y : ℕ → Amp} {f : ℕ → ℝ → Amp}

def OrbitPass (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ → ℕ) (sign : Bool) (L : ℕ → ℝ) (x y : ℕ → Amp) : Prop :=
  let t : ℝ := if sign then 1 else -1
  ∃ f g : ℕ → ℝ → Amp, OrbitArc C w δ a j (!sign) L x f ∧
    OrbitArc C w δ a j sign L (fun n => f n t) g ∧ y = fun n => g n t

theorem OrbitArc.end_entry (h : OrbitArc C w δ a j sign L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    {t : ℝ} (ht : |t| ≤ 1) : BroadEntry c L (fun _ => 1) (fun n => f n t) :=
  h.entry hw hL hx (q := fun _ => t) (fun _ => abs_le.mp ht)

theorem OrbitPass.entry (h : OrbitPass C w δ a j sign L x y)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x) :
    BroadEntry c L (fun _ => 1) y := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  have ht := pass_time sign
  exact hg.end_entry hw hL (hf.end_entry hw hL hx ht) ht

theorem orbit_pass (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (hδ : 0 < δ) (ha : 0 < a) (sign : Bool) (hL : Tendsto L atTop atTop)
    {A : ℝ} (hA : 0 < A) (hTop : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hx : BroadEntry c L (fun _ => 1) x) : ∃ y, OrbitPass C w δ a j sign L x y := by
  obtain ⟨f,hf⟩ := orbit_motion C hw hδ ha (!sign) hL hA hTop (orbit_bounded_input hx)
  have hMid := hf.end_entry hw hL hx (pass_time sign)
  obtain ⟨g,hg⟩ := orbit_motion C hw hδ ha sign hL hA hTop (orbit_bounded_input hMid)
  exact ⟨_,f,g,hf,hg,rfl⟩

theorem OrbitArc.subseq (h : OrbitArc C w δ a j sign L x f)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    OrbitArc C w δ a (j ∘ φ) sign (L ∘ φ) (x ∘ φ) (f ∘ φ) := by
  obtain ⟨R,hR,hMove⟩ := h.motion
  exact ⟨fun n => h.start (φ n),fun n => h.valid (φ n),fun n => h.weighted (φ n),
    ⟨R,hR,hφ.eventually hMove⟩,fun m => hφ.eventually (h.growth m),
    fun m ε hε => hφ.eventually (h.drift m ε hε)⟩

theorem OrbitPass.subseq (h : OrbitPass C w δ a j sign L x y)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    OrbitPass C w δ a (j ∘ φ) sign (L ∘ φ) (x ∘ φ) (y ∘ φ) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  exact ⟨f ∘ φ,g ∘ φ,hf.subseq hφ,hg.subseq hφ,rfl⟩

end QG.Scalar.Dynamics.Einstein
