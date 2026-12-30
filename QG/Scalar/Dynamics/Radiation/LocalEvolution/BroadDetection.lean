import QG.Scalar.Dynamics.Radiation.ThinShells.BroadTrace
import QG.Scalar.Dynamics.Radiation.Shares.BroadReach

/-! The two properties used to select positions along a family of moving centres. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- Only the dated forward arcs are used in the two comparisons.
The backward end is reached separately by a full signed pass. -/
structure BroadReachArcs {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (δ a : ℝ) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop where
  comp : ∀ {L x φ}, P L x → Tendsto φ atTop atTop → P (L ∘ φ) (x ∘ φ)
  arc : ∀ {j : ℕ → ℕ} {i : Bool} {L b x f}, Tendsto L atTop atTop → Tendsto b atTop (𝓝 0) →
    BroadEntry c L b x → P L x → OpeningArc C w δ a j i L x f →
    (∀ᶠ n in atTop, L n^(99/100:ℝ)/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*L n) →
    ∀ {t : ℕ → ℝ}, (∀ n, t n ∈ uIcc 0 1) → P L (fun n => f n (t n))

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    {F : Bool → NewtonLocalGroup c} {w : SplittingWindows N c}
    {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}
    {L b : ℕ → ℝ} {x y : ℕ → Amp}

variable {A : ℕ → Set RealFrameAmbient}

theorem BroadReach.detection (h : BroadReach C w δ a A P) (hA : ∀ j, TotallyBounded (A j)) :
    BroadDetection c W P := by
  obtain ⟨G,hG,menu⟩ := broad_hit_menu c A hA
  refine ⟨G,hG,?_⟩
  intro L b x hL hb hx hLarge hm R D v hv p hp
  filter_upwards [h.menu hm hx hL,menu hL hb hx hLarge hv p hp] with n cover test
  exact fun j hlo hhi => test j hlo hhi (cover j hlo hhi)

theorem BroadReach.arcs (h : BroadReach C w δ a A P) : BroadReachArcs C w δ a P := by
  refine ⟨h.comp,?_⟩
  intro j i L b x f _ _ _ hx hf hm t ht
  exact h.arc hx hf (hm.mono fun _ hn => hn.2)
    (fun n => uIcc_subset_Icc (by norm_num) (by norm_num) (ht n))

end QG.Scalar.Dynamics.Radiation
