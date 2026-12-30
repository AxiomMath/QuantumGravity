import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlatLeading
import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlatJoint
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadInnerIdentity
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass

/-! Simultaneous leading and corrected comparison for a full inner colour, on
a signed arc whose occupation profiles are constant along the whole path. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

variable {t : ℝ} {b : Bool} {u g : ℕ → ℝ → Amp} {α : ℕ → ℝ → ℝ}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

theorem broad_flat_motion
    (Y : NewtonRows Z visible E₀ δ a) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (hδ : 0 < δ) (ha : 0 < a) (hy : BroadColourLabels c W L t u)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C Z.window δ a (j n) b (L n) t
      (u n) (g n) (α n))
    (hD : BroadExtra c L t u) (hFlat : BroadFlatArc c W L t u)
    {H : ℝ} (hi : ∀ᶠ n in atTop, normAmp (toAmp c (u n 0)) ≤ H) :
    BroadMotion (base c) completedSectors L (fun n => broadLabel c (L n) (u n) 0)
      (fun n => broadLabel c (L n) (u n) t) (fun _ => (F b).flow ((-1/c.hbar)*t)) := by
  let G := broadRawGroup Y false b 0
  rw [broad_inner_flow Y hF b G]
  obtain ⟨A,hA,hForms⟩ := broad_quadratic_forms Z.scheduled hPay hL hδ ha hc hD
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨V,hV⟩ := broad_joint_evolution hJ hL (-1/c.hbar) A (hA.mono fun _ h => h.1)
    (hForms _ (.inl rfl))
  obtain ⟨_,hW,hSol⟩ := broad_leading_transport hF hL A hA (hForms _ (.inr rfl))
  have h := broad_tangent_path Z.scheduled hPay hL hj hm hδ ha hy hc hi
  have hT := broad_fitted_tangent hδ ha hc
    (fun ε hε => (h ε hε).mono (fun _ h s hs => (h s hs).2.2))
  have hLead := broad_flat_leading Y hF hL hj hm hδ ha hy hW hFlat (hc.and hSol) G
  have hLift := hA.mono fun _ h => h.2
  refine ⟨hLead,broad_arc_vacuum hL hc hLift hV (fun _ => G.stone) ?_ (hT A V hLift hV)⟩
  intro q hq
  obtain ⟨hLabels,hIntervals,_⟩ := hy id tendsto_id q hq
  have hValid := hc.mono fun _ hn s hs => And.intro (hn.symbol s hs).1 (hn.regular s)
  exact broad_flat_defect Y hL hj hδ ha hLabels hIntervals
    (broad_prices Z.scheduled hL hPay hValid hD hq) (hD.low hL hq) (hFlat id tendsto_id q hq) hm G

open Einstein (OpeningArc)

theorem BroadEntry.innerArc {b : ℕ → ℝ} {x : ℕ → Amp} {z : Bool} {p : ℕ → ℝ → Amp}
    (hx : BroadEntry c L b x)
    (Y : NewtonRows Z visible E₀ δ a) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hj : Tendsto j atTop atTop) (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (h : OpeningArc C Z.window δ a j z L x p) (ht : |t| ≤ 1)
    (hFlat : BroadFlatArc c W L t (fun n s => toEnergy c (p n s))) :
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => p n t)) (fun _ => (F z).flow ((-1/c.hbar)*t)) := by
  have hb' : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa only [abs_zero] using hb.abs
  obtain ⟨H,_,hH⟩ := hx.amplitude hb
  obtain ⟨g,α,hc⟩ := h.centre hδ ha ht
  have hM := broad_flat_motion Y hF hPay hL hj hm hδ ha
    (h.labels Z.scheduled hL hx.intervals hx.input hb' ht) hc (h.extra hx.input hL hb' ht)
    hFlat (H := H) (by simpa only [h.start] using hH)
  simp only [broadLabel,h.start] at hM
  exact hM

/-- At each subdate the same incoming size gives the square margin
for the physical masks and both flat Taylor profiles. -/
theorem BroadEntry.squareArc {b : ℕ → ℝ} {x : ℕ → Amp} {z : Bool} {p : ℕ → ℝ → Amp}
    (hx : BroadEntry c L b x)
    (Y : NewtonRows Z visible E₀ δ a) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hj : Tendsto j atTop atTop) (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (hsmall : Tendsto (fun n => (b n)^2*Real.sqrt (1+(W.stage ((L n)^5):ℝ))) atTop (𝓝 0))
    (h : OpeningArc C Z.window δ a j z L x p) (ht : |t| ≤ 1) :
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => p n t)) (fun _ => (F z).flow ((-1/c.hbar)*t)) := by
  have hFlat : BroadFlatArc c W L t (fun n s => toEnergy c (p n s)) := by
    intro φ hφ s hs
    have hs' (n : ℕ) : s n ∈ Icc (-1:ℝ) 1 :=
      uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-1) 1) (abs_le.mp ht) (hs n)
    have hEntry : BroadEntry c (L ∘ φ) (b ∘ φ) (fun n => p (φ n) (s n)) :=
      ⟨h.input hx.input hφ hs',h.intervals Z.scheduled hL hx.intervals hφ hs'⟩
    exact hEntry.squareFlat (hL.comp hφ) (hb.comp hφ) (hsmall.comp hφ)
  exact hx.innerArc Y hF hPay hδ ha hL hb hj hm h ht hFlat

theorem BroadEntry.flatArc {b : ℕ → ℝ} {x : ℕ → Amp} {z : Bool} {p : ℕ → ℝ → Amp}
    (hx : BroadEntry c L b x)
    (Y : NewtonRows Z visible E₀ δ a) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hj : Tendsto j atTop atTop) (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (hsmall : Tendsto (fun n => (b n)^2*(1+(W.stage ((L n)^5):ℝ))) atTop (𝓝 0))
    (h : OpeningArc C Z.window δ a j z L x p) (ht : |t| ≤ 1) :
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => p n t)) (fun _ => (F z).flow ((-1/c.hbar)*t)) := by
  exact hx.squareArc Y hF hPay hδ ha hL hb hj hm (broad_square_of_soft hsmall) h ht

end QG.Scalar.Dynamics.Radiation
