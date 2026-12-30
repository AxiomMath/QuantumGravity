import QG.Scalar.Fields.Newton.Readings.HighArcStep
import QG.Scalar.Fields.Newton.Readings.HighArcPrice
import QG.Scalar.Fields.Newton.Readings.HighArcEstimate
import QG.Scalar.Fields.Newton.Readings.HighJointRemainder
import QG.Scalar.Fields.Newton.Readings.HighArcRapid
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcVariation

/-! The two error estimates for the same phase-corrected laboratory wait.
The norm comparison uses one radial replacement. The joint expansion
uses arbitrarily accurate replacements along the same arc. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering
open Scattering.RadialRegistration (base before)
open Canonical
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private broad_joint_track from QG.Scalar.Dynamics.Radiation.Trials.BroadArcVariation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "CoreJ" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {L b d₀ : ℕ → ℝ} {B : ℕ → Finset ℕ} {t : ℝ}
    {y D : ℕ → ℝ → Amp} {a : ℕ → Amp → ℝ} {U Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    (h : HighExpansion c (uIcc 0 t) L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i) a U Q)
    (hL : Tendsto L atTop atTop) (hb : ∀ᶠ n in atTop, |b n| ≤ 1)
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hy : ∀ᶠ n in atTop, ∀ s, SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)))
    (hd : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HighArcAt c (L n) (y n) (a n) q (D n q))
    (hLive : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t,
      let d := L n * xNorm 0 (y n q)^2
      (L n)^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ n ∧ d ∈ Icc (31/32*d₀ n) (33/32*d₀ n) ∧
        HighLive (c.mass*S.blocks.a) (d₀ n) (B n))
    (hCover : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HighRadialCover S R₀
      (L n) (y n q) (a n (toAmp c (y n q))) ε)
    (hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n*a n (toAmp c (y n q)))
    {θ : ℕ → ℝ → ℝ}
    (hθ : ∀ᶠ n in atTop, BroadColourPhase c (L n) t (y n)
      (fun q => highVelocity c (L n) (y n q) (D n q))
      (fun q => highAction c (L n) (y n q) (a n (toAmp c (y n q)))) (θ n))

include R₀ hFlat h hL hb hEntry hy hd hLive hθ

section
include hCover

theorem high_arc_comparison_cover {V : ℕ → ℝ → ℝ → Auto}
    (hV : BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V)
    (hF : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ r s : ℕ → ℝ,
      (∀ n, r n ∈ uIcc 0 t) → (∀ n, s n ∈ uIcc 0 t) →
        BroadTransport (base c) (L ∘ φ) (fun n => V (φ n) (r n) (s n))) :
    let W (n : ℕ) (s : ℝ) : Auto := pulseRadialWait (x := before c σ) F (-(L n*s)*c.hbar)
    let Z (n : ℕ) := broadArcFlow c (L n) (y n) (θ n) (W n)
    BroadComparison (base c) L (fun n => Z n 0 t) (fun n => V n 0 t) ∧
      BroadVariation Jc L t Z V := by
  intro W Z
  let κ := -(Complex.I * ((-1/c.hbar:ℝ):ℂ))
  let T (n : ℕ) : Op completedHilbert := (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i
  let δ (n : ℕ) (q : ℝ) (v : CoreJ) :=
    highJetError c (L n) (y n q) (T n) (a n (toAmp c (y n q))) (U n q) (Q n q) v
  have hId (n : ℕ) (r : ℝ) (v : completedHilbert.E) : Z n r r v = v := by
    obtain ⟨_,hW,_⟩ := high_wait_stone (x := before c σ) F (L n)
    exact broad_arc_zero hW r v
  constructor
  · refine high_arc_price hL hV hF (Eventually.of_forall hId) ?_
    intro φ hφ q hq R C v z hz hTrack ξ hξ
    have hLabels := (high_orbit_labels hL hb hEntry hy R₀.d.windows hφ q).1
    have hPrice := h.arc_estimate hL hφ (.of_forall hq) hLabels hz hξ κ
    have hStep := high_arc_step_cover S trial R₀ hFlat h hL hb hEntry hy hd hLive hCover hθ hφ hq hz
      (v := fun n u => V (φ n) 0 u (v n).val) hTrack (fun _ => t) 4
    filter_upwards [hPrice,hStep] with n hEstimate hn
    obtain ⟨r,hr,hDer⟩ := hn
    refine ⟨Z (φ n) (q n) t (κ • (δ (φ n) (q n) (z n) + r)),hDer,?_⟩
    rw [(Z (φ n) (q n) t).norm_map]
    exact hEstimate r hr
  · refine ⟨hV.orbit.mono (fun n hn r v => ⟨hId n r v, hn.1 r v⟩),hV.columns,?_⟩
    intro r s hr _ v hv q hq
    obtain ⟨z,hz,hTrack⟩ := broad_joint_track hV hr hq hv
    have hLabels := (high_orbit_labels hL hb hEntry hy R₀.d.windows (φ := id) tendsto_id q).1
    have he : BroadApproxColumn Jc L (fun n => (L n:ℂ) • δ n (q n) (z n)) := by
      refine (h.joint_remainder hL (.of_forall hq) hLabels hz).congr (.of_forall fun n => ?_)
      dsimp only [δ, highJetError, T]
      rw [smul_smul, ← pow_succ']
    refine high_arc_rapid (q := q) (U := fun n => Z n (q n) (s n))
      (e := fun n => δ n (q n) (z n)) hL he κ ?_
    intro k
    exact high_arc_step_cover S trial R₀ hFlat h hL hb hEntry hy hd hLive hCover hθ
      (φ := id) tendsto_id hq (broad_joint_inputs c hL hz)
      (v := fun n u => V n (r n) u (v n).val) hTrack s k

end

include hGap

theorem high_arc_comparison {V : ℕ → ℝ → ℝ → Auto}
    (hV : BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V)
    (hF : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ r s : ℕ → ℝ,
      (∀ n, r n ∈ uIcc 0 t) → (∀ n, s n ∈ uIcc 0 t) →
        BroadTransport (base c) (L ∘ φ) (fun n => V (φ n) (r n) (s n))) :
    let W (n : ℕ) (s : ℝ) : Auto := pulseRadialWait (x := before c σ) F (-(L n*s)*c.hbar)
    let Z (n : ℕ) := broadArcFlow c (L n) (y n) (θ n) (W n)
    BroadComparison (base c) L (fun n => Z n 0 t) (fun n => V n 0 t) ∧
      BroadVariation Jc L t Z V :=
  high_arc_comparison_cover S trial R₀ hFlat h hL hb hEntry hy hd hLive
    (fun _ _ => hGap.mono fun _ hn q hq => Or.inl (hn q hq)) hθ hV hF

end QG.Scalar.Fields
