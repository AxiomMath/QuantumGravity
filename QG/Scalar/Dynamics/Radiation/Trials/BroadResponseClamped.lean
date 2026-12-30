import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadResponseLimit
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadResponsePoint
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadResponseShape
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadResponseSign
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadResponseBound
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadResponseFirst
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadResponseNull

/-! `sp:II:dy:gradient-share`. Apply the shrinking first variation of the finite bank along
one extended physical solution. Its clamped path gives the profile, tangent and endpoint
for the registered comparison. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory Einstein
open Canonical.BH.RegularFlow (coordinates)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open Geometry.Dirichlet (freeSpace)
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- Only the positive-scale first variation at a nonzero limiting
strong point is used. Both signs of the incident strength and all
weighted first profiles are allowed, also on negative waits. -/
theorem broad_response_clamped (e : Canonical.Background (base c))
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp} {V : ℕ → ↥freeSpace → ℝ}
    {t δ : ℝ} {u : Amp} {v : ℕ → Amp}
    (hs : SmallSignal L b) (hδ : 0 < δ) (hG : BroadTrialEstimate S trial)
    (hx : ResponseShareJet c S.design.windows δ S.blocks.a L b x u v)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B z
      (fun n s => newtonSignedLabel c (grad n (z n s) - z n s)) t)
    (tangent : BroadTrialTangent S trial L B z t)
    (hSol : ∀ᶠ n in atTop, solves 2 (grad n) (toEnergy c (x n)) (y n) (|t|+1))
    (hAgree : ∀ᶠ n in atTop, ∀ s, |s| ≤ |t| → z n s = y n s)
    (hGrad : ∀ᶠ n in atTop, ∀ s, X 2 (grad n (y n s)) ∧
      newtonPoint (grad n (y n s)) =
        newtonPoint (y n s) + newtonGradient (V n) (newtonPoint (y n s)))
    (hLimit : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc (0:ℝ) t) →
      let p n := newtonPoint (z (φ n) (s n))
      ∀ q : ↥freeSpace, 0 < weakNorm q →
        Tendsto (fun n => |b (φ n)|⁻¹ • p n) atTop (𝓝 q) →
        Tendsto (fun n => weakNorm (((|b (φ n)|)^2)⁻¹ • newtonGradient (V (φ n)) (p n) -
          (1 - broadShare S.design.windows δ S.blocks.a (L (φ n)) |b (φ n)|) •
            broadResponseJet c q)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (toAmp c (z n t) - freeFlight t (x n)))) -
        (1 - broadShare S.design.windows δ S.blocks.a (L n) (b n)) •
          (responseFlightSource (X := base c) e u t - responseDriftPart c (L n) u t)) atTop (𝓝 0) := by
  by_cases hu : u =ᵐ[volume] 0
  · exact broad_response_null S trial e hs hδ hG hx hFloor hLive arc tangent hu
  have hSame : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t, z n s = y n s := by
    have hSub := uIcc_subset_Icc (abs_le.mp (abs_zero.le.trans (abs_nonneg t))) (abs_le.mp (le_refl |t|))
    exact hAgree.mono fun _ hn s h => hn s (abs_le.mpr (hSub h))
  have hZ : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t, X 2 (grad n (z n s)) := by
    filter_upwards [hSame,hGrad] with n hn hg s h
    rw [hn s h]
    exact (hg s).1
  obtain ⟨K,hK,hBound⟩ := broad_response_bound S trial hs hG hFloor hLive arc tangent hZ
  have hFirst := broad_response_first S trial hs hδ hG hx hFloor hLive arc tangent
  have hU : SmoothEnergy (toEnergy c u) :=
    fun m => (newton_energy_label c m hx.linear.1 (hx.linear.2 (m+1))).1
  have hSmooth : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t, SmoothEnergy (z n s) :=
    arc.path.mono fun _ hn s _ => (hn s).1
  refine (broad_response_limit (X := base c) e hx.linear.1 hx.linear.2
    (W := S.design.windows) (δ := δ) (a := S.blocks.a) (T := t) hs hSol
    (hGrad.mono fun _ hn s _ => (hn s).1) ⟨K,hK,?_⟩ ?_).congr' ?_
  · filter_upwards [hSame,hBound] with n hn hB s h
    rw [← hn s h]
    exact hB s h
  · intro φ hφ s hS r _ hr
    have hφ' := hφ.tendsto_atTop
    let p n := newtonPoint (z (φ n) (s n))
    let G n := newtonGradient (V (φ n)) (p n)
    have hp : Tendsto (fun n => (b (φ n))⁻¹ • p n)
        atTop (𝓝 (newtonPoint (freeFlight r (toEnergy c u)))) :=
      broad_response_point (y := fun n => z (φ n) (s n)) (freeFlight_X r (hU 2))
        ((hφ'.eventually hSmooth).mono fun n hn => hn (s n) (hS n) 2)
        (broad_response_shape hU hSmooth hFirst hφ hS hr 2)
    have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
    have hSigned := broad_response_sign (W := S.design.windows) (a := S.blocks.a)
      (δ := δ) (L := L ∘ φ) (b := b ∘ φ) (p := p) (G := G)
      (hφ'.eventually hb) (broad_response_positive hU hu r) hp
      (fun ψ hψ => hLimit (φ ∘ ψ) (hφ.comp hψ) (s ∘ ψ) (fun n => hS (ψ n)))
    refine hSigned.congr' ?_
    filter_upwards [hφ'.eventually hSame,hφ'.eventually hGrad,hφ'.eventually hSmooth]
      with n he hg hz
    have hy : X 2 (y (φ n) (s n)) := by
      rw [← he _ (hS n)]
      exact hz _ (hS n) 2
    have hG' : G n = newtonPoint (grad (φ n) (y (φ n) (s n)) - y (φ n) (s n)) := by
      dsimp only [G,p]
      rw [he _ (hS n),newton_point_sub (hg _).1 hy,(hg _).2,add_sub_cancel_left]
    dsimp only [Function.comp_apply]
    rw [hG']
  · filter_upwards [hSame] with n hn
    rw [hn t right_mem_uIcc]

end QG.Scalar.Dynamics.Radiation
