import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcTransfer
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcRotation
import QG.Scalar.Dynamics.Einstein.Opening.OpeningTransport

/-! Both global colours at a common meeting scale, starting from the
actual sheared launch. The two retained lists may differ by parity. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open QG.Geometry (freeEnergy)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    {L b : ℕ → ℝ} {j : ℕ → ℕ} {u : ℕ → Label}

def openingRaw (i : ℕ) : Unitary completedHilbert completedHilbert :=
  ((broadRawGroup Y true false i).flow (-1/c.hbar)).trans
    ((broadRawGroup Y true true i).flow (-1/c.hbar))

private theorem opening_frame (c : Constants) (l : ℝ) {x : Amp} (hx : Amplitude x) :
    pulseLabFrame (base c) completedSectors l (l • toAmp c (toEnergy c x)) =
      pulseLabFrame (base c) completedSectors l (l • x) := by
  have hEq := toAmp_toEnergy c x
  have hAmp := (amplitude_congr hEq).mpr hx
  have hDisp := completedSectors.displacement_congr
    (line_valid hAmp l) (line_valid hx l) (hEq.const_smul l)
  exact congrArg (fun D : Unitary completedHilbert completedHilbert =>
    D.trans ((base c).F.scaling l)) hDisp

/-- On every meeting sequence, the same two arcs furnish the propagated
labels and the transfer on the original laboratory representatives. -/
theorem opening_raw_transfer (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) {m : ℕ} (z : Fin m → Label)
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n)
    (hm : ∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2)) :
    let x := fun n => responseLargeKickCenterLabel (lateShear c) (hp n)
      (amplitude c.hbar (b n • u n))
    ∃ f g, OpeningArc C Z.window δ a j false L x f ∧
      OpeningArc C Z.window δ a j true L (fun n => f n 1) g ∧
      MiddleInput b (fun n => g n 1) ∧
      OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (g n 1)) ∧
      BroadTransfer (base c) completedSectors L (fun n => L n • x n)
        (fun n => L n • g n 1) (fun n => openingRaw Y (j n)) := by
  intro x
  let d (n : ℕ) := L n*(b n)^2
  obtain ⟨hd,hBand⟩ := opening_meeting_scale W hL hb hρ hr
  have hdL : ∀ᶠ n in atTop, d n ≤ 1*L n := hBand.mono fun n hn => (hn.2.trans_eq (one_mul _).symm)
  have hTime (_n : ℕ) : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hOne : |(1:ℝ)| ≤ 1 := by norm_num
  have hPos (n : ℕ) := (hu n).2.2
  have hx : MiddleInput b x := middle_shear (lateShear c) z hp hb hu
  have hi : OpeningIntervals c L x := OpeningIntervals.shear c z hp hL hb hu
  have hStart : OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (x n)) := by
    refine hx.rotation fun k ε hε => Eventually.of_forall fun n => ?_
    change normAmp (weightAmp (labelWeight k) (x n - x n)) ≤ ε*b n
    rw [weightAmp_sub,sub_self,normAmp_zero]
    exact mul_nonneg hε.le (hPos n).le
  obtain ⟨f,hf,_⟩ := opening_colour C Z.scheduled hδ ha false hL one_pos hdL hm hx hi hb
  have hx' : MiddleInput b (fun n => f n 1) := hf.input hx tendsto_id hTime
  have hi' : OpeningIntervals c L (fun n => f n 1) := hf.intervals Z.scheduled hL hi tendsto_id hTime
  obtain ⟨g,hg,_⟩ := opening_colour C Z.scheduled hδ ha true hL one_pos hdL hm hx' hi' hb
  refine ⟨f,g,hf,hg,hg.input hx' tendsto_id hTime,
    hg.rotation hx' hPos (hf.rotation hx hPos hStart hTime) hTime,?_⟩
  have first := hf.transfer Y hF hPay hδ ha hL hd one_pos hdL hm hx hi hb hOne
    (fun n => broadRawGroup Y true false (j n))
  have second := hg.transfer Y hF hPay hδ ha hL hd one_pos hdL hm hx' hi' hb hOne
    (fun n => broadRawGroup Y true true (j n))
  simp only [mul_one] at first second
  obtain ⟨V,hV⟩ := BroadTransfer.trans hL first second
  refine ⟨V,hV.congr (Eventually.of_forall fun n v => ?_) (Eventually.of_forall fun _ _ => rfl)⟩
  rw [opening_frame c (L n) (hx.valid n),opening_frame c (L n) (hg.valid n 1)]
  rfl

end QG.Scalar.Dynamics.Einstein
