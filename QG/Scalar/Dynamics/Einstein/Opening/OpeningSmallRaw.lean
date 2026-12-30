import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallArc
import QG.Scalar.Dynamics.Einstein.Opening.OpeningShearedColumn

/-! `sp:II:dy:restore`. Before restoring the inverse pair, the local product and the two
profiled groups end at the same displaced column on the initial finite plane. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open QG.Geometry (freeEnergy)
open QG.Scalar.Laboratory (NewtonLocalRotation NewtonLocalGroup)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {i : Bool}
    {L b : ℕ → ℝ} {j : ℕ → ℕ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}
    {F : Bool → NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert
local notation "frame" => pulseLabFrame (base c) completedSectors

private theorem small_product {U V : Auto} {x y z : completedHilbert.E} {ε : ℝ}
    (hx : ‖U x - y‖ ≤ 3*ε) (hy : ‖V y - z‖ ≤ 3*ε) :
    ‖(U.trans V) x - z‖ ≤ 6*ε := by
  change ‖V (U x) - z‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V y) _).trans ?_
  rw [← map_sub,V.norm_map]
  exact (add_le_add hx hy).trans_eq (by ring)

/-- Both exits, with a common phase, label and controlled vector.
The comparison allows an arbitrary incoming joint column. -/
theorem opening_small_raw (hF : NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : MiddleInput b x) (hi : OpeningIntervals c L x)
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(5/8:ℝ)))
    (ht : Tendsto j atTop atTop) (hj : ∀ᶠ n in atTop, (r (j n))^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    {g : ℕ → ℝ → Amp} (hf : OpeningArc C Z.window δ a j false L x f)
    (hg : OpeningArc C Z.window δ a j true L (fun n => f n 1) g)
    {v : ℕ → completedHilbert.E} (hv : JointColumn Jc L v) :
    ∃ w, JointColumn Jc L w ∧ ∀ᶠ n in atTop,
      let start : completedHilbert.E := frame (L n) (L n • x n) (v n)
      let last : completedHilbert.E := frame (L n) (L n • g n 1) (w n)
      let R : Auto := Z.inner.map
      ‖R start - last‖ ≤ 6 * L n^(-15/16:ℝ) ∧
      ‖openingRaw Y (j n) start - last‖ ≤ 6 * L n^(-15/16:ℝ) := by
  have time (_n : ℕ) : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  obtain ⟨w,hw,first⟩ := hf.small Y hF hPay hL ht hδ ha hx hi hb hSmall hj hv
  obtain ⟨p,hp,second⟩ := hg.small Y hF hPay hL ht hδ ha
    (hf.input hx tendsto_id time) (hf.intervals Z.scheduled hL hi tendsto_id time) hb hSmall hj hw
  refine ⟨p,hp,?_⟩
  filter_upwards [first,second] with n h₁ h₂
  dsimp only
  rw [hF.1]
  exact ⟨small_product h₁.1 h₂.1, small_product h₁.2 h₂.2⟩

/-- The endpoint of the two raw colours, at every normalized
shrinking strength above the soft opening. -/
theorem opening_small_exit (hF : NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) {m : ℕ} (z : Fin m → Label) {u : ℕ → Label}
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n)
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(5/8:ℝ)))
    (hm : ∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2)) :
    ∃ y w, MiddleInput b y ∧ OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (y n)) ∧
      JointColumn Jc L w ∧ ∀ᶠ n in atTop,
        let last : completedHilbert.E := frame (L n) (L n • y n) (w n)
        ‖turnLaunch c Z.inner.map (L n) (b n • u n) - last‖ ≤ 6 * L n^(-15/16:ℝ) ∧
        ‖turnLaunch c (openingRaw Y (j n)) (L n) (b n • u n) - last‖ ≤ 6 * L n^(-15/16:ℝ) := by
  obtain ⟨hd,scale⟩ := opening_meeting_scale W hL hb hρ hr
  obtain ⟨ht,hj⟩ := broad_meeting_radii hL hd one_pos
    (scale.mono fun _ hn => hn.2.trans_eq (one_mul _).symm) hm
  obtain ⟨v,hv,_,launch⟩ := opening_sheared_column (c := c) z hL hp hb
    (fun n => ⟨(hu n).1,(hu n).2.1⟩)
  obtain ⟨f,g,hf,hg,hy,rot,_⟩ := opening_raw_transfer Y hF hPay hδ ha z hL hp hb hu hρ hr hm
  obtain ⟨w,hw,hEnd⟩ := opening_small_raw Y hF hPay hδ ha hL hb
    (middle_shear (lateShear c) z hp hb hu) (OpeningIntervals.shear c z hp hL hb hu)
    hSmall ht (hj.mono fun _ hn => hn.1) hf hg hv
  refine ⟨fun n => g n 1,w,hy,rot,hw,?_⟩
  filter_upwards [hEnd] with n hn last
  rw [launch n Z.inner.map,launch n (openingRaw Y (j n))]
  exact hn

end QG.Scalar.Dynamics.Einstein
