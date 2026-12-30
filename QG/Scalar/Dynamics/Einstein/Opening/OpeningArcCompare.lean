import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcBound
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw

/-! `sp:II:dy:subtract`. A single phase and quadratic flow for the two Stone groups at the
retained dyad. -/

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
open private opening_frame from QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw
open private broad_defect_choose from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJointDefect

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {i : Bool}
    {L b : ℕ → ℝ} {j : ℕ → ℕ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert
local notation "frame" => pulseLabFrame (base c) completedSectors

/-- The uncut approximation has the same exit vector on both sides
of the comparison. The column is available for the next colour. -/
theorem OpeningArc.compare (h : OpeningArc C Z.window δ a j i L x f)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hδ : 0 < δ) (ha : 0 < a) (hx : MiddleInput b x) (hi : OpeningIntervals c L x)
    (hb : Tendsto b atTop (𝓝 0))
    {H : ℕ → Spectrum completedHilbert} {P : ℕ → ℝ → Auto}
    (hP : ∀ᶠ n in atTop, Stone (H n) (P n))
    (hG : OpeningGeneratorBound c L (fun n t => toEnergy c (f n t))
      (fun n => (broadRawGroup Y true i (j n)).generator) H)
    {v : ℕ → completedHilbert.E} (hv : JointColumn Jc L v) :
    ∃ w, JointColumn Jc L w ∧ ∀ᶠ n in atTop,
      let start : completedHilbert.E := frame (L n) (L n • x n) (v n)
      let last : completedHilbert.E := frame (L n) (L n • f n 1) (w n)
      ‖P n (-1/c.hbar) start - last‖ ≤ 3 * L n^(-15/16:ℝ) ∧
      ‖(broadRawGroup Y true i (j n)).flow (-1/c.hbar) start - last‖ ≤ 3 * L n^(-15/16:ℝ) := by
  let G := fun n => broadRawGroup Y true i (j n)
  have ht : |(1:ℝ)| ≤ 1 := by norm_num
  obtain ⟨g,α,hc⟩ := h.centre hδ ha ht
  have hD := h.extra hx hL hb ht
  obtain ⟨A,hA,hForms⟩ := broad_quadratic_forms Z.scheduled hPay hL hδ ha hc hD
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨V,hV⟩ := broad_joint_evolution hJ hL (-1/c.hbar) A (hA.mono fun _ hn => hn.1)
    (hForms _ (.inl rfl))
  obtain ⟨θ,hθ⟩ := broad_defect_choose 0 (hc.mono fun _ hn => hn.phase)
  have defect := broad_arc_defect Y hPay hL hj hδ ha
    (h.labels Z.scheduled hL hi hx hb ht) hc hD G
  have lift := hA.mono fun _ hn => hn.2
  have self : OpeningGeneratorBound c L (fun n t => toEnergy c (f n t))
      (fun n => (G n).generator) (fun n => (G n).generator) := by
    intro q hq v hv
    filter_upwards [hG q hq v hv,hL.eventually_ge_atTop 0] with n hGraph hl
    obtain ⟨y,_,hy,_⟩ := hGraph
    exact ⟨y,y,hy,hy,by rw [sub_self,norm_zero]; positivity⟩
  have first := opening_arc_bound hL hc hθ lift hV hP defect hG hv
  have second := opening_arc_bound hL hc hθ lift hV
    (.of_forall fun n => (G n).stone) defect self hv
  let w (n : ℕ) := broadPhased (V n 0 1) (θ n 1) (v n)
  have hw : JointColumn Jc L w :=
    (hV.columns (fun _ => 0) (fun _ => 1) (fun _ => left_mem_uIcc)
      (fun _ => right_mem_uIcc) v hv).smul (q := fun n => cis (θ n 1)) zero_le_one
      (.of_forall fun _ => (Complex.norm_exp_I_mul_ofReal _).le)
  refine ⟨w,hw,?_⟩
  filter_upwards [first,second] with n h₁ h₂
  simp only [broadLabel,h.start,opening_frame c (L n) (hx.valid n),
    opening_frame c (L n) (h.valid n 1)] at h₁ h₂
  exact ⟨h₁,h₂⟩

end QG.Scalar.Dynamics.Einstein
