import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadPassSubsequence
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcGate
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGateLeading
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcPaths
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadPriceCore

/-! The leading and corrected comparisons at every meeting arc. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

open Einstein
local notation "Auto" => Unitary completedHilbert completedHilbert
set_option quotPrecheck false in
local notation "τ" => (-1/c.hbar:ℝ)

variable {Y : NewtonRows Z visible Ec δ a} {s : Schedule} {near : ℕ → Op completedHilbert}
    {F : Bool → NewtonLocalGroup c}
    {V U : Bool → Auto} {L b : ℕ → ℝ} {x : ℕ → Amp}
variable {j : ℕ → ℕ} {d : ℕ → ℝ} {f : ℕ → ℝ → Amp}
    {i : Bool} {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

open scoped Interval

theorem BroadArcWindow.radii (h : BroadArcWindow c L d j f) (hL : Tendsto L atTop atTop) :
    Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, (r (j n))^(2/3:ℝ) ≤ (L n)^(102/100:ℝ) := by
  have hd := tendsto_atTop_mono' atTop (h.mono fun _ hn => hn.1)
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).comp hL)
  have hu : ∀ᶠ n in atTop, d n ≤ 1*L n := h.mono fun _ hn => by rw [one_mul]; exact hn.2.1
  obtain ⟨hj,hR⟩ := broad_meeting_radii (c := c) (j := j) hL hd one_pos hu
    (h.mono fun _ hn => ⟨hn.2.2.1,hn.2.2.2.1⟩)
  exact ⟨hj,(hR.and (hL.eventually_ge_atTop 1)).mono fun _ hn =>
    hn.1.1.trans (Real.rpow_le_rpow_of_exponent_le hn.2 (by norm_num))⟩

set_option maxHeartbeats 3000000 in
/-- The installed global colour against the actual raw group. Use
the leading path on growing balls and the exact path on joint columns,
with the common phase and the same incoming representative. -/
theorem BroadPositioned.arc_price (h : BroadPositioned Y F s near P V U)
    (hP : BroadReachArcs C Z.window δ a P) (hF : NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x) (hLarge : BroadFrequencyLarge W L x) (hm : P L x)
    (hf : OpeningArc C Z.window δ a j i L x f) (hw : BroadArcWindow c L d j f) :
    BroadColumnPrice c L (broadFrameLabel c L x)
      (fun n v => ‖U i v - (broadRawGroup Y true i (j n)).flow τ v‖) := by
  obtain ⟨hj,hRadius⟩ := hw.radii hL
  obtain ⟨labels,g,α,θ,J,hJ,sol,joint⟩ := broad_arc_paths Y hF hPay hδ ha hL hb hj hx hf
  let G (n : ℕ) := broadRawGroup Y true i (j n)
  let y (n : ℕ) (r : ℝ) := toEnergy c (f n r)
  let B (n : ℕ) (r : ℝ) : Auto :=
    pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) r)
  have initial (n : ℕ) : B n 0 =
      pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) := by
    simp only [B,broadFrameLabel,y,broadLabel,hf.start]
    rfl
  refine broad_column_price_core (U := fun _ => U i) (V := fun n => (G n).flow τ) hL ?_ ?_
  · intro φ hφ R D v hv hCount ξ hξ
    have hScale := hL.comp hφ
    have large : BroadFrequencyLarge W (L ∘ φ) (x ∘ φ) := fun K hK =>
      hφ.eventually (hLarge K hK)
    have window : BroadArcWindow c (L ∘ φ) (d ∘ φ) (j ∘ φ) (f ∘ φ) := hφ.eventually hw
    have unif := BroadInputs.colourUniform Y (v := v) hF hScale (hj.comp hφ)
      (hφ.eventually hRadius) hδ ha (labels.comp hφ) (hJ.comp hφ) hv (half_pos hξ)
    let D' (n : ℕ) := L (φ n)^(ξ/2) * D n
    let u (n : ℕ) (t : ℝ) := B (φ n) t (J (φ n) t (v n).1)
    have gate := h.arc_gate hP hδ ha hScale (hb.comp hφ) (hx.subseq hφ) large (hP.comp hm hφ)
      (hf.subseq hφ) window (R := R) (D := D') u (by
        intro t ht
        have ht' := hv.transport hScale (hJ φ hφ t ht) (half_pos hξ)
        refine ⟨_,ht',?_⟩
        intro q _
        filter_upwards [ht'.1,hScale.eventually_gt_atTop 0] with n hn hl
        change ‖u n (t n) - u n (t n)‖ ≤ _ * D' n
        rw [sub_self,norm_zero]
        exact mul_nonneg (Real.rpow_nonneg hl.le _) ((norm_nonneg _).trans hn.2.2))
      (by norm_num : (0:ℝ) < 2)
    filter_upwards [gate,hφ.eventually sol,unif,hv.1,hScale.eventually (broad_gate_ball c hξ)]
      with n hG hn hRes hR ball
    dsimp only
    rw [← initial]
    refine le_trans ?_ (ball hR.1 ((norm_nonneg _).trans hR.2.2))
    exact hG.1.leading (G (φ n)).stone hn.2.2 hn.1 hn.2.1 (v := v n) (hCount n)
      (fun t ht z hz hN hl hValid Q w hQ hd =>
        hRes (t,z) ⟨ht,hz⟩ hN hl hValid i _ _ Q w hQ hd (G (φ n))) hR.1 hG.2
  · intro v hv p hp
    let u (n : ℕ) (t : ℝ) := (G n).flow (τ*t) (B n 0 (v n))
    have gate := h.arc_gate hP hδ ha hL hb hx hLarge hm hf hw
      (R := fun _ => 1) (D := L) u (by
        intro t ht
        obtain ⟨w,hw',hApprox⟩ := joint hv t ht
        refine ⟨w,broad_joint_inputs c hL hw',?_⟩
        intro q hq
        filter_upwards [hApprox q hq,hL.eventually_ge_atTop 1] with n hn hl
        exact hn.trans (le_mul_of_one_le_right
          (Real.rpow_nonneg (zero_le_one.trans hl) _) hl)) (add_pos hp one_pos)
    filter_upwards [gate,hL.eventually_gt_atTop 0] with n hG hl
    have price := hG.1.exact_path (G n).stone (x := B n 0 (v n)) (D := L n) le_rfl
      (fun t ht => hG.2 t (Icc_subset_uIcc ht))
    dsimp only
    rw [← initial]
    rw [ite_eq_left rfl,add_zero,← Real.rpow_add_one hl.ne',
      show -(p+1)+1 = -p by ring] at price
    exact price

end QG.Scalar.Dynamics.Radiation
