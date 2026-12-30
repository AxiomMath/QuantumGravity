import QG.Scalar.Dynamics.Einstein.Transport.OrbitPreparation
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenu
import QG.Scalar.Dynamics.Einstein.Transport.OrbitJointPaths
import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcWindow
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcPrice
import QG.Scalar.Dynamics.Einstein.Rotations.RotationCut

/-! The global colour comparison on joint columns. At each moving
partial date a corrected column follows the exact masked flow.
The grid and the reference energy are held fixed throughout. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open ScalarModel.BH Witness Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord nearTest)
open MeasureTheory
set_option maxRecDepth 4096
open private broad_all_dates from QG.Scalar.Dynamics.Radiation.Trials.BroadArcGate

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

local notation "Auto" => Unitary completedHilbert completedHilbert
set_option quotPrecheck false in
local notation "τ" => (-1/c.hbar:ℝ)

variable {Y : NewtonRows Z visible Ec δ a} {s : Schedule} {near : ℕ → Op completedHilbert}
    {F : Bool → NewtonLocalGroup c} {A : ℕ → Set RealFrameAmbient}
    {V U : Bool → Auto} {L : ℕ → ℝ} {x : ℕ → Amp}
variable {j : ℕ → ℕ} {d : ℕ → ℝ} {f : ℕ → ℝ → Amp}
    {i : Bool} {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

open scoped Interval

theorem OrbitPreparation.arc_price (prepared : OrbitPreparation Y F s near A)
    (installed : BroadPositioned Y F s near P V U)
    (menu : OrbitMenu C Z.window δ a A P)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    (hLarge : BroadFrequencyLarge W L x) (hm : P L x)
    (hf : OrbitArc C Z.window δ a j i L x f) (hw : BroadArcWindow c L d j f) :
    RotationPrice c L (broadFrameLabel c L x)
      (fun n v => ‖U i v - (broadRawGroup Y true i (j n)).flow τ v‖) := by
  intro v hv p hp
  obtain ⟨hj,_⟩ := hw.radii hL
  obtain ⟨hB,hTop⟩ := broad_meeting_upper (c := c) hw.meeting
  have joint := orbit_joint_paths Y hPay hδ ha hL hj hx hf hv
  let G (n : ℕ) := broadRawGroup Y true i (j n)
  let u (n : ℕ) : completedHilbert.E :=
    pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
  let q := p+1+45+1
  have hq : 0 < q := by dsimp only [q]; positivity
  have dates : ∀ᶠ n in atTop, ∀ t ∈ uIcc (0:ℝ) 1,
      let l := L n
      let I := broadGridWindows l
      BroadWindowTest c W Ec l (d n) true I ∧
      BroadPrepared Y s near true i l (d n) 1 l (l^(-(p+1+45))*l) I
        ((G n).flow (τ*t) (u n)) := by
    apply broad_all_dates
    intro t ht
    have ht' (n : ℕ) : t n ∈ Icc (-1:ℝ) 1 :=
      uIcc_subset_Icc (by norm_num) (by norm_num) (ht n)
    obtain ⟨hy,hFreq⟩ := orbit_arc_entry hf Z.scheduled hδ ha hL hB hTop hx hLarge ht'
    have hMenu := menu.broad.menu (menu.arc hL hm hf ht') hy hL
    obtain ⟨w,hw',track⟩ := joint t ht
    filter_upwards [prepared q hq hL hy hFreq hMenu (broad_joint_inputs c hL hw'),
      track q hq,hw,hL.eventually_ge_atTop 2] with n prep close step hl
    obtain ⟨test,hReady⟩ := prep.2 (d n) step.1 step.2.1 (step.2.2.2.2 _ (ht' n))
    have hl₀ : 0 < L n := (by norm_num : (0:ℝ) < 2).trans_le hl
    let z : completedHilbert.E := pulseLabFrame (base c) completedSectors (L n)
      (broadFrameLabel c L (fun k => f k (t k)) n) (w n)
    have he : ‖(G n).flow (τ*t n) (u n) - z‖ ≤ (L n)^(-q) := by
      simpa only [u,G,z,broadFrameLabel,broadLabel,hf.start] using! close
    have hd : ‖z - (G n).flow (τ*t n) (u n)‖ ≤ (L n)^(-q)*L n :=
      (norm_sub_rev _ _).trans_le (he.trans (le_mul_of_one_le_right
        (Real.rpow_nonneg hl₀.le _) (by linarith only [hl])))
    refine ⟨test,(hReady i).approx ((add_le_add hd le_rfl).trans ?_)⟩
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
    rw [← mul_assoc,mul_comm (L n),← Real.rpow_add_one hl₀.ne',
      show -q+1 = -(p+1+45) by dsimp [q]; ring]
  filter_upwards [dates,hw,hL.eventually (installed.2 (p+1) (by positivity)),
    hL.eventually_gt_atTop 0] with n ht step prices hl
  have gate := (prices step.1 step.2.1).2 (j n) step.2.2.1 step.2.2.2.1
    (ht 0 left_mem_uIcc).1 i
  have price := gate.exact_path (G n).stone (x := u n) (D := L n) le_rfl
    (fun t ht' => (ht t (Icc_subset_uIcc ht')).2)
  rw [ite_eq_left rfl,add_zero,← Real.rpow_add_one hl.ne',show -(p+1)+1 = -p by ring] at price
  exact price

end QG.Scalar.Dynamics.Einstein
