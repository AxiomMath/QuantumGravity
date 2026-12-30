import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointSingle
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatRestore

/-! The retained and extreme reference shells on the joint core. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open Einstein (JointColumn)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → Amp}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)

/-- The bare reference shell admits arbitrary joint approximation with the
retained low contact or, above the radius cutoff, the zero contact. -/
theorem broad_joint_bare (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y) (hp : BroadPrices w L y)
    (hw : ∀ᶠ n in atTop, BroadLowPrice (L n) (toAmp c (y n)))
    {k : ℕ} (hk : 1 ≤ k) (hi : ∀ᶠ n in atTop, r (w.d+i n) ≤ (L n^k)^32)
    {F : ℕ → EndE} (hF : ∀ᶠ n in atTop,
      (r (w.d+i n) ≤ L n^32 ∧ ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
        BroadLowRow C w (i n) hl hf (F n)) ∨ (L n^32 ≤ r (w.d+i n) ∧ F n = 0))
    (v : ℕ → CoreJ) (hv : JointColumn Jc L (fun n => (v n).1)) :
    let U (n : ℕ) : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
    BroadApproxColumn Jc L (fun n => (L n : ℂ) •
      ((U n).symm (broadBareShell C w (L n) (i n) (U n (v n).1)) -
        (F n (newtonJointToFree completedSectors c (v n))).1)) := by
  intro U
  let low (n : ℕ) := r (w.d+i n) ≤ L n^32 ∧
    ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))), BroadLowRow C w (i n) hl hf (F n)
  let high (n : ℕ) := L n^32 ≤ r (w.d+i n) ∧ F n = 0
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨_, _, _, _, V, Q, _, _, hQ⟩ := broad_joint_coefficients C w hL hy (fun _ => 0) i
  apply BroadApproxColumn.cases hJ hL (fun _ => False) (fun _ => False) low high
    (hF.mono fun _ hn => Or.inr (Or.inr hn))
  · intro φ _ h
    exact (h 0).elim
  · intro φ _ h
    exact (h 0).elim
  · intro φ hφ h
    have hl := hL.comp hφ
    obtain ⟨M, hM, hSandwich⟩ := broad_low_sandwich C w hl (hp.comp hφ)
      (i := i ∘ φ) (.of_forall fun n => (h n).1) (V := V ∘ φ) (Q := Q ∘ φ)
      (hφ.eventually hQ) (F := F ∘ φ) (.of_forall fun n => (h n).2)
    exact broad_joint_reference C w hl (hy.comp hφ) hk (hφ.eventually hi)
      hM hSandwich (v ∘ φ) (broad_joint_select hv hφ)
  · intro φ hφ h
    have hl := hL.comp hφ
    have hStage := broad_precision_stage hl w hk (i := i ∘ φ) (hφ.eventually hi)
    have hd := ((hL.eventually_gt_atTop 0).and (hy.smooth.and hw)).mono fun n hn =>
      broad_precision_low w hn.1 hn.2.1.2 hn.2.2 (i n)
    obtain ⟨M, hM, hSandwich⟩ := broad_extreme_sandwich C w hl (i := i ∘ φ)
      (.of_forall fun n => (h n).1) hStage (hφ.eventually hd) (V := V ∘ φ) (Q := Q ∘ φ)
      (hφ.eventually hQ)
    have hHigh := broad_joint_reference C w hl (hy.comp hφ) hk (hφ.eventually hi)
      hM hSandwich (v ∘ φ) (broad_joint_select hv hφ)
    apply hHigh.congr
    exact .of_forall fun n => by simp only [Function.comp_apply, (h n).2, U]

end QG.Scalar.Dynamics.Radiation
