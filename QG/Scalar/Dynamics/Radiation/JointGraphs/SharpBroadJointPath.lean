import QG.Scalar.Dynamics.Radiation.Trials.BroadArcFlow
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadIteration

/-! A single joint column tracks the signed physical path at all orders
after restoring the endpoint phase. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open Einstein (JointColumn)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants}

local notation "Jc" => completedSectors.jointEnergy c.hbar 1

/-- At any sequence of signed dates, the physical evolution of a joint
column is approximated in the displaced frame by a single joint column. -/
theorem broad_joint_path {L : ℕ → ℝ} {t : ℝ}
    {y : ℕ → ℝ → Amp} {θ : ℕ → ℝ → ℝ} {W : ℕ → ℝ → Auto}
    {V : ℕ → ℝ → ℝ → Auto} (hL : Tendsto L atTop atTop)
    (hθ : ∀ᶠ n in atTop, θ n 0 = 0)
    (h : BroadVariation Jc L t (fun n => broadArcFlow c (L n) (y n) (θ n) (W n)) V)
    {v : ℕ → completedHilbert.E} (hv : JointColumn Jc L v)
    (s : ℕ → ℝ) (hs : ∀ n, s n ∈ uIcc 0 t) :
    let A (n : ℕ) (q : ℝ) : Auto := pulseLabFrame (base c) completedSectors (L n)
      (broadLabel c (L n) (y n) q)
    ∃ u, JointColumn Jc L u ∧ ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
      ‖W n ((-1/c.hbar)*s n) (A n 0 (v n)) - A n (s n) (u n)‖ ≤ (L n)^(-p) := by
  intro A
  let U (n : ℕ) := broadArcFlow c (L n) (y n) (θ n) (W n)
  let phase (n : ℕ) := cis (θ n (s n))
  let exactColumn (n : ℕ) := U n 0 (s n) (v n)
  let leading (n : ℕ) := V n 0 (s n) (v n)
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hZero : ∀ _ : ℕ, (0 : ℝ) ∈ uIcc 0 t := fun _ => left_mem_uIcc
  obtain ⟨w, hw, hError⟩ := h.correction hJ hL (r := fun _ => 0) (s := s) hZero hs hv
  have hLeading : JointColumn Jc L leading := h.columns (fun _ => 0) s hZero hs v hv
  have hInverse : ∀ᶠ n in atTop, ‖(L n : ℂ)⁻¹‖ ≤ 1 := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hl
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hl)]
    exact inv_le_one_of_one_le₀ hl
  have hPhase (n : ℕ) : ‖phase n‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  let corrected (n : ℕ) := leading n - (L n : ℂ)⁻¹ • w n
  let u (n : ℕ) := phase n • corrected n
  have hCorrected : JointColumn Jc L corrected :=
    hLeading.sub (hw.smul zero_le_one hInverse)
  refine ⟨u, hCorrected.smul zero_le_one (Eventually.of_forall fun n => (hPhase n).le), ?_⟩
  intro p hp
  filter_upwards [hθ, hError p hp, hInverse, hL.eventually_gt_atTop 0] with n hθn he hi hl
  have hExit := broad_arc_exit (c := c) (l := L n) (y := y n) (t := s n) hθn (W n) (v n)
  change phase n • exactColumn n =
    (A n (s n)).symm (W n ((-1/c.hbar)*s n) (A n 0 (v n))) at hExit
  have hPhysical : W n ((-1/c.hbar)*s n) (A n 0 (v n)) =
      A n (s n) (phase n • exactColumn n) := by
    rw [hExit, LinearIsometryEquiv.apply_symm_apply]
  rw [hPhysical, ← map_sub, (A n (s n)).norm_map]
  change ‖phase n • exactColumn n - phase n • corrected n‖ ≤ _
  rw [← smul_sub, norm_smul, hPhase n, one_mul]
  have hCancel : exactColumn n - corrected n =
      -((L n : ℂ)⁻¹ • ((L n : ℂ) • (leading n - exactColumn n) - w n)) := by
    dsimp only [corrected]
    rw [smul_sub _ ((L n : ℂ) • _), inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hl.ne')]
    abel
  rw [hCancel, norm_neg, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans he

end QG.Scalar.Dynamics.Radiation
