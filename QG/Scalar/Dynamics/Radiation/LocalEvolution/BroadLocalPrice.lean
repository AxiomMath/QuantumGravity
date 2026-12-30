import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadPositioned
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs

/-! Comparison through the two ordered partial local rotations. -/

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
    {F : Bool → NewtonLocalGroup c} {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}
    {V U : Bool → Auto} {L b : ℕ → ℝ} {x : ℕ → Amp}

private def broadLocalStep {c : Constants} (F : Bool → NewtonLocalGroup c)
    (V : Bool → Auto) (i : Bool) (v : completedHilbert.E) : ℝ :=
  let time := -1/c.hbar
  let u := if i then (F false).flow time v else v
  ‖V i u - (F i).flow time u‖

private theorem BroadPositioned.local_step (h : BroadPositioned Y F s near P V U)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x) (hLarge : BroadFrequencyLarge W L x) (hM : P L x)
    (hd : ∀ᶠ n in atTop, let d := L n*xNorm 0 (toEnergy c (x n))^2
      L n^(99/100:ℝ) ≤ d ∧ d ≤ L n)
    {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} (hv : BroadInputs (base c) L R D v)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ i, let l := L n
      let u := pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
      broadLocalStep F V i u ≤
        (l^(-p) + (if R n = 1 then 0 else l^(-95/100:ℝ)*(R n)^(3/2:ℝ)))*D n := by
  filter_upwards [hL.eventually (h.2 p hp),hd,hv.1,
    h.1 (p+45) (by positivity) hL hb hx hLarge hM hv] with n gate hd' hR prep i
  intro l u
  let y := if i then (F false).flow τ u else u
  have price := (gate hd'.1 hd'.2).1 i
  refine price.exact_path (F i).stone (x := y) hR.1 ?_
  intro r hr
  have htime : |τ*r| ≤ c.hbar⁻¹ := by
    rw [abs_mul,abs_div,abs_neg,abs_one,abs_of_pos c.quantum,one_div,abs_of_nonneg hr.1]
    exact mul_le_of_le_one_right (inv_nonneg.mpr c.quantum.le) hr.2
  exact prep.1 hd'.1 hd'.2 i _ htime

private theorem broad_price_local_bound {ξ l R D : ℝ} (hl : 1 ≤ l) (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hξ : 0 < ξ)
    (hBall : let D' := l^(ξ/2)*D
      let E := |τ| * (2*(l^(-93/100 : ℝ)*R^(3/2 : ℝ)*D'))
      (l^(-(2:ℝ)) + (if R = 1 then 0 else l^(-95/100:ℝ)*R^(3/2:ℝ)))*D' + 2*E ≤
        l^(-93/100+ξ:ℝ)*R^(3/2:ℝ)*D) :
    (l^(-(2:ℝ)) + (if R = 1 then 0 else l^(-95/100:ℝ)*R^(3/2:ℝ)))*D ≤
      l^(-93/100+ξ:ℝ)*R^(3/2:ℝ)*D := by
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ := zero_lt_one.trans_le hR
  refine le_trans ?_ hBall
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ ?_) (by positivity)
  · exact le_mul_of_one_le_left hD (Real.one_le_rpow hl (half_pos hξ).le)
  · split <;> positivity

theorem BroadPositioned.local_price (h : BroadPositioned Y F s near P V U)
    (hP : BroadReachArcs C Z.window δ a P)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : BroadEntry c L b x) (hLarge : BroadFrequencyLarge W L x) (hM : P L x)
    (hd : ∀ᶠ n in atTop, let d := L n*xNorm 0 (toEnergy c (x n))^2
      L n^(99/100:ℝ) ≤ d ∧ d ≤ L n) (rot : NewtonLocalRotation Z F) :
    BroadColumnPrice c L (broadFrameLabel c L x)
      (fun _ u => let inner : completedHilbert.E := Z.inner.map u
        ‖inner - V true (V false u)‖) := by
  have one (i : Bool) :
      BroadColumnPrice c L (broadFrameLabel c L x) (fun _ => broadLocalStep F V i) := by
    constructor
    · intro φ hφ R D v hv ξ hξ
      have hScale := hL.comp hφ
      have large : BroadFrequencyLarge W (L ∘ φ) (x ∘ φ) := fun K hK =>
        hφ.eventually (hLarge K hK)
      have price := h.local_step hScale (hb.comp hφ) (hx.subseq hφ) large (hP.comp hM hφ)
        (hφ.eventually hd) hv (by norm_num : (0:ℝ) < 2)
      filter_upwards [price,hv.1,hScale.eventually_ge_atTop 1,hScale.eventually (broad_gate_ball c hξ)]
        with n step hR hl ball
      have hD := (norm_nonneg _).trans hR.2.2
      exact (step i).trans (broad_price_local_bound (c := c) hl hR.1 hD hξ (ball hR.1 hD))
    · intro v hv p hp
      have price := h.local_step hL hb hx hLarge hM hd (broad_joint_inputs c hL hv)
        (add_pos hp one_pos)
      filter_upwards [price,hL.eventually_gt_atTop 0] with n step hl
      have hs := step i
      simpa only [ite_true,add_zero,← Real.rpow_add_one hl.ne',
        show -(p+1)+1 = -p by ring] using hs
  refine BroadColumnPrice.triangle hL (one false) (one true) ?_
  intro n u
  rw [rot.1]
  change ‖(F true).flow τ ((F false).flow τ u) - V true (V false u)‖ ≤ _
  rw [norm_sub_rev]
  have hEq : ‖V true (V false u) - V true ((F false).flow τ u)‖ = broadLocalStep F V false u := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    rfl
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V true ((F false).flow τ u)) _).trans
    (add_le_add hEq.le le_rfl)

end QG.Scalar.Dynamics.Radiation
