import QG.Scalar.Dynamics.Radiation.Trials.BroadArcDefect

/-! `sp:II:dy:subtract`, comparison of generators. Use the same moving phase and joint
quadratic evolution for the raw and interval generators. The price of the finite-count
restoration is paid on the entire joint orbit. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open private broad_joint_track from QG.Scalar.Dynamics.Radiation.Trials.BroadArcVariation

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ} {b : Bool} {L : ℕ → ℝ}
    {y g : ℕ → ℝ → Amp} {α θ : ℕ → ℝ → ℝ}
    {G H : ℕ → Spectrum completedHilbert}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
local notation "Auto" => Unitary completedHilbert completedHilbert
local notation "frame" => pulseLabFrame (base c) completedSectors

/-- Compare on the displaced, uncut column at each choice of dates. -/
def OpeningGeneratorBound (c : Constants) (L : ℕ → ℝ) (y : ℕ → ℝ → Amp)
    (G H : ℕ → Spectrum completedHilbert) : Prop :=
  ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 1) → ∀ v, JointColumn (completedSectors.jointEnergy c.hbar 1) L v →
    ∀ᶠ n in atTop,
      let T : Auto := pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) (q n))
      ∃ x z, Graph (G n).operator (T (v n)) x ∧ Graph (H n).operator (T (v n)) z ∧
        ‖x-z‖ ≤ 4 * L n^(-31/32:ℝ)

private theorem opening_contact_error {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop)
    (h : BroadApproxColumn Jc L (fun n => (L n:ℂ) • v n)) :
    ∀ᶠ n in atTop, ‖v n‖ ≤ 2 * L n^(-31/32:ℝ) := by
  obtain ⟨z,hz,near⟩ := h 1 one_pos
  obtain ⟨A,hA,price⟩ := hz.price hL 0
  filter_upwards [near,price,hA (1/32) (by norm_num),hL.eventually_ge_atTop 1]
    with n err hGraph hRate hl
  obtain ⟨x,hx,hxN⟩ := hGraph.2
  rw [Nat.cast_zero,powerZero] at hx
  rw [abs_of_nonneg hGraph.1,zero_add] at hRate
  have hp := zero_lt_one.trans_le hl
  have bound := (norm_le_norm_sub_add ((L n:ℂ) • v n) (z n)).trans
    (add_le_add (err.trans (Real.rpow_le_rpow_of_exponent_le hl
      (by norm_num : -(1:ℝ) ≤ 1/32))) ((congrArg norm hx).le.trans (hxN.trans hRate)))
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp.le,← two_mul] at bound
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_left_comm,show L n * L n^(-31/32:ℝ) = L n^(1/32:ℝ) by
    rw [mul_comm,← Real.rpow_add_one hp.ne']; norm_num]
  exact bound

variable {V : ℕ → ℝ → ℝ → Auto} {W : ℕ → ℝ → Auto}

/-- Integrate at all selected dates. No differentiation of an energy or
number cutoff is involved in this comparison. -/
private theorem opening_arc_core {A : ℕ → ℝ → Module.End ℂ CoreJ}
    (hL : Tendsto L atTop atTop)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) b (L n) 1 (y n) (g n) (α n))
    (hθ : ∀ᶠ n in atTop, BroadColourPhase c (L n) 1 (y n) (g n) (α n) (θ n))
    (hA : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) 1, BroadQuadraticLift C w δ a (j n) b (L n)
      (y n s) (g n s) (α n s) (A n s))
    (hV : BroadJointFlow Jc L 1 (-1/c.hbar) A V)
    (hW : ∀ᶠ n in atTop, Stone (H n) (W n))
    (hD : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 1) →
      BroadJointDefect C w δ a j b L (fun n => y n (q n)) G)
    (hG : OpeningGeneratorBound c L y G H)
    {v : ℕ → CoreJ} (hv : JointColumn Jc L (fun n => (v n).1)) :
    ∀ᶠ n in atTop,
      ‖V n 0 1 (v n).1 - broadArcFlow c (L n) (y n) (θ n) (W n) 0 1 (v n).1‖ ≤
        L n^(-15/16:ℝ) := by
  let f (n : ℕ) (s : ℝ) := broadArcFlow c (L n) (y n) (θ n) (W n) s 1
    (V n 0 s (v n).1)
  let κ := -(Complex.I * ((-1/c.hbar:ℝ):ℂ))
  have step (q : ℕ → ℝ) (hq : ∀ n, q n ∈ uIcc (0:ℝ) 1) :
      ∀ᶠ n in atTop, HasDerivAt (f n) (deriv (f n) (q n)) (q n) ∧
        ‖deriv (f n) (q n)‖ ≤ L n^(-15/16:ℝ) := by
    obtain ⟨z,hz,hTrack⟩ := broad_joint_track hV (r := fun _ => 0)
      (fun _ => left_mem_uIcc) hq hv
    let good (n : ℕ) := BroadQuadraticLift C w δ a (j n) b (L n)
      (y n (q n)) (g n (q n)) (α n (q n)) (A n (q n))
    have hGood : ∀ᶠ n in atTop, good n := hA.mono fun n hn => hn _ (hq n)
    choose! P Q hP hLine hQ using fun n (h : good n) => BroadQuadraticLift.split h
    obtain ⟨x,hx,hErr⟩ := hD q hq z hz P (hGood.mono hP)
    filter_upwards [hc,hθ,hGood,hTrack,hW,hx,hG q hq _ hz,opening_contact_error hL hErr,
      hL.eventually_gt_atTop 0,
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32)).comp hL).eventually_ge_atTop (‖κ‖*6)]
      with n hc hθ hGood hd hW hx hGraph hError hl hRate
    let T : Auto := frame (L n) (broadLabel c (L n) (y n) (q n))
    let e := newtonJointToFree completedSectors c (z n)
    obtain ⟨u,r,hu,hr,hClose⟩ := hGraph
    have huEq : u = T (x n) := graphUnique hu hx
    have hY : Graph (H n).operator (T e.1) (T (T.symm r)) := by
      rw [T.apply_symm_apply]
      exact hr
    have hF := hd.2
    rw [hQ n hGood (z n)] at hF
    have hDeriv := broad_arc_derivative (s := 1) hW hc hθ (hq n) (z := e) hd.1
      (hLine n hGood) hF hY
    change HasDerivAt (f n) _ (q n) at hDeriv
    rw [hDeriv.deriv]
    refine ⟨hDeriv,?_⟩
    have hNear : ‖T.symm r - x n‖ ≤ 4 * L n^(-31/32:ℝ) := by
      rw [← T.norm_map,map_sub,T.apply_symm_apply,← huEq,norm_sub_rev]
      exact hClose
    rw [LinearIsometryEquiv.norm_map,norm_smul]
    calc
      _ ≤ ‖κ‖ * (4 * L n^(-31/32:ℝ) + 2 * L n^(-31/32:ℝ)) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ (x n) _).trans
          (add_le_add hNear hError)) (norm_nonneg _)
      _ = ‖κ‖*6 * L n^(-31/32:ℝ) := by ring
      _ ≤ L n^(1/32:ℝ) * L n^(-31/32:ℝ) :=
        mul_le_mul_of_nonneg_right hRate (Real.rpow_nonneg hl.le _)
      _ = _ := by rw [← Real.rpow_add hl]; norm_num
  have allDates := broad_dates_all (t := 1)
    (p := fun n s => HasDerivAt (f n) (deriv (f n) s) s ∧
      ‖deriv (f n) s‖ ≤ L n^(-15/16:ℝ)) step
  filter_upwards [allDates,hW,hV.orbit] with n hall hw hId
  have hMean := (convex_uIcc (𝕜 := ℝ) (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hall s hs).1.hasDerivWithinAt) (fun s hs => (hall s hs).2)
    left_mem_uIcc right_mem_uIcc
  simpa only [f,broad_arc_zero hw,hId.1,sub_zero,norm_one,mul_one] using hMean

/-- The phase-corrected joint solution at the endpoint serves both the
raw and the installed interval problems, for every joint column. -/
theorem opening_arc_bound {A : ℕ → ℝ → Module.End ℂ CoreJ}
    (hL : Tendsto L atTop atTop)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) b (L n) 1 (y n) (g n) (α n))
    (hθ : ∀ᶠ n in atTop, BroadColourPhase c (L n) 1 (y n) (g n) (α n) (θ n))
    (hA : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) 1, BroadQuadraticLift C w δ a (j n) b (L n)
      (y n s) (g n s) (α n s) (A n s))
    (hV : BroadJointFlow Jc L 1 (-1/c.hbar) A V)
    (hW : ∀ᶠ n in atTop, Stone (H n) (W n))
    (hD : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 1) →
      BroadJointDefect C w δ a j b L (fun n => y n (q n)) G)
    (hG : OpeningGeneratorBound c L y G H)
    {v : ℕ → completedHilbert.E} (hv : JointColumn Jc L v) :
    ∀ᶠ n in atTop,
      let T : ℝ → Auto := fun s => frame (L n) (broadLabel c (L n) (y n) s)
      ‖W n (-1/c.hbar) (T 0 (v n)) - T 1 (broadPhased (V n 0 1) (θ n 1) (v n))‖ ≤
        3 * L n^(-15/16:ℝ) := by
  obtain ⟨u,hu,he⟩ := broad_column_core
    (completedSectors.joint_nonnegative c.quantum zero_le_one) hL hv
  filter_upwards [opening_arc_core hL hc hθ hA hV hW hD hG hu,hθ,
    he (15/16) (by norm_num)] with n hCore hPhase hErr T
  let U := broadArcFlow c (L n) (y n) (θ n) (W n) 0 1
  have hExit : (T 1).symm (W n (-1/c.hbar) (T 0 (v n))) = broadPhased U (θ n 1) (v n) := by
    have h := (broad_arc_exit (c := c) (y := y n) (l := L n) (t := 1) hPhase.1 (W n) (v n)).symm
    rw [mul_one] at h
    exact h
  have hNear (P : Auto) : ‖P (v n) - P (u n).1‖ ≤ L n^(-15/16:ℝ) := by
    rw [← map_sub,P.norm_map,neg_div]
    exact hErr
  rw [← (T 1).symm.norm_map,map_sub,(T 1).symm_apply_apply,hExit,norm_sub_rev]
  change ‖cis (θ n 1) • V n 0 1 (v n) - cis (θ n 1) • U (v n)‖ ≤ _
  rw [← smul_sub,norm_smul,show ‖cis (θ n 1)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V n 0 1 (u n).1) _).trans ?_
  have hEnd := norm_sub_le_norm_sub_add_norm_sub (V n 0 1 (u n).1) (U (u n).1) (U (v n))
  rw [norm_sub_rev (U (u n).1)] at hEnd
  exact (add_le_add (hNear _) (hEnd.trans (add_le_add hCore (hNear U)))).trans_eq (by ring)

end QG.Scalar.Dynamics.Einstein
