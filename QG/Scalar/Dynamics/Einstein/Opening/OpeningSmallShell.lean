import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallReference
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallMaskColumn
import QG.Scalar.Dynamics.Einstein.Opening.OpeningReferenceColumn
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRetainedCubic

/-! `sp:II:dy:restore`. Apply the carrier test also after the cubic transfer. The full
physical mask occurs twice in the shell. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private opening_frame from QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw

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

set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc

private theorem opening_small_left {P T : Op completedHilbert} {U : Auto}
    {l : ℝ} (hl : 0 < l) (v : completedHilbert.E)
    (h : let z := (l:ℂ)⁻¹^2 • U.symm (T (U v))
      ‖P (U z) - U z‖ ≤ l^(-(9:ℝ))) :
    ‖P (T (U v)) - T (U v)‖ ≤ l^(-(7:ℝ)) := by
  dsimp only at h
  rw [map_smul, U.apply_symm_apply, map_smul, ← smul_sub, norm_smul, norm_pow,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hl.le, inv_pow] at h
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr (sq_pos_of_pos hl))).mp
  rw [← Real.rpow_two, ← Real.rpow_neg hl.le, ← Real.rpow_add hl]
  rw [show -(2:ℝ) + -7 = -9 by norm_num,Real.rpow_neg hl.le,Real.rpow_two]
  exact h

/-- Uniformly over the retained list, both carrier tests may be removed
on the displaced core. The radius ceiling matches both finite sums. -/
theorem opening_small_shell (hδ : 0 < δ) (ha : 0 < a) (hx : MiddleInput b x)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(5/8:ℝ)))
    (hi : BroadIntervals c W L (fun n => toEnergy c (x n)))
    (hp : BroadPrices Z.window L (fun n => toEnergy c (x n)))
    (hw : ∀ᶠ n in atTop, BroadLowPrice (L n) (toAmp c (toEnergy c (x n))))
    (v : ℕ → CoreJ) (hv : JointColumn Jc L (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ j m, L n^(98/100:ℝ) ≤ r (Z.window.d+m) →
      r (Z.window.d+m) ≤ (L n^10)^32 →
      let u := frame (L n) (L n • toAmp c (toEnergy c (x n))) (v n).1
      let S := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) m
      let P := Y.mask j m
      ‖(P*S*P) u - S u‖ ≤ L n^(-(5:ℝ)) := by
  have hy := (hx.labels (c := c) hL hb).1
  have hk : 1 ≤ (10:ℕ) := by decide
  have wide : Tendsto (fun n => L n^10) atTop atTop :=
    (tendsto_pow_atTop (by decide : (10:ℕ) ≠ 0)).comp hL
  have near := opening_small_reference Y hx hL hb hSmall hv (by norm_num : (0:ℝ) < 7) hk
  have right := opening_small_mask_column Y hδ ha hx hL hb hSmall hi hv 1007 (by norm_num)
  by_contra h
  obtain ⟨φ,hφ,bad⟩ := extraction_of_frequently_atTop ((not_eventually.mp h).and_eventually
    (hL.eventually_ge_atTop 2))
  have ht := hφ.tendsto_atTop
  simp only [not_forall] at bad
  choose j m hm hM fail using fun n => (bad n).1
  have hD (n : ℕ) : 0 ≤ 2*L (φ n)^(201/200:ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans (bad n).2) _)
  let U (n : ℕ) : Auto := frame (L (φ n)) (L (φ n) • toAmp c (toEnergy c (x (φ n))))
  let T (n : ℕ) := broadReference C Z.window (hD n) (m n)
  have hIdx : ∀ᶠ n in atTop, r (Z.window.d + m n) ≤ ((L ∘ φ) n^10)^32 := .of_forall hM
  obtain ⟨A,hA⟩ := opening_retained_cubic C Z.window (hL.comp ht) (hy.comp ht)
    (hp.comp ht) (ht.eventually hw) hk hIdx
  have approx := opening_reference_column hA (hy.comp ht) (hL.comp ht) hk hIdx
    (T := T) (.of_forall fun n => ⟨hD n,rfl⟩) (v ∘ φ) (broad_joint_select hv ht)
  have hx' : MiddleInput (b ∘ φ) (x ∘ φ) := by
    refine ⟨fun n => hx.valid _,fun n => hx.weighted _,fun k => ?_⟩
    obtain ⟨K,hK,hCost⟩ := hx.size k
    exact ⟨K,hK,ht.eventually hCost⟩
  have left := opening_small_mask_approx Y hδ ha hx' (hL.comp ht) (hb.comp ht)
    (ht.eventually hSmall) (hi.comp ht) approx 9 (by norm_num)
  obtain ⟨n,hLeft,hRight,hNear,hWide⟩ :=
    (left.and (ht.eventually (right.and (near.and (wide.eventually (broad_dated_wide Y)))))).exists
  let l := L (φ n)
  have hl₂ : 2 ≤ l := (bad n).2
  have hl : 1 ≤ l := by linarith only [hl₂]
  have hl₀ := zero_lt_one.trans_le hl
  have hRad : l^(2/3:ℝ) ≤ r (Z.window.d + m n) :=
    (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (2/3:ℝ) ≤ 98/100)).trans (hm n)
  let u : completedHilbert.E := U n (v (φ n)).1
  let P := Y.mask (j n) (m n)
  let S := Z.window.datedShell completedSectors (Y.U (2*l^(201/200:ℝ))) (m n)
  have hOut : ‖P (T n u) - T n u‖ ≤ l^(-(7:ℝ)) := by
    apply opening_small_left (U := U n) hl₀ (v (φ n)).1
    let z := (l:ℂ)⁻¹^2 • (U n).symm (T n u)
    have hEq : U n = frame l (l • x (φ n)) := opening_frame c l (hx.valid (φ n))
    change ‖P (U n z) - U n z‖ ≤ _
    rw [hEq]
    exact hLeft (j n) (m n) hRad
  have hIn : ‖P u - u‖ ≤ l^(-(1007:ℝ)) := by
    dsimp only [u,U]
    rw [opening_frame c _ (hx.valid (φ n))]
    exact hRight (j n) (m n) hRad
  have hRef : ‖S u - T n u‖ ≤ l^(-(7:ℝ)) := by
    dsimp only [u,U]
    rw [opening_frame c _ (hx.valid (φ n))]
    exact hNear (hD n) _ (hM n)
  have hNorm : ‖S‖ ≤ (l^10)^100 := hWide (hD n)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl₀.le (le_self_pow₀ hl (by decide))
      (by norm_num)) (by norm_num)) _ (hM n)
  have hFirst : ‖S (P u) - S u‖ ≤ l^(-(7:ℝ)) := by
    rw [← map_sub]
    refine (S.le_of_opNorm_le hNorm _).trans ((mul_le_mul_of_nonneg_left hIn (by positivity)).trans_eq ?_)
    rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_add hl₀]
    norm_num
  have hP := (Y.masks (j n) (m n)).contract (S (P u) - T n u)
  rw [map_sub] at hP
  have hMid := norm_sub_le_norm_sub_add_norm_sub (S (P u)) (S u) (T n u)
  have hEnd := norm_sub_le_norm_sub_add_norm_sub (P (T n u)) (T n u) (S u)
  rw [norm_sub_rev (T n u) (S u)] at hEnd
  apply fail n
  change ‖P (S (P u)) - S u‖ ≤ l^(-(5:ℝ))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P (T n u)) _).trans ?_
  calc
    _ ≤ 4*l^(-(7:ℝ)) := by
      change ‖P (S (P u)) - P (T n u)‖ ≤ _ at hP
      linarith only [hP,hFirst,hMid,hEnd,hRef,hOut]
    _ ≤ l^(2:ℝ)*l^(-(7:ℝ)) :=
      mul_le_mul_of_nonneg_right (by rw [Real.rpow_two]; nlinarith only [hl₂])
        (Real.rpow_nonneg hl₀.le _)
    _ = _ := by rw [← Real.rpow_add hl₀]; norm_num

end QG.Scalar.Dynamics.Einstein
