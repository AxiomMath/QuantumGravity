import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArcDifference

/-! The two one-sided label differences and their sum are measured
in every fixed weighted amplitude norm on the same signed arc. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ} {W : Windows}

set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert


open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

variable {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {j₀ : ℕ}
    {L b u : ℕ → ℝ} {I : ℕ → Finset ℕ} {x : ℕ → ℝ → Amp}
    {f : ℕ → ℝ → ℝ → Amp} {t : ℝ}

/-- One threshold covers the whole signed segment and both displacements
from the moving base strength at this order. -/
theorem ResponseArc.delta_prices (h : ResponseArc C w W I L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) (ht : t ∈ Icc (-1:ℝ) 1)
    (hu : ∀ᶠ n in atTop, 0 ≤ u n ∧
      |b n| + |u n| < responseWidth (responseRoot W (L n))) {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ uIcc 0 t,
      let d := fun r => f n (b n+r) a - f n (b n) a
      let P := fun y p => Amplitude (weightAmp (labelWeight m) y) ∧
        normAmp (weightAmp (labelWeight m) y) ≤ L n^ε*p
      P (d (u n)) (u n) ∧ P (d (-u n)) (u n) ∧
        P (d (u n) + d (-u n)) (u n * u n) := by
  obtain ⟨K,hK,hPrice⟩ := h.difference hw hL hm
  have hSub : uIcc 0 t ⊆ Icc (-1:ℝ) 1 := uIcc_subset_Icc ⟨by norm_num,by norm_num⟩ ht
  filter_upwards [hPrice,hu,h.motion,hL.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (half_pos hε)).comp hL).eventually_ge_atTop K,
    response_root_slow W hL (ε/2) (half_pos hε)] with n hn hu hMotion hl hk hRoot a ha
  intro d P
  let G := responseRoot W (L n)
  have hG : 1 ≤ G := response_root_one W _
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hRate : G ≤ L n^(ε/2) := by
    simpa only [G,zero_add,abs_of_nonneg hG₀] using hRoot
  change K ≤ L n^(ε/2) at hk
  have hKG : K*G ≤ L n^ε :=
    (mul_le_mul hk hRate hG₀ (Real.rpow_nonneg hl.le _)).trans_eq
      (by rw [← Real.rpow_add hl,add_halves])
  have hK' := (le_mul_of_one_le_right hK hG).trans hKG
  have hBN : |b n| < responseWidth G :=
    (le_add_of_nonneg_right (abs_nonneg (u n))).trans_lt hu.2
  have hValid (r : ℝ) (hr : |r| < responseWidth G) :
      Amplitude (weightAmp (labelWeight m) (f n r a)) :=
    (hMotion.choose_spec r hr).choose_spec.2.1 a m
  have hFirst (r : ℝ) (hr : |r| = |u n|) : P (d r) (u n) := by
    have hIn : |b n| + |r| < responseWidth G := by rw [hr]; exact hu.2
    constructor
    · dsimp only [d]
      rw [weightAmp_sub]
      exact amplitude_sub (hValid _ ((abs_add_le _ _).trans_lt hIn)) (hValid _ hBN)
    · apply (hn a (hSub ha) _ _ hIn).1.trans
      rw [hr,abs_of_nonneg hu.1]
      exact mul_le_mul_of_nonneg_right hK' hu.1
  have hP := hFirst (u n) rfl
  have hM := hFirst (-u n) (abs_neg _)
  refine ⟨hP,hM,?_,?_⟩
  · rw [weighted_amp_add]
    exact amplitude_add hP.1 hM.1
  · apply (hn a (hSub ha) _ _ hu.2).2.trans
    rw [← pow_two]
    exact mul_le_mul_of_nonneg_right hKG (sq_nonneg _)

end QG.Scalar.Dynamics.Einstein
