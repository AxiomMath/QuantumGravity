import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Fields.Probes.Moments.ResponseLiteralStone
import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy

/-! Two physical probe applications on a single shifted free-energy graph. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private halfOrder from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c}

/-- The normalized commuting probe loses half an ordinary energy order
per application. Its squared action gains a square-root inverse scale
from the original label weight. -/
theorem newton_probe_square_decay (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (h : Label)
    (hc : commutingShift h = 0) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
      Graph ((S.fock c.hbar).energy.power 1) (x.J.symm u) y →
      let D := (w.Φ (responseProbe L (amplitude c.hbar h))).operator
      ∃ g k, Graph D u g ∧ Graph D g k ∧ ‖g‖ ≤ C * ‖y‖ ∧
        ‖k‖ ≤ (C / Real.sqrt L) * ‖y‖ := by
  obtain ⟨K, hK, hLift⟩ := response_ordinary_half_energy_lift (c := c) S 1
  let f := amplitude c.hbar h
  let M := normAmp (weightAmp (labelWeight 1) f)
  let P := K * M
  have hP : 0 ≤ P := mul_nonneg hK.le (Real.sqrt_nonneg _)
  refine ⟨max P (P^2), hP.trans (le_max_left _ _), ?_⟩
  intro L hL u y hy
  dsimp only
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let d := responseProbe L f
  let r := L ^ (-(1/4) : ℝ)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hL₀.le _
  have hr₁ : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hrScale : L⁻¹ * L ^ (3/4 : ℝ) = r := by
    calc
      _ = L ^ (-(1 : ℝ)) * L ^ (3/4 : ℝ) := by rw [Real.rpow_neg hL₀.le, Real.rpow_one]
      _ = r := by rw [← Real.rpow_add hL₀]; norm_num [r]
  have hrSq : r^2 = (Real.sqrt L)⁻¹ := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hL₀.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hL₀.le]
    norm_num
  obtain ⟨hd, hdw, hdN⟩ := response_scaled_label_weight (c := c) h hL₀ L⁻¹ 1
  change Amplitude d at hd
  change Amplitude (weightAmp (labelWeight 1) d) at hdw
  have hdPrice : K * normAmp (weightAmp (labelWeight 1) d) ≤ P * r := by
    change normAmp (weightAmp (labelWeight 1) d) ≤
      (|L⁻¹| * ((max 1 L⁻¹)^1 * (max 1 L)^(3/4 : ℝ))) * M at hdN
    rw [max_eq_left (inv_le_one_of_one_le₀ hL), max_eq_right hL, one_pow, one_mul,
      abs_of_nonneg (inv_nonneg.mpr hL₀.le), hrScale] at hdN
    exact (mul_le_mul_of_nonneg_left hdN hK.le).trans_eq (by dsimp only [P]; ring)
  have hOrd := field_ordinary x A S B hx w hd
  have hAction (t : ℝ) (v : x.H.E) :
      w.W (t • d) (x.J v) = x.J (S.displacement (t • d) v) := by
    have he : t • d = (L * (L⁻¹ * (t * L⁻¹))) • dilate L f := by
      dsimp only [d, responseProbe]
      rw [smul_smul, ← mul_assoc L, mul_inv_cancel₀ hL₀.ne', one_mul]
    rw [he]
    exact sharpReturn_firstKick_eq_ordinary A S B hx w h hc hL₀ (L⁻¹ * (t * L⁻¹)) v
  have hTransfer (v z : x.H.E) :
      Graph (w.freeΦ d).operator v z ↔ Graph (w.Φ d).operator (x.J v) (x.J z) :=
    transferGraph (stone_law hOrd (w.physical d hd) x.J hAction) freqMeas v z
  let E := (S.fock c.hbar).energy
  have hy' : Graph (E.power ((1/2 : ℝ) + halfOrder)) (x.J.symm u) y := by
    norm_num [halfOrder, E, hy]
  obtain ⟨g, hg, z, hz, hzN⟩ := hLift (1/2) (by norm_num) (by norm_num) hd hdw hOrd hy'
  have hz' : Graph (E.power (0 + halfOrder)) g z := by
    simpa only [zero_add] using hz
  obtain ⟨k, hk, q, hq, hqN⟩ := hLift 0 (by norm_num) (by norm_num) hd hdw hOrd hz'
  have hgPhysical := (hTransfer _ _).mp hg
  rw [x.J.apply_symm_apply] at hgPhysical
  have hzBound : ‖z‖ ≤ P * r * ‖y‖ :=
    hzN.trans (mul_le_mul_of_nonneg_right hdPrice (norm_nonneg _))
  refine ⟨x.J g, x.J k, hgPhysical, (hTransfer _ _).mp hk, ?_, ?_⟩
  · rw [x.J.norm_map]
    calc
      ‖g‖ ≤ ‖z‖ := powerExpansive (S.energyScale c.quantum).nonnegative (by norm_num) hz
      _ ≤ P*r*‖y‖ := hzBound
      _ ≤ P*‖y‖ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hP hr₁) (norm_nonneg _)
      _ ≤ max P (P^2)*‖y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hqEq : k = q := (powerZero E _ _).mp hq
    rw [x.J.norm_map, hqEq]
    calc
      ‖q‖ ≤ K * normAmp (weightAmp (labelWeight 1) d) * ‖z‖ := hqN
      _ ≤ (P*r) * ‖z‖ := mul_le_mul_of_nonneg_right hdPrice (norm_nonneg _)
      _ ≤ (P*r) * (P*r*‖y‖) := mul_le_mul_of_nonneg_left hzBound (mul_nonneg hP hr₀)
      _ = (P^2 / Real.sqrt L) * ‖y‖ := by rw [div_eq_mul_inv, ← hrSq]; ring
      _ ≤ (max P (P^2) / Real.sqrt L) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
          (Real.sqrt_nonneg _)) (norm_nonneg _)

/-- Both applications of the actual commuting probe are controlled by
one order-one free-energy graph of the input in the cut frame. -/
theorem newton_probe_square (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (h : Label)
    (hc : commutingShift h = 0) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
      Graph ((S.fock c.hbar).energy.power 1) (x.J.symm u) y →
      let D := (w.Φ (responseProbe L (amplitude c.hbar h))).operator
      ∃ g k, Graph D u g ∧ Graph D g k ∧ ‖g‖ ≤ C * ‖y‖ ∧ ‖k‖ ≤ C * ‖y‖ := by
  obtain ⟨C, hC, hGraph⟩ := newton_probe_square_decay w A S B hx h hc
  refine ⟨C, hC, fun {L} hL {u y} hy => ?_⟩
  obtain ⟨g, k, hg, hk, hgN, hkN⟩ := hGraph hL hy
  exact ⟨g, k, hg, hk, hgN, hkN.trans (mul_le_mul_of_nonneg_right
    (div_le_self hC (Real.one_le_sqrt.mpr hL)) (norm_nonneg _))⟩

end QG.Scalar.Fields
