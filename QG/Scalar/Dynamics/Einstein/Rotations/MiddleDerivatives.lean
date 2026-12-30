import QG.Scalar.Fields.Reconstruction.ProbeRemovalStone
import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord
import QG.Scalar.Integration.Calibration.PhysicalWeylPolynomial
import QG.Spectral.Displacement

/-! The marked probe difference and signed kick generator in the physical cut graph. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Canonical QG.Spectral
open QG.Scalar.Integration (cutWeyl_powerPolynomial)
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private probeRemovalWeight_nonneg measurable_probeRemovalWeight
  from QG.Scalar.Fields.Reconstruction.ProbeRemovalWeight
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c}

private theorem mid_removal_label (b : Label) (m : ℕ) :
    Amplitude (weightAmp (probeRemovalWeight m) (amplitude c.hbar b)) := by
  refine (weightAmp_budget (amplitude_valid c.quantum b) (measurable_probeRemovalWeight m)
    (weighted_amplitude_valid m c.quantum b) (by norm_num : (0 : ℝ) ≤ 2) (fun k => ?_)).1
  have hWeight : 0 ≤ labelWeight m k := by unfold labelWeight; positivity
  rw [abs_of_nonneg (probeRemovalWeight_nonneg m k), abs_of_nonneg hWeight]
  have hHalf : 1 + ‖k‖^(-1/2 : ℝ) ≤ 2 * (1 + ‖k‖^(-3/4 : ℝ)) := by
    rcases eq_or_ne ‖k‖ 0 with hz | hz
    · rw [hz, Real.zero_rpow (by norm_num : (-1/2 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (-3/4 : ℝ) ≠ 0)]
      norm_num
    by_cases hk : ‖k‖ ≤ 1
    · have h := Real.rpow_le_rpow_of_exponent_ge ((norm_nonneg k).lt_of_ne' hz) hk
        (by norm_num : (-3/4 : ℝ) ≤ -1/2)
      linarith only [h, Real.rpow_nonneg (norm_nonneg k) (-3/4 : ℝ)]
    · have h := Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (not_le.mp hk))
        (by norm_num : (-1/2 : ℝ) ≤ 0)
      linarith only [h, Real.rpow_nonneg (norm_nonneg k) (-3/4 : ℝ)]
  unfold probeRemovalWeight removalWeight labelWeight
  rw [mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hHalf (by positivity)

private theorem mid_scaled_generator (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, ∀ {u y : x.H.E},
      Graph (x.F.energy.power ((m+1 : ℕ) : ℝ)) (x.J.symm u) y →
      ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator u d ∧
        x.F.energy.graphBound m (x.J.symm d) (C * (|t| * Real.sqrt L) * ‖y‖) := by
  obtain ⟨A, hA, D, hD, hStone⟩ := probeRemoval_physical_stone_graph_price w a S B hx m
  let f := amplitude c.hbar z
  let C := A * normAmp (weightAmp (probeRemovalWeight (m+1)) f) +
    D * normAmp (weightAmp removalWeight f)
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hA.le (Real.sqrt_nonneg _))
    (mul_nonneg hD.le (Real.sqrt_nonneg _))
  refine ⟨C, hC, fun {L} hL t {u y} hy => ?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hScaled (j : ℕ) : Amplitude (weightAmp (probeRemovalWeight j) (t • dilate L f)) ∧
      normAmp (weightAmp (probeRemovalWeight j) (t • dilate L f)) ≤
        (|t| * Real.sqrt L) * normAmp (weightAmp (probeRemovalWeight j) f) := by
    obtain ⟨hW, hN⟩ := probeRemoval_dilated_bound hL j hf (mid_removal_label (c := c) z j)
    have he : weightAmp (probeRemovalWeight j) (t • dilate L f) =
        t • weightAmp (probeRemovalWeight j) (dilate L f) := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [he]
    refine ⟨line_valid hW _, ?_⟩
    rw [normAmp_real_smul _ hW, mul_assoc]
    exact mul_le_mul_of_nonneg_left hN (abs_nonneg _)
  have hMain := hScaled (m+1)
  have hLow := hScaled 0
  have hZero : probeRemovalWeight 0 = removalWeight := by
    funext k
    simp [probeRemovalWeight]
  rw [hZero] at hLow
  rw [hF] at hy ⊢
  obtain ⟨d, hd, v, hv, hvN⟩ :=
    hStone (line_valid (dilate_valid hL₀ hf) t) hMain.1 hLow.1 hy
  rw [x.J.apply_symm_apply] at hd
  refine ⟨d, hd, v, hv, hvN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hMain.2 hA.le)
    (mul_le_mul_of_nonneg_left hLow.2 hD.le)).trans_eq ?_
  dsimp only [C]
  ring

/-- The same constant controls both signed kicks on the original cut,
from one higher energy order than the output graph. -/
theorem mid_kick_generator (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {u y : x.H.E},
      Graph (x.F.energy.power ((m+1 : ℕ) : ℝ)) (x.J.symm u) y →
      ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator u d ∧
        x.F.energy.graphBound m (x.J.symm d) (C * L ^ (3/2 : ℝ) * ‖y‖) := by
  obtain ⟨C, hC, hGen⟩ := mid_scaled_generator w a S B hx hF z m
  refine ⟨C, hC, fun {L} hL t ht {u y} hy => ?_⟩
  have hCoeff : L * Real.sqrt L = L ^ (3/2 : ℝ) := calc
    _ = L ^ (1 : ℝ) * L ^ (1/2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hL)]; norm_num
  simpa only [ht, hCoeff] using hGen hL t hy

private theorem mid_probe_segment_price (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ s : ℝ, |s| ≤ 1 → ∀ {u y : x.H.E},
      Graph (x.F.energy.power m) (x.J.symm u) y →
      x.F.energy.graphBound m
        (x.J.symm (w.W (s • responseProbe L (amplitude c.hbar z)) u)) (C * ‖y‖) := by
  obtain ⟨A, hA, hPower⟩ := cutWeyl_powerPolynomial a S B m
  let N := normAmp (weightAmp (labelWeight (m+2)) (amplitude c.hbar z))
  refine ⟨A * (1+N)^(7*m), mul_nonneg hA (pow_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) _),
    fun {L} hL s hs {u y} hy => ?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  let g := s • responseProbe L (amplitude c.hbar z)
  obtain ⟨hg, hgW, hgN⟩ := response_scaled_label_weight (c := c) z hL₀ (s*L⁻¹) (m+2)
  change x.F.energy.graphBound m (x.J.symm (w.W g u)) _
  have he : g = (s*L⁻¹) • dilate L (amplitude c.hbar z) := smul_smul ..
  rw [← he] at hg hgW hgN
  have hLpow : L^(3/4 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3/4 : ℝ) ≤ 1)
  have hCoeff : L⁻¹ * L^(3/4 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hLpow (inv_nonneg.mpr hL₀.le)).trans_eq (inv_mul_cancel₀ hL₀.ne')
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL₀.le), max_eq_left (inv_le_one_of_one_le₀ hL),
    one_pow, one_mul, max_eq_right hL, mul_assoc] at hgN
  have hSize : normAmp (weightAmp (labelWeight (m+2)) g) ≤ N := by
    have hScale : |s| * (L⁻¹ * L^(3/4 : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hCoeff (abs_nonneg _)).trans (by simpa only [mul_one] using hs)
    have hNorm : (|s| * (L⁻¹ * L^(3/4 : ℝ))) * N ≤ N :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) hScale
    exact hgN.trans (by simpa only [mul_assoc] using hNorm)
  have hPull := congrArg x.J.symm (field_action x a S B hx w hg (x.J.symm u))
  rw [x.J.apply_symm_apply, x.J.symm_apply_apply] at hPull
  change x.J.symm (w.W g u) = a.W S B g (x.J.symm u) at hPull
  rw [hF] at hy ⊢
  rw [hPull]
  obtain ⟨v, hv, hvN⟩ := hPower hg hgW hy
  refine ⟨v, hv, hvN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have hBase : 0 ≤ 1 + normAmp (weightAmp (labelWeight (m+2)) g) :=
    add_nonneg zero_le_one (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBase (add_le_add (le_refl 1) hSize) _) hA

/-- Subtracting the identity on the marked probe gives one inverse
square root of the physical scale in the output cut energy graph. -/
theorem mid_probe_increment (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
      Graph (x.F.energy.power ((m+1 : ℕ) : ℝ)) (x.J.symm u) y →
      x.F.energy.graphBound m
        (x.J.symm (w.W (responseProbe L (amplitude c.hbar z)) u - u)) (C / Real.sqrt L * ‖y‖) := by
  obtain ⟨C, hC, hGen⟩ := mid_scaled_generator w a S B hx hF z m
  obtain ⟨A, hA, hPropagate⟩ := mid_probe_segment_price w a S B hx hF z m
  refine ⟨A*C, mul_nonneg hA hC, fun {L} hL {u y} hy => ?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  let g := responseProbe L (amplitude c.hbar z)
  have hg : Amplitude g := (response_scaled_label_weight (c := c) z hL₀ L⁻¹ 0).1
  have hCoeff : |L⁻¹| * Real.sqrt L = (Real.sqrt L)⁻¹ := calc
    _ = (Real.sqrt L * Real.sqrt L)⁻¹ * Real.sqrt L := by
      rw [Real.mul_self_sqrt hL₀.le, abs_of_nonneg (inv_nonneg.mpr hL₀.le)]
    _ = _ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hL₀).ne', mul_one]
  obtain ⟨d, hd, v, hv, hvN⟩ := hGen hL L⁻¹ hy
  rw [hCoeff, ← div_eq_mul_inv] at hvN
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  apply graphBound_of_displacementPowerCuts E hE (Nat.cast_nonneg m)
  intro n _
  let D := displacementPowerCut E m n
  let T := D.comp (unitaryOp x.J.symm)
  let F (s : ℝ) := T (w.W (s • g) u)
  let dF (s : ℝ) := T (Complex.I • w.W (s • g) d)
  have hDer (s : ℝ) : HasDerivAt F (dF s) s :=
    Cutoffs.fixedDerivative T (stoneAlong (w.physical g hg) hd s).2
  have hNorm (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖dF s‖ ≤ (A*C) / Real.sqrt L * ‖y‖ := by
    have hs' : |s| ≤ 1 := by simpa only [abs_of_nonneg hs.1] using hs.2
    obtain ⟨v', hv', hvN'⟩ := hPropagate hL s hs' hv
    change ‖D (x.J.symm (Complex.I • w.W (s • g) d))‖ ≤ _
    rw [map_smul, map_smul, norm_smul, Complex.norm_I, one_mul]
    have hCut := displacementPowerCut_norm_le E hE (Nat.cast_nonneg m) n hv'
    calc
      _ ≤ A * ‖v‖ := hCut.trans hvN'
      _ ≤ A * (C / Real.sqrt L * ‖y‖) := mul_le_mul_of_nonneg_left hvN hA
      _ = _ := by ring
  have hBound := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F) (f' := dF)
    (fun s _ => (hDer s).hasDerivWithinAt) (fun s hs => hNorm s ⟨hs.1, hs.2.le⟩)
  have hZero : w.W ((0 : ℝ) • g) u = u := by rw [fieldLine_zero w hg]
  change ‖D (x.J.symm (w.W ((1 : ℝ) • g) u)) -
    D (x.J.symm (w.W ((0 : ℝ) • g) u))‖ ≤ _ at hBound
  simpa only [one_smul, hZero, ← map_sub] using hBound

end QG.Scalar.Fields
