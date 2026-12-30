import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseProjection

/-! The enlarged physical total-energy shell pays rapid two-sided
errors at the actual shifted impulse scale. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {H : Hilbert}

private theorem shell_impulse_power_ratio {d : ℝ} (hd : 0 < d) (a b p q : ℝ) :
    (a*d^p)/(b*d^q) = (a/b)*d^(p-q) := by
  rw [Real.rpow_sub hd, div_mul_div_comm]

private theorem shell_impulse_power_price {L d δ g N K R z : ℝ}
    (hL : 1 ≤ L) (hd : 1 ≤ d) (hδ : 0 < δ) (hg : 0 < g) (hN : 0 ≤ N)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hz : 0 ≤ z)
    (hLd : L ≤ d^(1/δ)) (hRatio : z ≤ R*d^(-g)) :
    K*L^δ*z^((N+1)/g) ≤ K*R^((N+1)/g)*d^(-N) := by
  let q := (N+1)/g
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hd₀ := zero_lt_one.trans_le hd
  have hL₀ := zero_lt_one.trans_le hL
  have hLδ : L^δ ≤ d := calc
    _ ≤ (d^(1/δ))^δ := Real.rpow_le_rpow hL₀.le hLd hδ.le
    _ = d := by rw [← Real.rpow_mul hd₀.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  have hExp : -g*q = -(N+1) := by
    dsimp only [q]
    field_simp [hg.ne']
  have hD : d * d^(-(N+1)) = d^(-N) := by
    calc
      d*d^(-(N+1)) = d^(1 : ℝ)*d^(-(N+1)) := by rw [Real.rpow_one]
      _ = d^(-N) := by rw [← Real.rpow_add hd₀]; congr 1; ring
  calc
    K*L^δ*z^q ≤ K*d*(R*d^(-g))^q := mul_le_mul
      (mul_le_mul_of_nonneg_left hLδ hK) (Real.rpow_le_rpow hz hRatio hq)
      (Real.rpow_nonneg hz _) (mul_nonneg hK hd₀.le)
    _ = K*R^q*d^(-N) := by
      rw [Real.mul_rpow hR (Real.rpow_nonneg hd₀.le _), ← Real.rpow_mul hd₀.le, hExp,
        show K*d*(R^q*d^(-(N+1))) = K*R^q*(d*d^(-(N+1))) by ring, hD]

/-- A strict widening of the total energy exponent gives arbitrary inverse
powers of the shell scale for the impulse and its adjoint. -/
theorem shell_impulse_widened_total (a : Shear c) (S : Sectors H) {f : Amp} (hf : Annular f)
    {C ρ ρ' θ' δ N : ℝ} (hC : 1 ≤ C) (hρ : 0 ≤ ρ) (hGap : ρ < ρ')
    (hShiftGap : ρ' ≤ 2*θ') (hδ : 0 < δ) (hN : 0 ≤ N) :
    ∃ K ≥ (0 : ℝ), ∀ {L t d : ℝ}, 1 ≤ L → |t| ≤ 1 → 1 ≤ d → L ≤ d^(1/δ) →
      1+L*t^2 ≤ d^(1-2*θ') → ∀ (B : WhiteBasis),
      let E := (S.fock c.hbar).energy
      let U := a.W S B (dilate L ((L*t) • f))
      let D := Icc (c.mass*(d^(1-ρ)/C)) (c.mass*(C*d^(1+ρ)))
      let F := Icc (c.mass*(d^(1-ρ')/(4*C))) (c.mass*((4*C)*d^(1+ρ')))
      ∀ v : H.E, E.P D v = v → ∀ sign : Bool,
        let w := (if sign then U else U.symm) v
        ‖w - E.P F w‖ ≤ K*d^(-N)*‖v‖ := by
  let g := ρ' - ρ
  let q := (N+1)/g
  have hg : 0 < g := sub_pos.mpr hGap
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hC₀ := zero_lt_one.trans_le hC
  obtain ⟨K, hK, hShell⟩ := shifted_impulse_shell a S hf hq hδ
    (K := 1) zero_le_one (M := 1) zero_le_one
  let R := max ((1+c.mass/(4*C))/(c.mass/C)) ((1+c.mass*C)/(c.mass*(4*C)))
  have hR : 0 ≤ R := le_trans (by positivity) (le_max_left _ _)
  refine ⟨2*K*R^q, by positivity [zero_le_one.trans hK], ?_⟩
  intro L t d hL ht hd hLd hShift B E U D F v hv sign w
  have hd₀ := zero_lt_one.trans_le hd
  have hρ' : 0 ≤ ρ' := hρ.trans hGap.le
  let l := c.mass*(d^(1-ρ)/C)
  let u := c.mass*(C*d^(1+ρ))
  let l' := c.mass*(d^(1-ρ')/(4*C))
  let u' := c.mass*((4*C)*d^(1+ρ'))
  have hScale (i j : ℝ) (h : i ≤ j) : d^i ≤ d^j := Real.rpow_le_rpow_of_exponent_le hd h
  have hShiftLow : 1+L*t^2 ≤ d^(1-ρ') := hShift.trans (hScale _ _ (by linarith))
  have hShiftHigh : 1+L*t^2 ≤ d^(1+ρ) := hShiftLow.trans (hScale _ _ (by linarith))
  have hl : 0 < l := by dsimp only [l]; positivity
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hl' : 0 ≤ l' := by dsimp only [l']; positivity
  have hu' : 0 < u' := by dsimp only [u']; positivity
  have hOrd : l' ≤ u' := by
    apply mul_le_mul_of_nonneg_left _ hm.le
    calc
      d^(1-ρ')/(4*C) ≤ d^(1-ρ') := div_le_self (by positivity) (by linarith)
      _ ≤ d^(1+ρ') := hScale _ _ (by linarith)
      _ ≤ (4*C)*d^(1+ρ') := le_mul_of_one_le_left (by positivity) (by linarith)
  have hLowRatio : (1+L*t^2+l')/(1+L*t^2+l) ≤ R*d^(-g) := by
    have hNum : 1+L*t^2+l' ≤ (1+c.mass/(4*C))*d^(1-ρ') := by
      dsimp only [l']
      calc
        _ ≤ d^(1-ρ')+c.mass*(d^(1-ρ')/(4*C)) := add_le_add hShiftLow le_rfl
        _ = _ := by ring
    have hDen : l ≤ 1+L*t^2+l := le_add_of_nonneg_left (by positivity)
    calc
      _ ≤ ((1+c.mass/(4*C))*d^(1-ρ'))/l :=
        div_le_div₀ (by positivity) hNum hl hDen
      _ = ((1+c.mass/(4*C))/(c.mass/C))*d^(-g) := by
        dsimp only [l, g]
        rw [show c.mass*(d^(1-ρ)/C) = (c.mass/C)*d^(1-ρ) by ring, shell_impulse_power_ratio hd₀]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hHighRatio : (1+L*t^2+u)/(1+L*t^2+u') ≤ R*d^(-g) := by
    have hNum : 1+L*t^2+u ≤ (1+c.mass*C)*d^(1+ρ) := by
      dsimp only [u]
      calc
        _ ≤ d^(1+ρ)+c.mass*(C*d^(1+ρ)) := add_le_add hShiftHigh le_rfl
        _ = _ := by ring
    have hDen : u' ≤ 1+L*t^2+u' := le_add_of_nonneg_left (by positivity)
    calc
      _ ≤ ((1+c.mass*C)*d^(1+ρ))/u' :=
        div_le_div₀ (by positivity) hNum hu' hDen
      _ = ((1+c.mass*C)/(c.mass*(4*C)))*d^(-g) := by
        dsimp only [u', g]
        rw [← mul_assoc, shell_impulse_power_ratio hd₀]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨hFwd, hRev⟩ := hShell hL (b := t) (t := t) ht (by rw [one_mul]) B hl.le hu hl' hu'.le hv
  have hTail :
      ‖E.P (Iic l') w‖ ≤ K*L^δ*((1+L*t^2+l')/(1+L*t^2+l))^q*‖v‖ ∧
      ‖E.P (Ioi u') w‖ ≤ K*L^δ*((1+L*t^2+u)/(1+L*t^2+u'))^q*‖v‖ := by
    cases sign
    · exact hRev
    · exact hFwd
  have hPrice₁ := shell_impulse_power_price hL hd hδ hg hN (zero_le_one.trans hK) hR
    (by positivity) hLd hLowRatio
  have hPrice₂ := shell_impulse_power_price hL hd hδ hg hN (zero_le_one.trans hK) hR
    (by positivity) hLd hHighRatio
  change ‖w - E.P (Icc l' u') w‖ ≤ _
  calc
    _ ≤ ‖E.P (Iic l') w‖ + ‖E.P (Ioi u') w‖ := shell_impulse_total_cut_error E l' u' hOrd w
    _ ≤ (K*R^q*d^(-N)*‖v‖) + (K*R^q*d^(-N)*‖v‖) :=
      add_le_add (hTail.1.trans (mul_le_mul_of_nonneg_right hPrice₁ (norm_nonneg _)))
        (hTail.2.trans (mul_le_mul_of_nonneg_right hPrice₂ (norm_nonneg _)))
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
