import QG.Scalar.Fields.Probes.Moments.Response
import QG.Scalar.Fields.Returns.Laws.ChargeGraph

/-! Order-zero high-energy estimates for the exact physical response word. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem pullOp_apply (J : Unitary x.H x.H) (U : Op x.H) (v : x.H.E) :
    pullOp J U v = J.symm (U (J v)) := rfl

/-- The physical mark product is isometric, including after the exact
comoving conjugation, for every ordering and every signed history. -/
theorem responseWord_norm (w : Field x) (s : TestsAtMarks) (L b : ℝ) (v : x.H.E) :
    ‖quantumResponse w s L b v‖ = ‖v‖ := by
  have hWord (u : x.H.E) :
      ‖(s.map fun a => macroscopic w L (scaled b a.1) (amplitude c.hbar a.2)).prod u‖ = ‖u‖ := by
    induction s with
    | nil => simp
    | cons a s ih =>
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      change ‖pullOp (run w L (scaled b a.1)) (unitaryOp (w.W
        (responseProbe L (amplitude c.hbar a.2)))) _‖ = _
      rw [pullOp_apply, LinearIsometryEquiv.norm_map]
      change ‖w.W _ (run w L _ _)‖ = ‖u‖
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ih]
  unfold quantumResponse comoving
  rw [pullOp_apply, LinearIsometryEquiv.norm_map, hWord, LinearIsometryEquiv.norm_map]

theorem response_highBand_norm (A : Spectrum x.H) {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p)
    {v z : x.H.E} (hE : ∀ᵐ e ∂A.law v, L ≤ e) (hz : Graph (A.power p) v z) :
    ‖v‖ ≤ L ^ (-p) * ‖z‖ := by
  obtain ⟨u, hu, hun⟩ := graphOfDomination bbOne.1 (powerMeas p) hz
    (Real.rpow_nonneg hL.le _) (hE.mono fun e he => by
    have h : L ^ p ≤ (1 + e) ^ p := Real.rpow_le_rpow hL.le (by linarith) hp
    have he' : 0 ≤ (1 + e) ^ p := Real.rpow_nonneg (by linarith) _
    simp only [Pi.one_apply, norm_one, powerSymbol, Complex.norm_real, Real.norm_of_nonneg he']
    calc
      1 = L ^ (-p) * L ^ p := by rw [← Real.rpow_add hL, neg_add_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hL.le _))
  rwa [graphUnique hu (graphOne A v)] at hun

/-- At `|b| ≥ 1/L` the exact even response quotient on incident
comoving energies `e ≥ L` costs `2 L^(2-p)` from order `p` to order zero.
The estimate uses the physical values at both strengths and at zero. -/
theorem response_highBand_even (w : Field x) (s : TestsAtMarks) {L b p : ℝ}
    (hL : 1 ≤ L) (hb : 1 / L ≤ |b|) (hp : 0 ≤ p) {v z : x.H.E}
    (hE : ∀ᵐ e ∂x.F.energy.law v, L ≤ e)
    (hz : Graph (x.F.energy.power p) v z) :
    ‖(2 * b ^ 2)⁻¹ •
      (quantumResponse w s L b v + quantumResponse w s L (-b) v -
        (2 : ℝ) • quantumResponse w s L 0 v)‖ ≤
      2 * L ^ (2 - p) * ‖z‖ := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hAbs : 0 < |b| := (div_pos zero_lt_one hL').trans_le hb
  have hNorm : ‖v‖ ≤ L ^ (-p) * ‖z‖ := response_highBand_norm _ hL' hp hE hz
  have hInv : (b ^ 2)⁻¹ ≤ L ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / L) hb 2
    rw [one_div, inv_pow, sq_abs] at h
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (sq_pos_of_pos hL')) h
  have hDiv : (2 * b ^ 2)⁻¹ ≤ L ^ 2 / 2 := by
    rw [mul_inv, ← div_eq_inv_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hInv (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * b ^ 2)⁻¹)]
  calc
    _ ≤ (2 * b ^ 2)⁻¹ * (4 * ‖v‖) := by
      gcongr
      refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
      simp only [responseWord_norm, norm_smul, Real.norm_ofNat]
      ring_nf
      rfl
    _ ≤ (L ^ 2 / 2) * (4 * (L ^ (-p) * ‖z‖)) := by
      gcongr
    _ = 2 * L ^ (2 - p) * ‖z‖ := by
      rw [sub_eq_add_neg, Real.rpow_add hL', Real.rpow_two]
      ring

end QG.Scalar.Fields
