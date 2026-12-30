import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingTailSymbol
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm

/-! Transport between the clipped laboratory weight and the full scaled
free-energy graph. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private movingTail_symbol from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingTailSymbol
open private pulseWick_clipped_borel from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

/-- The clipped moment up to `L^(-0.096)` and the full laboratory `2*m`
graph bound give the `m` graph with the scaled symbol on the same vector. -/
theorem idealColourFinite_moving_unclip_graph (E : Spectrum H) (hE : E.nonnegative)
    (m : ℕ) {L R A B : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) (hRange : R ≤ L^(901/1000 : ℝ))
    (hA : 1 ≤ A) (hB : 0 ≤ B) {v : H.E} (hv : ‖v‖ ≤ B)
    (hFull : E.graphBound (2*m : ℕ) v (A*B))
    (hClip : ‖E.bounded (wickVertexDyadic_homogeneousCut ((2000*m : ℕ) : ℝ)
      ((L^(-96/1000 : ℝ))^(2000*m))) v‖ ≤ A*B*(R/L)^(2000*m)) :
    ∃ z, Graph (E.mult fun e => powerSymbol (m : ℝ) (L*e)) v z ∧
      ‖z‖ ≤ (2 * (2 : ℝ)^m + 1) * A * B * R^m := by
  let q : ℕ := 2000*m
  let d := L^(-96/1000 : ℝ)
  let a := (2*R)^m
  let b := a * (L/R)^q
  let g := wickVertexDyadic_homogeneousCut (q : ℝ) (d^q)
  let W := E.bounded g
  let f : ℝ → ℂ := (a : ℂ) • 1 + (b : ℂ) • g + powerSymbol (2*m : ℕ)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hg : IsBoundedBorel g := pulseWick_clipped_borel q (pow_nonneg (Real.rpow_nonneg hL₀.le _) _)
  have hm₁ : Measurable ((a : ℂ) • (1 : ℝ → ℂ)) := bbOne.1.const_smul _
  have hm₂ : Measurable ((b : ℂ) • g) := hg.1.const_smul _
  have hm₃ : Measurable (powerSymbol (2*m : ℕ)) := powerMeas _
  have hf : Measurable f := (hm₁.add hm₂).add hm₃
  obtain ⟨w, hw, hwN⟩ := hFull
  have hGraph : Graph (E.mult f) v ((a : ℂ) • v + (b : ℂ) • W v + w) :=
    graphAdd (hm₁.add hm₂) hm₃
      (graphAdd hm₁ hm₂ (graphSmul bbOne.1 (graphOne E v) (a : ℂ))
        (graphSmul hg.1 (graphBounded E hg v) (b : ℂ))) hw
  have hs : Measurable (fun e : ℝ => powerSymbol (m : ℝ) (L*e)) := (powerMeas _).comp (by fun_prop)
  obtain ⟨z, hz, hzN⟩ := graphOfDomination hs hf hGraph zero_le_one (by
    filter_upwards [positiveAE hE v] with e he
    let k := min (e^q) (d^q)
    have hk : 0 ≤ k := le_min (pow_nonneg he _) (pow_nonneg (Real.rpow_nonneg hL₀.le _) _)
    have hgVal : g e = (k : ℂ) := by
      simp only [g, k, wickVertexDyadic_homogeneousCut, Real.rpow_natCast, abs_of_nonneg he]
    have hfVal : f e = ((a + b*k + (1+e)^(2*m) : ℝ) : ℂ) := by
      simp only [f, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        hgVal, powerSymbol, Real.rpow_natCast, Complex.ofReal_add, Complex.ofReal_mul]
    rw [powerSymbol, Real.rpow_natCast, hfVal, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1+L*e)^m),
      Real.norm_of_nonneg (by positivity : 0 ≤ a+b*k+(1+e)^(2*m)), one_mul]
    exact movingTail_symbol m hL hR hRange he)
  refine ⟨z, hz, ?_⟩
  have hInv : (L/R)^q * (R/L)^q = 1 := by
    rw [← mul_pow, show L/R * (R/L) = 1 by field_simp, one_pow]
  have hPriceClip : b * ‖W v‖ ≤ a*A*B := by
    calc
      _ ≤ b * (A*B*(R/L)^q) := mul_le_mul_of_nonneg_left hClip hb
      _ = a*A*B * ((L/R)^q * (R/L)^q) := by dsimp only [b]; ring
      _ = _ := by rw [hInv, mul_one]
  have hPriceNorm : a * ‖v‖ ≤ a*A*B :=
    (mul_le_mul_of_nonneg_left (hv.trans (le_mul_of_one_le_left hB hA)) ha).trans_eq (mul_assoc _ _ _).symm
  calc
    _ ≤ ‖(a : ℂ) • v + (b : ℂ) • W v + w‖ := by simpa only [one_mul] using hzN
    _ ≤ a * ‖v‖ + b * ‖W v‖ + ‖w‖ := by
      have h := (norm_add_le ((a : ℂ) • v + (b : ℂ) • W v) w).trans
        (add_le_add_left (norm_add_le ((a : ℂ) • v) ((b : ℂ) • W v)) ‖w‖)
      simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using h
    _ ≤ a*A*B + a*A*B + A*B := add_le_add (add_le_add hPriceNorm hPriceClip) hwN
    _ ≤ _ := by
      rw [show a = (2 : ℝ)^m * R^m from mul_pow _ _ _]
      nlinarith only [le_mul_of_one_le_right (mul_nonneg hA₀ hB) (one_le_pow₀ (n := m) hR)]

/-- Full scaled free-energy graph on the very same column, realized on
the Fock calibration `L*c.hbar`. -/
theorem idealColourFinite_moving_unclip_scaled_graph (S : Sectors H) (c : Constants)
    (m : ℕ) {L R A B : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) (hRange : R ≤ L^(901/1000 : ℝ))
    (hA : 1 ≤ A) (hB : 0 ≤ B) {v : H.E} (hv : ‖v‖ ≤ B)
    (hFull : (S.fock c.hbar).energy.graphBound (2*m : ℕ) v (A*B))
    (hClip : ‖(S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut ((2000*m : ℕ) : ℝ)
      ((L^(-96/1000 : ℝ))^(2000*m))) v‖ ≤ A*B*(R/L)^(2000*m)) :
    (S.fock (L*c.hbar)).energy.graphBound (m : ℝ) v ((2 * (2 : ℝ)^m + 1) * A * B * R^m) := by
  obtain ⟨z, hz, hzN⟩ := idealColourFinite_moving_unclip_graph (S.fock c.hbar).energy
    (S.energyScale c.quantum).nonnegative m hL hR hRange hA hB hv hFull hClip
  exact ⟨z, (pulse_scaled_energy_graph S c L m v z).mpr hz, hzN⟩

/-- A scaled shifted graph controls every nonnegative clip of the
unshifted laboratory moment of the same order. -/
theorem idealColourFinite_moving_clip_input (E : Spectrum H) (hE : E.nonnegative)
    (q : ℕ) {L d B R : ℝ} (hL : 0 < L) (hd : 0 ≤ d) {v z : H.E}
    (hz : Graph (E.mult fun e => powerSymbol (q : ℝ) (L*e)) v z) (hzN : ‖z‖ ≤ B*R^q) :
    ‖E.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q)) v‖ ≤ B*(R/L)^q := by
  let g := wickVertexDyadic_homogeneousCut (q : ℝ) (d^q)
  have hg : IsBoundedBorel g := pulseWick_clipped_borel q (pow_nonneg hd _)
  have hs : Measurable (fun e : ℝ => powerSymbol (q : ℝ) (L*e)) := (powerMeas _).comp (by fun_prop)
  have hInv : 0 ≤ (L⁻¹)^q := by positivity
  obtain ⟨w, hw, hwN⟩ := graphOfDomination hg.1 hs hz hInv (by
    filter_upwards [positiveAE hE v] with e he
    rw [show g e = ((min (e^q) (d^q) : ℝ) : ℂ) by
      simp only [g, wickVertexDyadic_homogeneousCut, Real.rpow_natCast, abs_of_nonneg he]]
    rw [powerSymbol, Real.rpow_natCast, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_min (pow_nonneg he _) (pow_nonneg hd _)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (1+L*e)^q), ← mul_pow]
    have hDom : e ≤ L⁻¹ * (1+L*e) := by
      rw [le_inv_mul_iff₀ hL]
      linarith
    exact (min_le_left _ _).trans (pow_le_pow_left₀ he hDom _))
  rw [graphUnique hw (graphBounded E hg v)] at hwN
  calc
    _ ≤ (L⁻¹)^q * ‖z‖ := hwN
    _ ≤ (L⁻¹)^q * (B*R^q) := mul_le_mul_of_nonneg_left hzN hInv
    _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring

/-- Input readback of the clipped moment from the `L*c.hbar` free-energy graph. -/
theorem idealColourFinite_moving_clip_scaled_input (S : Sectors H) (c : Constants)
    (q : ℕ) {L d B R : ℝ} (hL : 0 < L) (hd : 0 ≤ d) {v : H.E}
    (hv : (S.fock (L*c.hbar)).energy.graphBound (q : ℝ) v (B*R^q)) :
    ‖(S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q)) v‖ ≤ B*(R/L)^q := by
  obtain ⟨z, hz, hzN⟩ := hv
  exact idealColourFinite_moving_clip_input (S.fock c.hbar).energy
    (S.energyScale c.quantum).nonnegative q hL hd ((pulse_scaled_energy_graph S c L q v z).mp hz) hzN

end QG.Scalar.Dynamics.Radiation
