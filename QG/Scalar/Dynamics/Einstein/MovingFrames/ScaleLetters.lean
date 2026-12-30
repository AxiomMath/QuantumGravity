import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingTaylor
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingProbe

/-! The incident and literal Weyl letter estimates in normalized scale graphs. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Dynamics.Einstein (cutEntry)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

/-- The ordinary spectral band supplies every normalized incident graph. -/
theorem ScaleColumn.band (x : Realized c) (s : ResponseScale) (v : ℕ → x.H.E)
    (hv : ∀ᶠ n in atTop, ∀ᵐ r ∂x.F.energy.law (v n), r ≤ 2 * s.R n) :
    ScaleColumn x.F.energy s (fun n => ‖v n‖) v := by
  refine ⟨.of_forall (fun _ => norm_nonneg _), fun m ε hε => ?_⟩
  refine ⟨(3 : ℝ)^m, by positivity, ?_⟩
  filter_upwards [hv, s.range] with n hv hRange j hj
  have hR : 0 ≤ s.R n := zero_le_one.trans hRange.1
  have hL : 1 ≤ s.L n := hRange.1.trans hRange.2
  have hBound : x.F.energy.graphBound j (v n) ((s.R n ^ j * (3 : ℝ)^m) * ‖v n‖) := by
    refine graphOfDomination (powerMeas j) bbOne.1 (graphOne x.F.energy (v n))
      (mul_nonneg (pow_nonneg hR _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)) ?_
    filter_upwards [hv, positiveAE (freeOrbit x.F c.quantum).positive (v n)] with r hr hr₀
    have hr₁ : 0 ≤ 1 + r := by positivity
    simp only [powerSymbol, Real.rpow_natCast, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hr₁ _), Pi.one_apply, norm_one, mul_one]
    calc
      _ ≤ (3 * s.R n)^j := pow_le_pow_left₀ hr₁ (by linarith only [hr, hRange.1]) j
      _ = s.R n ^ j * (3 : ℝ)^j := by rw [mul_pow, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj)
        (pow_nonneg hR _)
  refine bound_enlarge hBound ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL hε.le)) (norm_nonneg _))
    (pow_nonneg hR _)

private theorem scaleColumn_comoving {s : ResponseScale} {p : ℕ → ℝ}
    {u : ℕ → x.H.E} (h : ScaleColumn x.F.energy s p u) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      ComovingGraph x (s.L n) (s.R n) m (C * s.L n ^ ε * p n) (cutEntry x (s.L n) (u n)) := by
  obtain ⟨C, hC, hB⟩ := h.2 m ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [h.1, hB, s.large.eventually_ge_atTop 0] with n hp hB hL
  refine ⟨by positivity, fun j hj => ?_⟩
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact hB j hj

variable (w : Field x) {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (z : Label)
    {s : ResponseScale} {p : ℕ → ℝ} {u : ℕ → x.H.E}

include hx hF in
/-- The literal probe increment contributes the probe price to the
original column price, on every normalized graph. -/
theorem ScaleColumn.probe (h : ScaleColumn x.F.energy s p u) :
    ScaleColumn x.F.energy s (s.probe * p) (fun n =>
      (pullOp (cutEntry x (s.L n)) (unitaryOp (w.W (responseProbe (s.L n) (amplitude c.hbar z)))) - 1)
        (u n)) := by
  refine ⟨?_, fun m ε hε => ?_⟩
  · filter_upwards [s.probe_bounds, h.1] with n hn hp
    exact mul_nonneg hn.1 hp
  obtain ⟨D, hD, hProbe⟩ := response_comoving_probe_difference w hx hF z m
  obtain ⟨C, hC, hIn⟩ := scaleColumn_comoving h (m+1) hε
  refine ⟨D*C, mul_nonneg (zero_le_one.trans hD) hC, ?_⟩
  filter_upwards [s.large.eventually hProbe, s.range, hIn] with n hAt hRange hn j hj
  let V := cutEntry x (s.L n)
  let W := w.W (responseProbe (s.L n) (amplitude c.hbar z))
  have hOut := (hAt hRange.1 hRange.2 hn).2 j hj
  have hEq : V.symm (W (V (u n)) - V (u n)) =
      (pullOp V (unitaryOp W) - 1) (u n) := by
    change V.symm (W (V (u n)) - V (u n)) = V.symm (W (V (u n))) - u n
    rw [map_sub, V.symm_apply_apply]
  change x.F.energy.graphBound j (V.symm (W (V (u n)) - V (u n)))
    (s.R n ^ j * (D * s.probe n * (C * s.L n ^ ε * p n))) at hOut
  rw [hEq] at hOut
  change x.F.energy.graphBound j ((pullOp V (unitaryOp W) - 1) (u n))
    (s.R n ^ j * (D * C * s.L n ^ ε * (s.probe n * p n)))
  convert hOut using 1; ring

include hx hF in
/-- Every normalized graph uses the same physical generator column.
The zero-order graph selects that column and uniqueness identifies
the outputs at all higher orders. -/
theorem ScaleColumn.kick (h : ScaleColumn x.F.energy s p u) :
    ∃ d : ℕ → x.H.E, ScaleColumn x.F.energy s (s.kick * p) d ∧
      ∀ᶠ n in atTop, let V := cutEntry x (s.L n)
      Graph (w.Φ (s.L n • dilate (s.L n) (amplitude c.hbar z))).operator (V (u n)) (V (d n)) := by
  let G (n : ℕ) (d : x.H.E) :=
    let V := cutEntry x (s.L n)
    Graph (w.Φ (s.L n • dilate (s.L n) (amplitude c.hbar z))).operator (V (u n)) (V d)
  have hAt (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∃ d : x.H.E, G n d ∧
        ∀ j : ℕ, j ≤ m →
          x.F.energy.graphBound j d (s.R n ^ j * (C * s.L n ^ ε * (s.kick n * p n))) := by
    obtain ⟨D, hD, hKick⟩ := response_comoving_taylor w hx hF z m
    obtain ⟨C, hC, hIn⟩ := scaleColumn_comoving h (m+2) hε
    refine ⟨D*C, mul_nonneg hD hC, ?_⟩
    filter_upwards [s.large.eventually hKick, s.range, hIn] with n hGen hRange hn
    have hL : 0 ≤ s.L n := zero_le_one.trans (hRange.1.trans hRange.2)
    obtain ⟨d, hd, hBound, _⟩ := hGen (s.L n) (abs_of_nonneg hL) hRange.1 hRange.2 hn
    let V := cutEntry x (s.L n)
    refine ⟨V.symm d, ?_, fun j hj => ?_⟩
    · change Graph (w.Φ (s.L n • dilate (s.L n) (amplitude c.hbar z))).operator
        (V (u n)) (V (V.symm d))
      rw [V.apply_symm_apply]
      exact hd
    · have hOut := hBound.2 j hj
      change x.F.energy.graphBound j (V.symm d)
        (s.R n ^ j * (D * s.kick n * (C * s.L n ^ ε * p n))) at hOut
      convert hOut using 1; ring
  classical
  let d (n : ℕ) := if hExists : ∃ v, G n v then hExists.choose else 0
  obtain ⟨_, _, hDom⟩ := hAt 0 1 zero_lt_one
  have hGraph : ∀ᶠ n in atTop, G n (d n) := by
    filter_upwards [hDom] with n hn
    obtain ⟨v, hv, _⟩ := hn
    have hExists : ∃ v, G n v := ⟨v, hv⟩
    simpa only [d, dite_eq_left hExists] using hExists.choose_spec
  refine ⟨d, ⟨?_, fun m ε hε => ?_⟩, hGraph⟩
  · filter_upwards [s.kick_nonneg, h.1] with n hn hp
    exact mul_nonneg hn hp
  obtain ⟨C, hC, hAt⟩ := hAt m ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hAt, hGraph] with n hn hd j hj
  obtain ⟨v, hv, hBound⟩ := hn
  have he : v = d n := (cutEntry x (s.L n)).injective (graphUnique hv hd)
  simpa only [he, Pi.mul_apply] using hBound j hj

end QG.Scalar.Fields
