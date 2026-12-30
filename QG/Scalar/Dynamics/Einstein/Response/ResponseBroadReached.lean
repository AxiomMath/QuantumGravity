import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingPrice
import QG.Scalar.Dynamics.Einstein.MarkedWords.Transport
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListBroad

/-! Approximating the reached vectors on a subpower incident energy band. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

set_option autoImplicit false

/-- Broad comparison on the cut transports a subpower incident band to a
first-energy controlled approximation of the physical reached vector. -/
theorem response_broad_reached {c : Constants} {x : Realized c} (w : Field x)
    {L R b : ℕ → ℝ} {d : History} {y : ℕ → Amp} {V : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (hJ : ComovingPrice x x.J.symm)
    (hR : subpower atTop L R 0) (hR₁ : ∀ᶠ n in atTop, 1 ≤ R n)
    (h : QG.Scalar.Dynamics.Radiation.BroadComparison x L
      (fun n => cutRun w (L n) (scaled (b n) d) (y n)) V) :
    ∀ᶠ n in atTop, ∀ v : x.H.E, (∀ᵐ q ∂x.F.energy.law v, q ≤ R n) →
      ∃ u, x.F.energy.graphBound 1 u ((L n)^(1/4 : ℝ) * ‖v‖) ∧
        ‖run w (L n) (scaled (b n) d) (x.F.scaling (L n) v) - cutFrame w (L n) (y n) u‖ ≤
          (L n)^(-3/4 : ℝ) * ‖v‖ := by
  let entry (n : ℕ) (v : x.H.E) :=
    (x.F.scaling (L n)).symm (x.J.symm (x.F.scaling (L n) v))
  have hEntry (m : ℕ) : ∀ᶠ n in atTop, ∀ v : x.H.E,
      (∀ᵐ q ∂x.F.energy.law v, q ≤ R n) →
      x.F.energy.graphBound m (entry n v) ((L n)^(1/16 : ℝ) * ‖v‖) := by
    obtain ⟨k, _, C, hC, hPrice⟩ := hJ m
    let δ := (1/32 : ℝ) / ((m : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδm : δ * (m : ℝ) ≤ 1/32 := calc
      _ ≤ δ * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
    have hδ₁ : δ ≤ 1/32 :=
      div_le_self (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg m))
    have hGrow := Tendsto.eventually_ge_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).comp hL) (max 2 (C * (2 : ℝ)^m))
    filter_upwards [hL.eventually_ge_atTop 1, hR₁, hR δ hδ, hGrow]
      with n hn hr hSmall hLarge
    intro v hv
    have hL₀ := zero_le_one.trans hn
    have hLpos := zero_lt_one.trans_le hn
    have hr₀ := zero_le_one.trans hr
    have hRδ : R n ≤ (L n)^δ :=
      (le_abs_self _).trans (by simpa only [zero_add] using hSmall)
    have hBand : 1 + R n ≤ 2 * (L n)^δ := by
      linarith only [hRδ, Real.one_le_rpow hn hδ.le]
    have hRange : 1 + R n ≤ L n := calc
      _ ≤ 2 * (L n)^δ := hBand
      _ ≤ (L n)^(1/32 : ℝ) * (L n)^δ :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hLarge) (Real.rpow_nonneg hL₀ _)
      _ = (L n)^(1/32 + δ : ℝ) := (Real.rpow_add hLpos _ _).symm
      _ ≤ L n := Real.rpow_le_self_of_one_le hn (by linarith only [hδ₁])
    have hInput (j : ℕ) (_ : j ≤ k) : x.F.energy.graphBound j v ((1 + R n)^j * ‖v‖) := by
      simpa only [Real.rpow_natCast] using positivePower_of_upper_support x.F.energy
        (freeOrbit x.F c.quantum).positive (Nat.cast_nonneg j) hr₀ hv
    have hGraph := hPrice (le_add_of_nonneg_right hr₀) hRange (norm_nonneg v) hInput
    apply bound_enlarge hGraph
    have hLoss : C * (1 + R n)^m ≤ (L n)^(1/16 : ℝ) := calc
      _ ≤ C * (2 * (L n)^δ)^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBand m)
          (zero_le_one.trans hC)
      _ = (C * (2 : ℝ)^m) * (L n)^(δ * (m : ℝ)) := by
        rw [mul_pow, mul_assoc, Real.rpow_mul hL₀, Real.rpow_natCast]
      _ ≤ (L n)^(1/32 : ℝ) * (L n)^(1/32 : ℝ) :=
        mul_le_mul ((le_max_right _ _).trans hLarge) (Real.rpow_le_rpow_of_exponent_le hn hδm)
          (Real.rpow_nonneg hL₀ _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hLpos]; norm_num
    rw [← mul_assoc, mul_comm ((1 + R n)^m) C]
    exact mul_le_mul_of_nonneg_right hLoss (norm_nonneg v)
  obtain ⟨j, _, hGraph⟩ := h.graph 1 le_rfl (1/16) (by norm_num)
  obtain ⟨k, _, hPrice⟩ := h.price (1/16) (by norm_num)
  filter_upwards [hL.eventually_ge_atTop 1, hEntry j, hEntry k, hGraph, hPrice]
    with n hn hj hk hGraph hPrice
  intro v hv
  let a := entry n v
  let u := V n a
  let D := (L n)^(1/16 : ℝ) * ‖v‖
  have hLpos := zero_lt_one.trans_le hn
  have hRange : 1 ≤ (L n)^(41/100 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have hNorm : ‖a‖ ≤ D := by
    dsimp only [a, entry, D]
    simp only [LinearIsometryEquiv.norm_map]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hn (by norm_num))
  have hInputGraph : x.F.energy.graphBound j a (D * (1 : ℝ)^j) := by
    simpa only [one_pow, mul_one] using hj v hv
  have hInputPrice : x.F.energy.graphBound k a (D * (1 : ℝ)^k) := by
    simpa only [one_pow, mul_one] using hk v hv
  refine ⟨u, ?_, ?_⟩
  · have hu := hGraph le_rfl hRange hNorm hInputGraph
    have hBound : x.F.energy.graphBound (1 : ℕ) u ((L n)^(1/4 : ℝ) * ‖v‖) := by
      apply bound_enlarge hu
      rw [one_pow, mul_one]
      dsimp only [D]
      rw [← mul_assoc, ← Real.rpow_add hLpos]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
        (norm_nonneg v)
    simpa only [Nat.cast_one] using hBound
  · have hClose := hPrice le_rfl hRange hNorm hInputPrice
    calc
      _ = ‖cutRun w (L n) (scaled (b n) d) (y n) a - u‖ := by
        rw [← (cutFrame w (L n) (y n)).norm_map (_ - u), map_sub]
        simp only [cutRun, cutEntry, LinearIsometryEquiv.trans_apply,
          LinearIsometryEquiv.apply_symm_apply, a, entry]
      _ ≤ (L n)^(-93/100 + 1/16 : ℝ) * (1 : ℝ)^(3/2 : ℝ) * D := hClose
      _ ≤ _ := by
        rw [Real.one_rpow, mul_one]
        dsimp only [D]
        rw [← mul_assoc, ← Real.rpow_add hLpos]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
          (norm_nonneg v)

end QG.Scalar.Fields
