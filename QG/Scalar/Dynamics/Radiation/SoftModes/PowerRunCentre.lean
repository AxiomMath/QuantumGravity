import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCentre
import QG.Scalar.Dynamics.Radiation.Counting.PulseJetSamples
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetPowerRun

/-! Uniform bounds at all orders for a laboratory centre in a growing
annulus when the strength decays by a fixed positive power. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

set_option autoImplicit false

private theorem powerCentre_region_price (c : Constants) (p i : ℕ) (F : ℝ) :
    subpower atTop id (fun l => (1+c.hbar)*(1+pulseWidth l^p)^(i+1)*F) 0 := by
  have h := freePrice_add (radialSubpower_const 1) (pulseWidth_pow p)
  have h' : ∀ᶠ l : ℝ in atTop, 0 ≤ 1+pulseWidth l^p := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with l hl
    positivity [pulseWidth_one hl]
  have hk := radialSubpower_rpow (Nat.cast_nonneg (i+1)) h h'
  simp only [Real.rpow_natCast] at hk
  exact radialSubpower_mul (radialSubpower_mul (radialSubpower_const _) hk)
    (radialSubpower_const _)

theorem powerCentre_exponent {d : ℕ} (hd : 64 ≤ d) :
    0 < (8:ℝ)/d ∧ (8:ℝ)/d ≤ 1/8 := by
  have h : (64:ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith : 0 < (d:ℝ))]
    linarith

theorem powerCentre_strength {d : ℕ} {L b : ℝ} (hL : 1 ≤ L)
    (hb : |b| ≤ L^(-(16:ℝ)/d)) : |b| ≤ L^(-(8/(d:ℝ))) := by
  refine hb.trans (Real.rpow_le_rpow_of_exponent_le hL ?_)
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

set_option maxHeartbeats 900000 in
/-- The common tail starts at the first norm's threshold. All other
orders are bounded uniformly there by using monotonicity of the window
up to that order's own threshold. -/
theorem powerCentre_region (c : Constants) (p d : ℕ) (hd : 64 ≤ d) {F : ℝ} (hF : 1 ≤ F) :
    ∃ M : ℕ → ℝ, (∀ i, 1 ≤ M i) ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {b : ℝ}, |b| ≤ L^(-(16:ℝ)/d) → ∀ {X : Amp}, Amplitude X →
        (∀ k ∉ pulseRegion L p, X k = 0) → normAmp X ≤ F*L*|b| →
        MovingPowerCentre c L M (8/(d:ℝ)) (pulseEnergy c L X) ∧
          dilate L⁻¹ X = L • toAmp c (pulseEnergy c L X) := by
  let A (i : ℕ) (l : ℝ) := (1+c.hbar)*(1+pulseWidth l^p)^(i+1)*F
  have hBound (i : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, |b| ≤ L^(-(16:ℝ)/d) →
      A i L * |b| ≤ L^(-(8/(d:ℝ))) := by
    filter_upwards [pulse_subpower_power d (by omega) (powerCentre_region_price c p i F)]
      with L hL
    intro b hb
    rw [← neg_div]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans (hL hb)
  choose T hT using fun i => eventually_atTop.mp (hBound i)
  let M i := max 1 (A i (max 1 (T i)))
  refine ⟨M,fun _ => le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hBound 1] with L hL h₁
  intro b hb X hX hs hn
  have hl := zero_lt_one.trans_le hL
  have hw := pulseWidth_one hL
  have hh := c.quantum
  have hδ := (powerCentre_exponent hd).1
  have hOne := Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr hδ.le)
  obtain ⟨hy,ha,he,hN⟩ := idealCentre_energy c p hL hX hs
  have hP (i : ℕ) : xNorm i (pulseEnergy c L X) ≤ A i L * |b| := by
    refine (hN i).trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_)
    dsimp only [A]
    field_simp
  refine ⟨⟨hy,ha,?_,(hP 1).trans (h₁ hb)⟩,he.symm⟩
  intro i
  apply (hP i).trans
  by_cases ht : T i ≤ L
  · exact ((hT i L ht hb).trans hOne).trans (le_max_left _ _)
  have hL' := le_trans (le_of_not_ge ht) (le_max_right 1 (T i))
  have hw' : pulseWidth L ≤ pulseWidth (max 1 (T i)) := by
    unfold pulseWidth
    gcongr
  have hA : 0 ≤ A i L := by unfold A; positivity
  refine (mul_le_of_le_one_right hA ((powerCentre_strength hL hb).trans hOne)).trans ?_
  apply le_max_of_le_right
  dsimp only [A]
  gcongr

end QG.Scalar.Dynamics.Radiation
