import QG.Scalar.Fields.Flight.Grazing.FlightFrameSplit

/-! Recovery of the Hessian at the carrier scale from the projected
generator. The split radius is chosen before the packet and its scale. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem flight_frame_recover (c : Constants) {C M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0:ℝ), ∀ᶠ l : ℝ in atTop,
    ∀ {T : Amp → Amp},
    (∀ f, X 2 f → X 2 (T f) ∧ xNorm 2 (T f) ≤ C * xNorm 2 f) →
    (∀ v w, X 2 v → X 2 w → (pairAmp (T v) w).re = (pairAmp (T w) v).re) →
    ∀ {a u v w z : Amp}, X 2 a → Amplitude u → Amplitude v → Amplitude w → Amplitude z →
    Amplitude (toEnergy c u) → Amplitude (vectorField w) →
    toEnergy c v =ᵐ[volume] vectorField z →
    (∀ k : Space3, ‖k‖ < l^2/4 → a k = 0 ∧ z k = 0) →
    normAmp a ≤ M*l → normAmp (T a - w) ≤ (η/4)*l →
    normAmp (toEnergy c u - vectorField w) ≤ M → normAmp (u - v) ≤ ε*l^2 →
      normAmp (T a - z) ≤ η*l := by
  let d := min (1/2) (η/(128*C*M))
  have hC₀ := zero_lt_one.trans_le hC
  have hM₀ := zero_lt_one.trans_le hM
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd' : d ≤ 1/2 := min_le_left ..
  have hd₁ : d ≤ 1 := hd'.trans (by norm_num)
  have hD : d * (128*C*M) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hh : 0 < Real.sqrt c.hbar := Real.sqrt_pos.mpr c.quantum
  let ε := η*d/(4*Real.sqrt c.hbar)
  refine ⟨ε,by dsimp only [ε]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1/d),eventually_ge_atTop (4*M/η)] with l hr hM'
  have hl : 0 < l := (by positivity : 0 < 1/d).trans_le hr
  have hR : 1 ≤ d*l := by rw [mul_comm]; exact (div_le_iff₀ hd).mp hr
  have hr₀ := zero_lt_one.trans_le hR
  have hR' : (d*l)^2 ≤ l^2/4 := by
    refine (pow_le_pow_left₀ hr₀.le (mul_le_mul_of_nonneg_right hd' hl.le) 2).trans_eq ?_
    ring
  have hSmall : C * ((1+((d*l)^2)^2)/(l^2/4)^2) * (M*l) ≤ (η/4)*l := by
    have hPow : 1 ≤ ((d*l)^2)^2 := one_le_pow₀ (one_le_pow₀ hR)
    calc
      _ ≤ C * ((2*((d*l)^2)^2)/(l^2/4)^2) * (M*l) := by
        gcongr
        linarith only [hPow]
      _ = d^4 * (128*C*M)/4*l := by field_simp; ring
      _ ≤ d * (128*C*M)/4*l := by
        gcongr
        exact pow_le_of_le_one hd.le hd₁ (by decide)
      _ ≤ _ := by gcongr
  intro T hT hs a u v w z ha hu hv hw hz he hf hEq hBand hA hB hE hV
  refine (flight_frame_split c hC₀.le hr₀ hR' hT hs ha hu hv hw hz he hf hEq hBand).trans ?_
  have hLow := (mul_le_mul_of_nonneg_left hA
    (by positivity : 0 ≤ C*((1+((d*l)^2)^2)/(l^2/4)^2))).trans hSmall
  have hRate : normAmp (toEnergy c u - vectorField w)/(d*l)^2 ≤ (η/4)*l := by
    refine (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hR)).trans (hE.trans ?_)
    linarith only [(div_le_iff₀ hη).mp hM']
  have hV' : Real.sqrt c.hbar/(d*l) * normAmp (u-v) ≤ (η/4)*l := by
    refine (mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq ?_
    dsimp only [ε]
    field_simp
  exact (add_le_add (add_le_add hLow hB) (add_le_add hRate hV')).trans_eq (by ring)

end QG.Scalar.Fields
