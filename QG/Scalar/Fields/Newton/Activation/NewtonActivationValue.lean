import QG.Scalar.Fields.Newton.Activation.NewtonActivationSlope
import QG.Scalar.Fields.Newton.Activation.NewtonActivation
import QG.Scalar.Fields.Newton.Activation.NewtonGateValue
import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy

/-! The smooth part of the strong exterior on a moving Newton input. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay

set_option autoImplicit false

variable {c : Constants} {M : UpperMesh} {H : Hilbert}

/-- Evaluate all seven measurements at the same finite-scale centre. -/
def newtonActivationValue (d : Design c M) (F : Profiles) (a : ℝ)
    (i : ℕ) (ζ : ℝ → ℝ) (f : Amp) (L : ℝ) : ℝ :=
  let j := d.windows.stage (scale i)
  let w := newtonActivationLeg c F j (scale i) ζ
  newtonActivationSymbol a (F.epsilon j) (fun t => newtonReading f L (scale i) (w t))

private theorem activation_value_price {a m Z C K r ε N b : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hZ : 1 ≤ Z) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hr : 0 < r) (hε : 0 < ε) (hN : 0 ≤ N) (hb : 0 ≤ b) {p : Fin 7 → ℝ}
    (hp : ‖p‖ ≤ 4*a*Z) :
    K * (1 + ε⁻¹) * (1 + ‖p‖) * (Fintype.card (Fin 7) : ℝ) *
        (Z / m * (1 + C * N) / r * b) ≤
      (7 * K * (1 + 4*a) * (1+C) / m) * (1 + ε⁻¹) * Z^2 * (1+N) / r * b := by
  have h₀ := zero_le_one.trans hZ
  have hp' : 1 + ‖p‖ ≤ (1 + 4*a)*Z := by linarith only [hp,hZ]
  have h₁ : 1 + C*N ≤ (1+C)*(1+N) := by linarith
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  calc
    _ ≤ K * (1 + ε⁻¹) * ((1 + 4*a)*Z) * 7 * (Z / m * ((1+C)*(1+N)) / r * b) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
/-- The sharp strong weight may grow with the upper edge. The price
below keeps that growth and the cone width explicit. -/
theorem newton_activation_value (S : Sectors H) (d : Design c M) (F : Profiles)
    {a : ℝ} (ha : 0 < a) :
    ∃ K ≥ (0:ℝ), ∀ i : ℕ, ∀ {ζ : ℝ → ℝ} (hζ : Measurable ζ) {Z : ℝ}, 1 ≤ Z →
      (∀ w : ℝ, |(1 + w^2)^2 * ζ w^2| ≤ Z) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * scale i →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 1) v z →
      let j := d.windows.stage (scale i)
      let u := S.scaling L (S.displacement (L • f) v)
      let s := newtonActivationValue d F a i ζ f L
      |s| ≤ 1 ∧ ‖newtonActivation S d F a i ζ hζ u - s • u‖ ≤
        K * (1 + (F.epsilon j)⁻¹) * Z^2 * (1 + normAmp (weightAmp (labelWeight 2) f)) /
          scale i * ‖z‖ := by
  obtain ⟨C,hC,hGate⟩ := newton_gate_value (ι := Fin 7) c S
  obtain ⟨K,hK,hSlope⟩ := newton_activation_slope ha
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  refine ⟨7 * K * (1 + 4*a) * (1+C) / c.mass, by positivity, ?_⟩
  intro i ζ hζ Z hZ hStrong L hL f hf hfW hE hLower v z hz j u s
  let r := scale i
  let w := newtonActivationLeg c F j r ζ
  let p := fun t => newtonReading f L r (w t)
  let g := newtonActivationSymbol a (F.epsilon j)
  have hr : 0 < r := by unfold r scale; positivity
  have hL₀ := zero_lt_one.trans_le hL
  have hZ₀ := zero_lt_one.trans_le hZ
  have hw := newtonActivationLeg_measurable c F j r hζ
  have hW := abs_newtonActivationLeg_le c F j r hZ hStrong
  have hV := newtonActivationLeg_two_nonneg c F j r ζ
  have hp : ‖p‖ ≤ 4*a*Z := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => ?_
    rw [Real.norm_eq_abs]
    refine (newton_reading_bound hE hL₀ hr (hw t) (hW t)).trans ?_
    calc
      _ = L * normAmp (toEnergy c f)^2 / 4 * (4 * Z / (c.mass*r)) := by ring
      _ ≤ c.mass * a * r * (4 * Z / (c.mass*r)) :=
        mul_le_mul_of_nonneg_right hLower (by positivity)
      _ = _ := by field_simp
  have hWave (n : ℕ) : ∀ᵐ k ∂volume, S.wave n (newtonActivation S d F a i ζ hζ u) k =
      (g (newtonReadings r w k) : ℂ) • S.wave n u k := by
    filter_upwards [newtonActivation_wave S d F a i ζ hζ n u] with k hk
    rw [hk, newtonActivationWeight_eq_symbol]
    rfl
  have hLip (n : ℕ) (k : Shell n) :
      |g (newtonReadings r w k) - g p| ≤
        K * (1 + (F.epsilon j)⁻¹) * (1 + ‖p‖) * ‖newtonReadings r w k - p‖ :=
    hSlope (F.epsilon_pos j) _ p (div_nonneg (Finset.sum_nonneg fun l _ => hV (k l)) hr.le)
      (newton_reading_nonneg f L hr hV)
  have hε := F.epsilon_pos j
  refine ⟨abs_newtonActivationSymbol_le _ _ p, ?_⟩
  exact (hGate (div_pos hZ₀ hm) hr w hw hW hL hf hfW hz
    (newtonActivation S d F a i ζ hζ) g (by positivity : 0 ≤ K * (1 + (F.epsilon j)⁻¹) *
      (1 + ‖p‖)) hWave hLip).trans (activation_value_price ha hm hZ hC hK hr hε
        (Real.sqrt_nonneg _) (norm_nonneg _) hp)

end QG.Scalar.Fields
