import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActiveShell

/-! Uniform exponential commutator for a set of dyads inside a radial band. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- Uniform relative form bound for every finite retained set. The
right side uses the active half-energy, uniformly in the number of dyads and all spectator energies. -/
theorem colour_active_exp_prefix {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {H : Hilbert} (S : Sectors H) (d : ℕ)
      (ℓ : ℕ → ℝ) (s : Finset ℕ)
      (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
      {B : Set ℝ} (hB : MeasurableSet B) {D B₀ θ : ℝ}, 0 ≤ D → 0 ≤ B₀ → 0 ≤ θ →
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    (∀ n, 1 ≤ ℓ n) →
    (∀ n ∈ s, wickVertexDyadic_annulus (r n) (ℓ n) ⊆ {k | ‖k‖ ∈ B}) →
    (∀ n ∈ s, ∀ t ∈ I n, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n a, |F n a| ≤ 1) →
    (∀ n ∈ s, ℓ n^122 * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B₀) →
    (∀ n ∈ s, 2*θ*(2*(C₁/r n)) ≤ 1) →
    ∀ (U : ℕ → Op H),
    (∀ n u v, ⟪u, U n v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n)
      (I n) S (cap n) (F n) D u v) →
    ∀ x y : H.E,
    let E := impulseActiveEnergy S c.hbar (hB.preimage continuous_norm.measurable)
    let A := ∑ n ∈ s, wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
      (U n + (U n).adjoint)
    let G := E.bounded (fun z : ℝ => (Real.exp (θ * min z D) : ℂ))
    let J := E.bounded (closingColourHalfEnergySymbol D)
    ‖⟪x, G (A y) - A (G y)⟫_ℂ‖ ≤ Q*B₀*θ * (‖J x‖ * ‖J (G y)‖) := by
  obtain ⟨K, hK, hBound⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  let C₀ := 24*K*(48*C₁/c.hbar)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity [c.quantum]
  refine ⟨C₀*288, by positivity, ?_⟩
  intro H S d ℓ s I cap F B hB D B₀ θ hD hB₀ hθ r hℓ hAnn hI hF hPrice hShort U hU x y E A G J
  let T (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
    (U n + (U n).adjoint)
  let hV : MeasurableSet {k : Space3 | ‖k‖ ∈ B} := hB.preimage continuous_norm.measurable
  let X (n : ℕ) := colourActiveWeight S c.hbar (r n) (ℓ n) hV
  let P := (S.fock c.hbar).energy.P (Iic D)
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hl (n : ℕ) : 0 < ℓ n := zero_lt_one.trans_le (hℓ n)
  have hBessel (v : H.E) : ∑ n ∈ s, ‖X n (P v)‖^2 ≤ 288 * ‖v‖^2 :=
    (colour_activeWeight_bessel S d ℓ hl c.hbar c.quantum.le s hV hAnn (P v)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((fromSpectral (S.fock c.hbar).energy).toEvents.contract measurableSet_Iic v) 2) (by norm_num))
  have hShell (n : ℕ) (hn : n ∈ s) :
      ‖⟪x,G (T n y) - T n (G y)⟫_ℂ‖ ≤
        C₀*B₀*θ * (‖X n (P (J x))‖ * ‖X n (P (J (G y)))‖) := by
    let e := c.hbar/(24*r n*ℓ n)
    let w := 2*(C₁/r n)
    let δ := K * ℓ n^120 * (r n)⁻¹ * Real.sqrt ((cap n : ℝ)+1)
    have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
    have he : 0 < e := by dsimp only [e]; positivity [c.quantum, hr n, hl n]
    have hRatio : 0 ≤ ℓ n/e := div_nonneg (hl n).le he.le
    have hForm (u v : H.E) : ‖⟪u,T n v⟫_ℂ‖ ≤ δ *
        (‖wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) D u‖ *
          ‖wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) D v‖) := by
      rw [wickVertexDyadic_clippedCountWeight_norm S c.quantum (hr n) (hl n),
        wickVertexDyadic_clippedCountWeight_norm S c.quantum (hr n) (hl n)]
      exact hBound (hr n) (hℓ n) (I n) (hI n hn) S hD (cap n) (F n) (hF n)
        (U n) (hU n) _ _ u v
    have hc := colour_active_exp_shell C R ρ S (hr n) (hℓ n) hD
      (div_pos hC₁ (hr n)) (div_pos hC₂ (sq_pos_of_pos (hr n))) hδ hθ
      (I n) (hI n hn) (cap n) (F n) (U n) (hU n) hB (hAnn n hn) hForm x y
    let W := wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) D
    change ‖⟪x,G (T n y) - T n (G y)⟫_ℂ‖ ≤
      (6*δ*(Real.exp (2*θ*w)-1)) * (‖W x‖ * ‖W (G y)‖) at hc
    dsimp only [W] at hc
    rw [colour_activeWeight_factor S c.quantum (hr n) (hℓ n) hV (hAnn n hn) x,
      colour_activeWeight_factor S c.quantum (hr n) (hℓ n) hV (hAnn n hn) (G y),
      norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hc
    have hExp : Real.exp (2*θ*w)-1 ≤ 4*θ*w := by
      have hp : 0 ≤ 2*θ*w := by positivity
      have hab := Real.abs_exp_sub_one_le (by
        rw [abs_of_nonneg hp]
        exact hShort n hn : |2*θ*w| ≤ 1)
      have hSub : 0 ≤ Real.exp (2*θ*w)-1 := sub_nonneg.mpr (Real.one_le_exp hp)
      rw [abs_of_nonneg hSub, abs_of_nonneg hp] at hab
      linarith
    have hRatioEq : w*(ℓ n/e) = (48*C₁/c.hbar)*ℓ n^2 := by
      dsimp only [w, e]
      field_simp [ne_of_gt c.quantum, ne_of_gt (hr n), ne_of_gt (hl n)]
      ring
    have hCoeff : 6*δ*(Real.exp (2*θ*w)-1)*(ℓ n/e) ≤ C₀*B₀*θ := by
      calc
        _ ≤ 6*δ*(4*θ*w)*(ℓ n/e) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) hRatio
        _ = C₀*(ℓ n^122 * Real.sqrt ((cap n : ℝ)+1)/r n)*θ := by
          rw [show 6*δ*(4*θ*w)*(ℓ n/e) = 24*δ*θ*(w*(ℓ n/e)) by ring, hRatioEq]
          dsimp only [C₀, δ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hPrice n hn) hC₀) hθ
    refine (hc.trans_eq ?_).trans (mul_le_mul_of_nonneg_right hCoeff (by positivity))
    change 6*δ*(Real.exp (2*θ*w)-1) *
      ((Real.sqrt (ℓ n/e) * ‖X n (P (J x))‖) *
        (Real.sqrt (ℓ n/e) * ‖X n (P (J (G y)))‖)) = _
    rw [show (Real.sqrt (ℓ n/e) * ‖X n (P (J x))‖) *
      (Real.sqrt (ℓ n/e) * ‖X n (P (J (G y)))‖) =
        (Real.sqrt (ℓ n/e))^2 * (‖X n (P (J x))‖ * ‖X n (P (J (G y)))‖) by ring,
      Real.sq_sqrt hRatio]
    ring
  change ‖⟪x,G ((∑ n ∈ s, T n) y) - (∑ n ∈ s, T n) (G y)⟫_ℂ‖ ≤ _
  simp only [sum_apply, map_sum, ← Finset.sum_sub_distrib, inner_sum]
  calc
    _ ≤ ∑ n ∈ s, ‖⟪x,G (T n y) - T n (G y)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, C₀*B₀*θ * (‖X n (P (J x))‖ * ‖X n (P (J (G y)))‖) :=
      Finset.sum_le_sum fun n hn => hShell n hn
    _ ≤ C₀*B₀*θ * (Real.sqrt (∑ n ∈ s, ‖X n (P (J x))‖^2) *
        Real.sqrt (∑ n ∈ s, ‖X n (P (J (G y)))‖^2)) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [Real.sqrt_sq (norm_nonneg _)] using
        Real.sum_sqrt_mul_sqrt_le s (fun n => sq_nonneg ‖X n (P (J x))‖)
          (fun n => sq_nonneg ‖X n (P (J (G y)))‖)
    _ ≤ _ := by
      have hx := Real.sqrt_le_sqrt (hBessel (J x))
      have hy := Real.sqrt_le_sqrt (hBessel (J (G y)))
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (288 : ℝ)), Real.sqrt_sq (norm_nonneg _)] at hx hy
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (Real.sqrt_nonneg _) (by positivity))
        (by positivity)).trans_eq ?_
      rw [show (Real.sqrt 288 * ‖J x‖) * (Real.sqrt 288 * ‖J (G y)‖) =
        (Real.sqrt 288)^2 * (‖J x‖ * ‖J (G y)‖) by ring, Real.sq_sqrt (by norm_num)]
      ring

end QG.Scalar.Dynamics.Radiation
