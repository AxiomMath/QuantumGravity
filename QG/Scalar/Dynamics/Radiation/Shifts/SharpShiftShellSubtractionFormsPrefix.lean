import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsShell

/-! Uniform finite sums of the physical capped-power shell commutator. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace
open QG.ScalarModel QG.Boson QG.Recognition

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
/-- Two-sided diagonal contractions preserve the annular bound. The finite
shell sum uses the actual overlap constant, independently of the number
of retained shells, the cap, and the total-energy window. -/
theorem shell_subtraction_power_prefix {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1 / 4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {H : Hilbert} (S : Sectors H) (d : ℕ)
      (ℓ : ℕ → ℝ) (s : Finset ℕ)
      (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ) (p : ℕ → ℕ → ℝ)
      {V : Set Space3} (hV : MeasurableSet V)
      (_hRadial : ∀ k l : Space3, ‖k‖ = ‖l‖ → (k ∈ V ↔ l ∈ V))
      {D B₀ : ℝ} (b : ℝ), 0 ≤ D → 0 ≤ B₀ →
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let W := (impulseActiveEnergy S c.hbar hV).bounded (shellSubtractionWeight b m)
    let X (n : ℕ) := colourActiveWeight S c.hbar (r n) (ℓ n) hV
    (∀ n, 1 ≤ ℓ n) →
    (∀ n ∈ s, wickVertexDyadic_annulus (r n) (ℓ n) ⊆ V) →
    (∀ n ∈ s, ∀ i ∈ I n, ∃ k ∈ i.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n a, |p n a| ≤ 1) →
    (∀ n ∈ s, ℓ n^122 * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B₀) →
    (∀ n ∈ s, 8*(C₁/r n) ≤ 1) →
    ∀ (U P : ℕ → Op H),
    (∀ n u v, ⟪u, U n v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n)
      (I n) S (cap n) (p n) D u v) →
    (∀ n ∈ s, IsSelfAdjoint (P n) ∧ (∀ v, ‖P n v‖ ≤ ‖v‖) ∧
      Commute (P n) W ∧ Commute (P n) (X n)) →
    ∀ x y : H.E,
    let T := ∑ n ∈ s, P n * wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
      (U n + (U n).adjoint) * P n
    ‖⟪x, W (T y) - T (W y)⟫_ℂ‖ ≤ K * B₀ * (‖x‖ * ‖W y‖) := by
  obtain ⟨L, hL, hBound⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  let K₀ := 12 * L * (m : ℝ) * (96*C₁/c.hbar) * 2^(m+1)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity [c.quantum]
  refine ⟨K₀ * 288, by positivity, ?_⟩
  intro H S d ℓ s I cap p V hV hRadial D B₀ b hD hB₀ r W X hℓ hAnn hI hp hPrice hSmall U P hU hP x y T
  let A (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
    (U n + (U n).adjoint)
  let B (n : ℕ) := P n * A n * P n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hℓ₀ (n : ℕ) : 0 < ℓ n := zero_lt_one.trans_le (hℓ n)
  have hShell (n : ℕ) (hn : n ∈ s) :
      ‖⟪x, W (B n y) - B n (W y)⟫_ℂ‖ ≤ K₀*B₀ * (‖X n x‖ * ‖X n (W y)‖) := by
    let e := c.hbar/(24*r n*ℓ n)
    let δ := L * ℓ n^120 * (r n)⁻¹ * Real.sqrt ((cap n : ℝ)+1)
    let B₁ := wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) D
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hForm (v z : H.E) : ‖⟪v,A n z⟫_ℂ‖ ≤ δ * (‖B₁ v‖ * ‖B₁ z‖) := by
      dsimp only [B₁]
      rw [wickVertexDyadic_clippedCountWeight_norm S c.quantum (hr n) (hℓ₀ n),
        wickVertexDyadic_clippedCountWeight_norm S c.quantum (hr n) (hℓ₀ n)]
      exact hBound (hr n) (hℓ n) (I n) (hI n hn) S hD (cap n) (p n) (hp n)
        (U n) (hU n) _ _ v z
    obtain ⟨hSelf, hContract, hPW, hPX⟩ := hP n hn
    have hPW' (z : _) : P n (W z) = W (P n z) := DFunLike.congr_fun hPW.eq z
    have hPX' (z : _) : P n (X n z) = X n (P n z) := DFunLike.congr_fun hPX.eq z
    have hPair : ⟪x, W (B n y) - B n (W y)⟫_ℂ =
        ⟪P n x, W (A n (P n y)) - A n (W (P n y))⟫_ℂ := by
      change ⟪x, W (P n (A n (P n y))) - P n (A n (P n (W y)))⟫_ℂ = _
      rw [← hPW', hPW' y, ← map_sub, ← (P n).adjoint_inner_left, hSelf.adjoint_eq]
    have hRaw := shell_subtraction_power_wick_shell S C R ρ (hr n) (hℓ n)
      (div_pos hC₁ (hr n)) (div_pos hC₂ (sq_pos_of_pos (hr n))) (hSmall n hn) hδ
      (I n) (hI n hn) (cap n) (p n) (U n) (hU n) hV hRadial (hAnn n hn) b m
      (P n x) (P n y) hForm
    change ‖⟪P n x, W (A n (P n y)) - A n (W (P n y))⟫_ℂ‖ ≤
      (12*δ*(m : ℝ)*(4*(C₁/r n))*(ℓ n/e)*2^(m+1)) *
        (‖X n (P n x)‖ * ‖X n (W (P n y))‖) at hRaw
    have hRatio : (4*(C₁/r n))*(ℓ n/e) = (96*C₁/c.hbar)*ℓ n^2 := by
      dsimp [e]
      field_simp [c.quantum.ne', (hr n).ne', (hℓ₀ n).ne']
      ring
    have hCoeff : (12*δ*(m : ℝ)*(4*(C₁/r n))*(ℓ n/e)*2^(m+1)) ≤ K₀ * B₀ := by
      calc
        _ = K₀ * (ℓ n^122 * Real.sqrt ((cap n : ℝ)+1)/r n) := by
          rw [show 12*δ*(m : ℝ)*(4*(C₁/r n))*(ℓ n/e)*2^(m+1) =
            12*δ*(m : ℝ)*((4*(C₁/r n))*(ℓ n/e))*2^(m+1) by ring, hRatio]
          dsimp [K₀, δ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hPrice n hn) hK₀
    rw [hPair]
    refine hRaw.trans (mul_le_mul hCoeff ?_ (by positivity) (by positivity))
    rw [← hPW', ← hPX', ← hPX']
    exact mul_le_mul (hContract _) (hContract _) (norm_nonneg _) (norm_nonneg _)
  have hBessel (z : _) : ∑ n ∈ s, ‖X n z‖^2 ≤ 288 * ‖z‖^2 :=
    colour_activeWeight_bessel S d ℓ hℓ₀ c.hbar c.quantum.le s hV hAnn z
  change ‖⟪x, W ((∑ n ∈ s, B n) y) - (∑ n ∈ s, B n) (W y)⟫_ℂ‖ ≤ _
  simp only [sum_apply, map_sum, ← Finset.sum_sub_distrib, inner_sum]
  calc
    _ ≤ ∑ n ∈ s, ‖⟪x, W (B n y) - B n (W y)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, K₀*B₀ * (‖X n x‖ * ‖X n (W y)‖) :=
      Finset.sum_le_sum fun n hn => hShell n hn
    _ ≤ K₀*B₀ * (Real.sqrt (∑ n ∈ s, ‖X n x‖^2) *
        Real.sqrt (∑ n ∈ s, ‖X n (W y)‖^2)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s _ _) (by positivity)
    _ ≤ _ := by
      have hx := Real.sqrt_le_sqrt (hBessel x)
      have hy := Real.sqrt_le_sqrt (hBessel (W y))
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (288 : ℝ)), Real.sqrt_sq (norm_nonneg _)] at hx hy
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (Real.sqrt_nonneg _) (by positivity))
        (by positivity)).trans_eq ?_
      rw [show (Real.sqrt 288 * ‖x‖) * (Real.sqrt 288 * ‖W y‖) =
        (Real.sqrt 288)^2 * (‖x‖ * ‖W y‖) by ring, Real.sq_sqrt (by norm_num)]
      ring

end QG.Scalar.Dynamics.Radiation
