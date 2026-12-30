import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePair

/-! Powers and ordered polynomial bounds for the normalized broad profiles. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- Each normalized charge factor loses two graph orders and costs at most twice its parameter. -/
theorem broad_price_powers {H : Hilbert} {E : Spectrum H} {N : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (A T : Module.End ℂ (movingEnergyCore E))
    (h : ∀ m ≤ N, movingCoreBound A m (m+2) 1 ∧ movingCoreBound T m (m+2) 1) :
    let K := (p : ℂ) • T + (p : ℂ)^2 • A
    ∀ m i, m+2*i ≤ N → movingCoreBound (K^i) m (m+2*i) ((p*2)^i) := by
  intro K
  have hp₂ : p^2 ≤ p := by
    rw [pow_two]
    exact mul_le_of_le_one_right hp.1 hp.2
  have hStep (m : ℕ) (hm : m ≤ N) : movingCoreBound K m (m+2) (p*2) := by
    have hSum := movingCoreBound_add (movingCoreBound_smul (p : ℂ) (h m hm).2)
      (movingCoreBound_smul ((p : ℂ)^2) (h m hm).1)
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.1, mul_one] at hSum
    exact movingCoreBound_mono (by linarith only [hp₂] : p + p^2 ≤ p*2) hSum
  intro m i
  induction i generalizing m with
  | zero =>
    intro _
    simp [movingCoreBound]
  | succ i ih =>
    intro hmi
    have hm : m+2*i ≤ N := by omega
    rw [pow_succ, pow_succ, show m+2*(i+1) = (m+2*i)+2 by omega]
    exact movingCoreBound_mul (pow_nonneg (mul_nonneg hp.1 (by norm_num)) _) (ih m hm)
      (hStep (m+2*i) hm)

/-- The normalized pair and its error through the quadratic jet have a common input order. -/
theorem broad_pair_price {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {N : ℕ} {M p : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p) (hp' : p*2 ≤ 1)
    (χ ψ : ℝ → ℝ) (a b : ℝ)
    (hDer : ∀ i ≤ 12, ∀ q, ‖iteratedDeriv i χ q‖ ≤ M ∧ ‖iteratedDeriv i ψ q‖ ≤ M)
    (A R B S : Module.End ℂ (movingEnergyCore E))
    (hLeft : ∀ m ≤ N+46, movingCoreBound A m (m+2) 1 ∧ movingCoreBound R m (m+2) 1)
    (hRight : ∀ m ≤ N+46, movingCoreBound B m (m+2) 1 ∧ movingCoreBound S m (m+2) 1) :
    ∀ m ≤ N, let P := newtonProfilePair χ ψ a b p A R B S
      movingCoreBound P m (m+44) ((12*M)^2) ∧
      movingCoreBound (P - newtonProfilePairJet χ ψ a b p A R B S) m (m+44)
        ((((11 : ℝ)+4)*(11+7)+12)*M^2*(p*2)^3) := by
  have hParam : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp, by linarith⟩
  have hPrice : p*((1 : ℝ)*(1+1)) ≤ 1 := by
    simpa only [one_mul, one_add_one_eq_two] using hp'
  have hLeft' (m : ℕ) (hm : m ≤ N+44) := hLeft m (by omega)
  have hRight' (m : ℕ) (hm : m ≤ N+44) := hRight m (by omega)
  have hPair := newton_profile_pair_bounds hE (N := N) (C := 1) (w := 1) hM le_rfl zero_le_one
    hParam hPrice χ ψ a b hDer A R B S
    (fun m hm => by simpa only [one_mul] using hLeft' m hm)
    (fun m hm => by simpa only [one_mul] using hRight' m hm)
  dsimp only at hPair
  simp only [one_mul, one_add_one_eq_two] at hPair
  exact hPair (broad_price_powers hParam A R hLeft') (broad_price_powers hParam B S hRight')

end QG.Scalar.Dynamics.Radiation
