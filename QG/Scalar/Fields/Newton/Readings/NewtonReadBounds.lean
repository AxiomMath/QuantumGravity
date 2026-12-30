import QG.Scalar.Fields.Newton.Activation.NewtonJetColumn
import QG.Scalar.Fields.Newton.Readings.NewtonReadJet
import QG.Scalar.Fields.Newton.Readings.NewtonReadRemainder

/-! The ordered Newton column of a smooth joint reading. The comparison
uses only the norm bound on the spectral values actually read. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {H : Hilbert} {J : Spectrum H} {d : ℕ}

local notation "CoreEnd" => Module.End ℂ (movingEnergyCore J)

private theorem read_centered_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    {A B : CoreEnd} {m : ℕ} (ha : movingCoreBound A m (m+4) P)
    (hb : movingCoreBound B m (m+4) P) :
    movingCoreBound (((L⁻¹ : ℝ) : ℂ) • B + ((L⁻¹ : ℝ) : ℂ)^2 • A)
      m (m+4) (2 * P * L⁻¹) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hL₁ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hP₀ := zero_le_one.trans hP
  refine movingCoreBound_mono ?_ (movingCoreBound_add
    (movingCoreBound_smul _ hb) (movingCoreBound_smul _ ha))
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le)]
  have hSq : L⁻¹ ^ 2 ≤ L⁻¹ := by
    rw [pow_two]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hL₀.le) hL₁
  linarith only [mul_le_mul_of_nonneg_right hSq hP₀]

/-- Uniform price for the scalar, three graph coefficients and the
fourth-order error of the actual reading operator. -/
theorem newton_read_bounds [Nonempty (Fin d)] (hJ : J.nonnegative)
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {R B P : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hP : 1 ≤ P) :
    ∃ C ≥ (1 : ℝ), ∀ x, ‖x‖ ≤ R → (∀ i ≤ 3, ‖iteratedFDeriv ℝ i g x‖ ≤ C) ∧
    ∀ {L : ℝ}, 1 ≤ L → ∀ (S : Sectors H) (V : Unitary H H) (Y : Op H)
      (p : ∀ n, Shell n → Fin d → ℝ) (A U : Fin d → CoreEnd),
      ‖Y‖ ≤ B → (∀ n k, |g (p n k)| ≤ B) →
      (∀ j m, m < 321 → movingCoreBound (A j) m (m+4) P ∧ movingCoreBound (U j) m (m+4) P) →
      (∀ j (v : movingEnergyCore J) n, ∀ᵐ k ∂volume,
        S.wave n (V ((((L⁻¹ : ℝ) : ℂ) • U j + ((L⁻¹ : ℝ) : ℂ)^2 • A j) v).val) k =
          ((p n k j - x j : ℝ) : ℂ) • S.wave n (V v.val) k) →
      (∀ n (v : H.E), ∀ᵐ k ∂volume,
        S.wave n (Y v) k = (g (p n k) : ℂ) • S.wave n v k) →
      ∃ Z : CoreEnd, NewtonJetBounds V Y L (g x) (newtonReadLayer g x U 1)
        (newtonReadLayer g x A 1 + newtonReadLayer g x U 2) Z C := by
  obtain ⟨M, hM, data⟩ := newton_read_remainder (E := J) hg 3 hR hB
  have hP₀ := zero_le_one.trans hP
  have hM₀ := zero_le_one.trans hM
  let C₁ := (d : ℝ) * (M * P)
  let C₂ := (d : ℝ)^2 * (M * P^2)
  let C₃ := 3 * (d : ℝ)^2 * M * P^2 + (d : ℝ)^3 * M * (2 * P)^3
  let C₄ := M * d * (2 * P)^4
  let C := max (max B M) (max (C₁ + C₂) (max C₃ C₄))
  have hMC : M ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC₂ : C₁ + C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃ : C₃ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₄ : C₄ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hM.trans hMC, ?_⟩
  intro x hx
  obtain ⟨jet, rem⟩ := data x hx
  refine ⟨fun i hi => (jet i hi).trans hMC, ?_⟩
  intro L hL S V Y p A U hY bound prices centred hWave
  have hL₀ := zero_lt_one.trans_le hL
  have he : L⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr hL₀.le, inv_le_one_of_one_le₀ hL⟩
  let T (j : Fin d) := ((L⁻¹ : ℝ) : ℂ) • U j + ((L⁻¹ : ℝ) : ℂ)^2 • A j
  let F := newtonReadPolynomial g x T 3
  let Z := (L : ℂ)^3 • (F - newtonReadJet g x L⁻¹ U A)
  have hFull : newtonJetColumn L (g x) (newtonReadLayer g x U 1)
      (newtonReadLayer g x A 1 + newtonReadLayer g x U 2) Z = F := by
    have hc : ((L⁻¹ : ℝ) : ℂ)^3 * (L : ℂ)^3 = 1 := by
      rw [← mul_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ hL₀.ne', Complex.ofReal_one, one_pow]
    unfold newtonJetColumn Z
    rw [smul_smul, hc, one_smul, newtonReadJet]
    abel
  have hFirst (G : Fin d → CoreEnd)
      (hG : ∀ j m, m < 321 → movingCoreBound (G j) m (m+4) P)
      (m n : ℕ) (hm : m + 4 ≤ n) (hn : n ≤ 320) :
      movingCoreBound (newtonReadLayer g x G 1) m n C₁ := by
    have h := newton_read_layer_bound_step (T := G) (m := m) hP₀ (by decide : 0 < 4)
      (fun j k _ hk => hG j k (by omega)) (jet 1 (by decide))
    simp only [pow_one] at h
    exact movingCoreBound_mono_input hJ hm (by dsimp [C₁]; positivity) h
  refine ⟨Z, hY.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (jet 0 (by decide)).trans hMC
  · intro m hm
    exact movingCoreBound_mono ((le_add_of_nonneg_right (by dsimp [C₂]; positivity)).trans hC₂)
      (hFirst U (fun j k hk => (prices j k hk).2) m _ (by omega) hm)
  · intro m hm
    have hPair : movingCoreBound (newtonReadLayer g x U 2) m (m+2*4) C₂ :=
      newton_read_layer_bound_step hP₀ (by decide : 0 < 4)
        (fun j k _ hk => (prices j k (by omega)).2) (jet 2 (by decide))
    exact movingCoreBound_mono hC₂ (movingCoreBound_add
      (hFirst A (fun j k hk => (prices j k hk).1) m _ (by omega) hm)
      (movingCoreBound_mono_input hJ (by omega) (by dsimp [C₂]; positivity) hPair))
  · intro m hm
    have hTail := newton_read_jet_tail_step hJ g x U A m (by decide : 0 < 4) he hM hP
      (jet 2 (by decide)) (jet 3 le_rfl)
      (fun j k _ hk => (prices j k (by omega)).2) (fun j k _ hk => (prices j k (by omega)).1)
    have hZ : movingCoreBound Z m (m+3*4) C₃ := by
      refine movingCoreBound_mono ?_ (movingCoreBound_smul ((L : ℂ)^3) hTail)
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hL₀.le, mul_left_comm,
        ← mul_pow, mul_inv_cancel₀ hL₀.ne', one_pow, mul_one]
    exact movingCoreBound_mono hC₃
      (movingCoreBound_mono_input hJ (by omega) (by dsimp [C₃]; positivity) hZ)
  · intro v
    rw [hFull]
    have hT (j : Fin d) (m : ℕ) (hm : m < (3+1)*4) : movingCoreBound (T j) m (m+4) (2 * P * L⁻¹) :=
      read_centered_bound hL hP (prices j m (by omega)).1 (prices j m (by omega)).2
    have hError := rem S V Y p T (by positivity : 0 ≤ 2 * P * L⁻¹)
      (by decide : 0 < 4) hT centred bound v fun n => hWave n _
    have hLow : ‖movingCorePower J ((3+1)*4) v‖ ≤ ‖movingCorePower J 128 v‖ := by
      obtain ⟨w, hw, hN⟩ := powerMono hJ (by norm_num : (((3+1)*4 : ℕ) : ℝ) ≤ (128 : ℕ))
        (movingCorePower_graph J 128 v)
      rwa [graphUnique (movingCorePower_graph J ((3+1)*4) v) hw]
    refine hError.trans ?_
    rw [mul_pow (2 * P)]
    calc
      _ = C₄ * (L⁻¹ ^ 4 * ‖movingCorePower J ((3+1)*4) v‖) := by dsimp [C₄]; ring
      _ ≤ _ := mul_le_mul hC₄ (mul_le_mul_of_nonneg_left hLow (pow_nonneg he.1 _))
        (by positivity) (hM₀.trans hMC)

end QG.Scalar.Fields
