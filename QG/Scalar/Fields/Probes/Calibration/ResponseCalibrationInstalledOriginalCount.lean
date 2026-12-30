import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationShiftCountPrice

/-! The installed middle estimate on the original counts of either endpoint. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 6000000
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition FittedTaylorWickSymmetry
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

local notation "inN[" ε "]" => Fintype.card (TrialPositiveSlots ε) + 1
local notation "outN[" ε "]" => Fintype.card (TrialNegativeSlots ε) + 1
local notation "slots[" ε "]" => responseCalibrationInstalledSlots ε
local notation "pairRadius[" B "]" => radius B.2.1
local notation "tripleRadii[" B "]" => (radius ∘ B.2.2)
local notation "slotRadii[" B "]" => responseCalibrationFiveScales pairRadius[B] tripleRadii[B]
local notation "Annuli[" B "]" => ResponseCalibrationFiveAnnuli pairRadius[B] tripleRadii[B]
local notation "slotAnnulus[" B "]" => responseCalibrationFiveAnnulus pairRadius[B] tripleRadii[B]

/-- Any fixed additive occupation shift and finite-rank enlargement can
be absorbed in a prescribed uniform error by choosing the divided
coefficient tolerance first and the lower radius threshold second. -/
theorem installedPositionMiddle_originalCount_le
    (c : Constants) {L₀ H₀ : ℝ} (hL₀ : 0 < L₀) (hH₀ : 0 ≤ H₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)
      (L : ℝ) (σ : Equiv.Perm (Fin 3)), 0 < L → L₀ ≤ tripleRadii[B] (σ 0) → 2 * tripleRadii[B] (σ 0) ≤ H₀ →
      L₀ ≤ tripleRadii[B] (σ 1) → 2 * tripleRadii[B] (σ 1) ≤ H₀ → tripleRadii[B] (σ 2) ≤ H₀ →
      ∀ (mark : Fin 5 → Option Bool) (η M : ℝ), 0 < η → 1 ≤ M → ∀ shift : ℕ,
      ∀ {I : ℝ → Type*}, (∀ a, HilbertBasis (I a) ℂ
        (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))) →
      let A (a : Annuli[B]) := responseCalibrationBand a.val
      let hA (a : Annuli[B]) : MeasurableSet (A a) := measurableSet_Ico.preimage measurable_norm
      let C := K * min 1 pairRadius[B]⁻¹ * Real.sqrt (tripleRadii[B] (σ 2)) *
        ∏ i, responseCalibrationMarkCost c (slotRadii[B] i) (mark i)
      ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (b : Space3) {r : ℝ}, r₀ ≤ r →
        ∀ {H : Hilbert} (S : Sectors H) (m : ℕ) (nx ny n : Annuli[B] → ℕ) (x y : H.E),
        (∀ a, (nx a + 5 : ℕ) ≤ (M*r)^2) → (∀ a, (ny a : ℝ) ≤ (M*r)^2) →
        (∀ a, (n a : ℝ) ≤ (M*r)^2) → (∀ a, nx a ≤ n a + shift) →
        countNumberSector S (m+inN[ε]) x = x → countNumberSector S (m+outN[ε]) y = y →
        (∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(nx a : ℝ)} x = x) →
        (∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(ny a : ℝ)} y = y) →
        ‖installedPositionMiddleForm c B L r ε S m mark b x y‖ ≤
          (C * (∏ i, Real.sqrt ((slotAnnulus[B] i).val * n (slotAnnulus[B] i)) / r) + η) * (‖x‖ * ‖y‖) := by
  classical
  obtain ⟨K, hK, hInstalled⟩ := installedPositionMiddle_measured_permuted_le c hL₀ hH₀
  refine ⟨K, hK, ?_⟩
  intro j B ε L σ hL h₀ h₀H h₁ h₁H h₂H mark η M hη hM shift I basis A hA C
  let δ := η / (2 * (1 + M^5))
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hδ : 0 < δ := div_pos hη (by positivity)
  obtain ⟨T, hT⟩ := hInstalled B ε L σ hL h₀ h₀H h₁ h₁H h₂H mark δ hδ basis
  let dim (a : Annuli[B]) := (T a.val).card
  let mult (a : Annuli[B]) := (Finset.univ.filter (fun i => slotAnnulus[B] i = a)).card
  let P (i : Fin inN[ε]) := slotAnnulus[B] (slots[ε] (.inr i))
  let Q (i : Fin outN[ε]) := slotAnnulus[B] (slots[ε] (.inl i))
  let D := (∀ i, Fin (dim (Q i))) × (∀ i, Fin (dim (P i)))
  let scale := ∏ i, Real.sqrt (slotRadii[B] i)
  let ΔN : ℕ := shift + ∑ a : Annuli[B], (dim a + mult a : ℕ)
  let Δ : ℝ := ΔN
  let J := 5 * Real.sqrt Δ * (M + Real.sqrt Δ)^5
  let R := Fintype.card D * (C * scale) * (6 * M^5)
  let U := C * scale * J + R
  let r₀ := max 1 (2 * U / η)
  have hRadius (i : Fin 5) : 0 < slotRadii[B] i := by fin_cases i <;> exact radius_pos _
  have hs (a : Annuli[B]) : 0 ≤ a.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
    rw [← hi]
    exact (hRadius i).le
  have hC : 0 ≤ C := by
    unfold C
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hK (le_min zero_le_one (inv_nonneg.mpr (radius_pos _).le))) (Real.sqrt_nonneg _))
      (Finset.prod_nonneg fun i _ => responseCalibrationMarkCost_nonneg c (hRadius i).le (mark i))
  have hScale : 0 ≤ scale := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
  have hΔ : 0 ≤ Δ := Nat.cast_nonneg ΔN
  have hR : 0 ≤ R := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg (Fintype.card D)) (mul_nonneg hC hScale))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (pow_nonneg hM₀ _))
  have hδM : δ * M^5 ≤ η / 2 := by
    have hp : 0 ≤ M^5 := pow_nonneg hM₀ _
    unfold δ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + M^5))).mpr
    nlinarith only [hη]
  refine ⟨r₀, le_max_left _ _, ?_⟩
  intro b r hr₀ H S m nx ny n x y hnxCap hnyCap hn hShift hx hy hnx hny
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr₀
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hPrice := hT b hr hM S m nx ny x y hnxCap hx hy hnx hny
  let n' (a : Annuli[B]) := nx a + dim a + mult a
  have hCount (a : Annuli[B]) : (n' a : ℝ) ≤ n a + Δ := by
    have hsum : (dim a + mult a : ℕ) ≤ ∑ i : Annuli[B], (dim i + mult i : ℕ) :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (dim i + mult i)) (Finset.mem_univ a)
    have h : n' a ≤ n a + (shift + ∑ i : Annuli[B], (dim i + mult i)) :=
      (Nat.add_assoc (nx a) (dim a) (mult a)).le.trans
        ((Nat.add_le_add (hShift a) hsum).trans_eq (Nat.add_assoc _ _ _))
    have hc : (n' a : ℝ) ≤ ((n a + ΔN : ℕ) : ℝ) := Nat.cast_le.mpr h
    exact hc.trans_eq (Nat.cast_add _ _)
  have hClose := responseCalibration_shifted_count_product_le slotAnnulus[B] n n' hr₁ hM hΔ hn hCount
  have hCoherent : Real.sqrt (∏ a : Annuli[B], ((a.val / r^2) * (n' a : ℕ))^mult a) =
      scale * (∏ i, Real.sqrt (n' (slotAnnulus[B] i)) / r) := by
    let f (a : Annuli[B]) := (a.val / r^2) * (n' a : ℝ)
    have hGroup : (∏ a, f a ^ mult a) = ∏ i, f (slotAnnulus[B] i) := by
      rw [← Finset.prod_fiberwise' Finset.univ slotAnnulus[B] f]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Finset.prod_const]
    change Real.sqrt (∏ a, f a ^ mult a) = _
    rw [hGroup, Real.sqrt_prod _ (fun i _ =>
      mul_nonneg (div_nonneg (hs (slotAnnulus[B] i)) (sq_nonneg _)) (Nat.cast_nonneg _))]
    have h (i : Fin 5) : Real.sqrt (f (slotAnnulus[B] i)) =
        Real.sqrt (slotRadii[B] i) * (Real.sqrt (n' (slotAnnulus[B] i)) / r) := by
      unfold f
      rw [show (((slotAnnulus[B] i).val / r^2) * (n' (slotAnnulus[B] i) : ℝ)) =
        ((slotAnnulus[B] i).val * ((n' (slotAnnulus[B] i) : ℝ) / r^2)) by ring,
        Real.sqrt_mul (hs _), Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hr.le]
      rfl
    change (∏ i : Fin 5, Real.sqrt (f (slotAnnulus[B] i))) = _
    exact (Finset.prod_congr rfl (fun i _ => h i)).trans Finset.prod_mul_distrib
  have hLeading :
      C * Real.sqrt (∏ a : Annuli[B], ((a.val / r^2) * (n' a : ℕ))^mult a) ≤
        C * (∏ i, Real.sqrt ((slotAnnulus[B] i).val * n (slotAnnulus[B] i)) / r) + C * scale * J / r := by
    rw [hCoherent, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hClose (mul_nonneg hC hScale)).trans_eq ?_
    have hSplit (i : Fin 5) : Real.sqrt ((slotAnnulus[B] i).val * n (slotAnnulus[B] i)) / r =
        Real.sqrt ((slotAnnulus[B] i).val) * (Real.sqrt (n (slotAnnulus[B] i)) / r) := by
      rw [Real.sqrt_mul (hs _), mul_div_assoc]
    simp_rw [hSplit]
    rw [Finset.prod_mul_distrib]
    change C * scale * (_ + J / r) = C * (scale * _) + C * scale * J / r
    ring
  have hTail := responseCalibration_measured_count_budget (nx := fun i => nx (P i))
    (ny := fun i => ny (Q i)) (X := ‖x‖) (Y := ‖y‖) (δ := δ)
    (show inN[ε] + outN[ε] = 5 from by
      have h := Fintype.card_congr slots[ε]
      simp only [Fintype.card_sum, Fintype.card_fin] at h
      omega)
    hr hM₀ hδ.le (norm_nonneg _) (norm_nonneg _)
    (fun i => (show (nx (P i) : ℝ) ≤ (nx (P i) + 5 : ℕ) by exact_mod_cast Nat.le_add_right _ _).trans
      (hnxCap (P i))) (fun i => hnyCap (Q i))
  have hInvR : R / r^2 ≤ R / r :=
    div_le_div_of_nonneg_left hR hr (by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)])
  have hErr : U / r ≤ η / 2 := by
    apply (div_le_iff₀ hr).2
    have h : 2 * U ≤ r * η := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hr₀)
    linarith only [h, mul_comm r η]
  let N := ‖x‖ * ‖y‖
  have hN : 0 ≤ N := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let W := C * ∏ i, Real.sqrt ((slotAnnulus[B] i).val * n (slotAnnulus[B] i)) / r
  calc
    _ ≤ (C * Real.sqrt (∏ a : Annuli[B], ((a.val / r^2) * (n' a : ℕ))^mult a) + R / r^2) * N +
        δ * ((Real.sqrt (∏ i, (nx (P i) : ℝ) / r^2) * ‖x‖) *
          (Real.sqrt (∏ i, (ny (Q i) : ℝ) / r^2) * ‖y‖)) := by
      exact hPrice.trans_eq (by simp only [R, n', N, scale]; ring)
    _ ≤ ((W + C * scale * J / r) + R / r) * N + (δ * M^5) * N :=
      add_le_add (mul_le_mul_of_nonneg_right (add_le_add hLeading hInvR) hN) hTail
    _ = (W + U / r + δ*M^5) * N := by unfold U; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hErr, hδM]) hN

end QG.Scalar.Scattering.ParticleCalibration
