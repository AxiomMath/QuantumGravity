import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRowPrice

/-! Sum the seven literal marked position rows on their common count shift. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition FittedTaylorWickSymmetry

local notation "slots[" ε "]" => responseCalibrationInstalledSlots ε
local notation "tripleRadii[" B "]" => (radius ∘ B.2.2)

private theorem installedShift_count_bounds {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)
    (nx ny : Index j → ℕ) (hShift : responseCalibrationInstalledShift B ε nx ny) (a : Index j) :
    nx a ≤ ny a + 5 ∧ ny a ≤ nx a + 5 := by
  let k := Fintype.card (TrialPositiveSlots ε) + 1
  let l := Fintype.card (TrialNegativeSlots ε) + 1
  let P (i : Fin k) := responseCalibrationMiddleIndex B (slots[ε] (.inr i))
  let Q (i : Fin l) := responseCalibrationMiddleIndex B (slots[ε] (.inl i))
  have hCard : l + k = 5 := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr slots[ε]
  have hP : responseCalibrationActiveMultiplicity P a ≤ k := by
    unfold responseCalibrationActiveMultiplicity
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hQ : responseCalibrationActiveMultiplicity Q a ≤ l := by
    unfold responseCalibrationActiveMultiplicity
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have h : nx a + responseCalibrationActiveMultiplicity Q a =
      ny a + responseCalibrationActiveMultiplicity P a := hShift a
  omega

private theorem originalRowMain_nonneg {j : ℕ} (B : Assignment j) {r : ℝ} (hr : 0 ≤ r)
    (u : Fin 3) (n : Index j → ℕ) : 0 ≤ responseCalibrationOriginalRowMain B u r n := by
  unfold responseCalibrationOriginalRowMain
  dsimp only
  have hW (a : Index j) : 0 ≤ min 1 (radius a)⁻¹ :=
    le_min zero_le_one (inv_nonneg.mpr (radius_pos a).le)
  exact mul_nonneg (mul_nonneg (mul_nonneg (hW _) (sq_nonneg _)) (mul_nonneg (hW _) (sq_nonneg _)))
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg (Real.sqrt_nonneg _) hr))

private theorem originalRowMark_signed_nonneg (c : Constants) {j : ℕ} (B : Assignment j)
    (ε : Fin 3 → Bool) (p : ResponseCalibrationSevenSlots) :
    0 ≤ responseCalibrationOriginalRowMark c B ε (some p) := by
  unfold responseCalibrationOriginalRowMark
  rw [responseCalibration_signed_mark_product]
  refine mul_nonneg (mul_nonneg (by norm_num) c.quantum.le) ?_
  rcases p with p | p
  · exact (radius_pos B.1).le
  · fin_cases p <;> exact (radius_pos _).le

/-- For each literal calibrated shift, the seven placed row integrals are
bounded by a single diagonal price on the original, sharply counted
endpoints. The vectors may already include the physical gate. The two
directions of the same estimate are used before summing the shift. -/
theorem installedPositionRow_signed_fixedShift_sum
    (c : Constants) {L₀ H₀ : ℝ} (hL₀ : 0 < L₀) (hH₀ : 0 ≤ H₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)
      (L : ℝ) (σ : Equiv.Perm (Fin 3)), 0 < L → L₀ ≤ tripleRadii[B] (σ 0) → 2 * tripleRadii[B] (σ 0) ≤ H₀ →
      L₀ ≤ tripleRadii[B] (σ 1) → 2 * tripleRadii[B] (σ 1) ≤ H₀ → tripleRadii[B] (σ 2) ≤ H₀ →
      ∀ (η M : ℝ), 0 < η → 1 ≤ M →
      ∀ {I : ℝ → Type*}, (∀ a, HilbertBasis (I a) ℂ
        (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))) →
      ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ {r : ℝ}, r₀ ≤ r → ∀ (D : ℝ)
        {H : Hilbert} (S : Sectors H) (m : ℕ) (E : Finset (Index j → ℕ))
        (u v : (Index j → ℕ) → H.E),
        (∀ n ∈ E, ∀ a, ((n a + 5 : ℕ) : ℝ) ≤ (M*r)^2) →
        (∀ n ∈ E, responseCalibrationSharp S n (u n)) →
        (∀ n ∈ E, responseCalibrationSharp S n (v n)) →
        ‖∑ p : ResponseCalibrationSevenSlots, ∑ z ∈ E ×ˢ E,
            responseCalibrationPositionRow (m := m) S c r D slots[ε]
              (installedPolarizedKernel c B L r ε) (some p) (u z.1) (v z.2)‖ ≤
          ∑ n ∈ E, (K * (1 + radius B.1 + radius B.2.1) *
            responseCalibrationOriginalRowMain B (σ 2) r n + η) * (‖u n‖^2 + ‖v n‖^2) := by
  classical
  obtain ⟨K, hK, hRow⟩ := installedPositionRow_originalCount_le c hL₀ hH₀
  let J := 2 * c.hbar * (2 + 3 * H₀)
  have hJ : 0 ≤ J := mul_nonneg (mul_nonneg (by norm_num) c.quantum.le) (by positivity)
  refine ⟨K*J, mul_nonneg hK hJ, ?_⟩
  intro j B ε L σ hL h₀ h₀H h₁ h₁H h₂H η M hη hM I basis
  let δ := η / 7
  have hδ : 0 < δ := div_pos hη (by norm_num)
  have hRows (p : ResponseCalibrationSevenSlots) :=
    hRow B ε L σ hL h₀ h₀H h₁ h₁H h₂H δ M hδ hM basis (some p)
  choose rStage _hMin hBound using hRows
  let r₀ := max 1 (Finset.univ.sup' Finset.univ_nonempty rStage)
  refine ⟨r₀, le_max_left _ _, ?_⟩
  intro r hr₀ D H S m E u v hn hu hv
  have hr' := (le_max_left _ _).trans hr₀
  have hr : 0 < r := zero_lt_one.trans_le hr'
  have hRadius (p : ResponseCalibrationSevenSlots) : rStage p ≤ r :=
    (Finset.le_sup' rStage (Finset.mem_univ p)).trans ((le_max_right _ _).trans hr₀)
  let w (n : Index j → ℕ) := ‖u n‖^2 + ‖v n‖^2
  have hw (n : Index j → ℕ) : 0 ≤ w n := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hUV (nx ny : Index j → ℕ) : ‖u nx‖ * ‖v ny‖ ≤ Real.sqrt (w nx) * Real.sqrt (w ny) := by
    have hx : ‖u nx‖ ≤ Real.sqrt (w nx) :=
      (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    have hy : ‖v ny‖ ≤ Real.sqrt (w ny) :=
      (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
    exact mul_le_mul hx hy (norm_nonneg _) (Real.sqrt_nonneg _)
  let A (n : Index j → ℕ) := responseCalibrationOriginalRowMain B (σ 2) r n
  let C (p : ResponseCalibrationSevenSlots) := responseCalibrationOriginalRowMark c B ε (some p)
  let F (p : ResponseCalibrationSevenSlots) (nx ny : Index j → ℕ) :=
    responseCalibrationPositionRow (m := m) S c r D slots[ε]
      (installedPolarizedKernel c B L r ε) (some p) (u nx) (v ny)
  let T (p : ResponseCalibrationSevenSlots) (n : Index j → ℕ) := K * C p * A n + δ
  have hn' (n : Index j → ℕ) (he : n ∈ E) (a : Index j) : (n a : ℝ) ≤ (M*r)^2 :=
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (hn n he a)
  have hT (p : ResponseCalibrationSevenSlots) (n : Index j → ℕ) : 0 ≤ T p n :=
    add_nonneg (mul_nonneg (mul_nonneg hK (originalRowMark_signed_nonneg c B ε p))
      (originalRowMain_nonneg B hr.le (σ 2) n)) hδ.le
  let P := responseCalibrationActiveMultiplicity
    (fun i => responseCalibrationMiddleIndex B (slots[ε] (.inr i)))
  let Q := responseCalibrationActiveMultiplicity
    (fun i => responseCalibrationMiddleIndex B (slots[ε] (.inl i)))
  have hSigned (p : ResponseCalibrationSevenSlots) :
      ‖∑ u ∈ E ×ˢ E, F p u.1 u.2‖ ≤ ∑ n ∈ E, T p n * w n := by
    have h := responseCalibration_fixedShift_matrix_sum P Q E (fun _ => 1) w (T p) (F p)
      hw (hT p)
      (fun nx hx ny hy hShift => installedPositionRow_offCountShift c B L r D ε S m hL hr
        (some p) nx ny (u nx) (v ny) (hu nx hx) (hv ny hy) hShift)
      (fun nx hx ny hy hShift => by
        exact (hBound p (hRadius p) D S m nx ny nx (u nx) (v ny) (hn _ hx) (hn _ hy)
          (hn' _ hx) (fun _ => Nat.le_add_right _ _) (fun a => (installedShift_count_bounds B ε nx ny hShift a).2)
          (hu nx hx) (hv ny hy)).trans (mul_le_mul_of_nonneg_left (hUV nx ny) (hT p nx)))
      (fun nx hx ny hy hShift => by
        exact (hBound p (hRadius p) D S m nx ny ny (u nx) (v ny) (hn _ hx) (hn _ hy)
          (hn' _ hy) (fun a => (installedShift_count_bounds B ε nx ny hShift a).1) (fun _ => Nat.le_add_right _ _)
          (hu nx hx) (hv ny hy)).trans (mul_le_mul_of_nonneg_left (hUV nx ny) (hT p ny)))
    simpa only [one_mul, mul_one, one_pow, Complex.ofReal_one, mul_comm] using h
  have hUpper (i : Fin 3) : tripleRadii[B] i ≤ H₀ := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    fin_cases i
    · exact (le_mul_of_one_le_left (radius_pos (B.2.2 (σ 0))).le (by norm_num)).trans h₀H
    · exact (le_mul_of_one_le_left (radius_pos (B.2.2 (σ 1))).le (by norm_num)).trans h₁H
    · exact h₂H
  have hMarks : ∑ p, C p ≤ J * (1 + radius B.1 + radius B.2.1) :=
    responseCalibration_signed_mark_sum_le c slots[ε] (radius_pos B.1).le
      (radius_pos B.2.1).le hH₀ tripleRadii[B] hUpper
  change ‖∑ p, ∑ u ∈ E ×ˢ E, F p u.1 u.2‖ ≤
    ∑ n ∈ E, (K*J * (1 + radius B.1 + radius B.2.1) * A n + η) * w n
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => hSigned p).trans ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.sum_mul]
  have hDiag : ∑ p, T p n = K * (∑ p, C p) * A n + η := by
    simp only [T, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    unfold δ
    ring
  rw [hDiag]
  refine mul_le_mul_of_nonneg_right (add_le_add_left ?_ η) (hw n)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMarks hK)
    (originalRowMain_nonneg B hr.le (σ 2) n)).trans_eq (by ring)

end QG.Scalar.Scattering.ParticleCalibration
