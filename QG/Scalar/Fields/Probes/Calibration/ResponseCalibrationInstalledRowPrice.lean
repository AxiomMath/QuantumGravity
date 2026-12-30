import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledOriginalCount
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRowPriceBasics

/-! Convert the measured middle estimate into the original endpoint row price. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition FittedTaylorWickSymmetry
open private middleIndex_radius from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFixedShiftSupport
open private installedPositionRow_zeroExterior from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledShiftSupport
open private annulusIndex annulusIndex_slot postCount postCount_sharp exterior_product_le
  installedAnnularMass_normalized_le originalRowMain_factor originalRowMark_factor
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRowPriceBasics

local notation "inN[" ε "]" => Fintype.card (TrialPositiveSlots ε) + 1
local notation "outN[" ε "]" => Fintype.card (TrialNegativeSlots ε) + 1
local notation "slots[" ε "]" => responseCalibrationInstalledSlots ε
local notation "tripleRadii[" B "]" => (radius ∘ B.2.2)
local notation "slotRadii[" B "]" => responseCalibrationFiveScales (radius B.2.1) tripleRadii[B]
local notation "Annuli[" B "]" => ResponseCalibrationFiveAnnuli (radius B.2.1) tripleRadii[B]
local notation "slotAnnulus[" B "]" => responseCalibrationFiveAnnulus (radius B.2.1) tripleRadii[B]

/-- Both endpoint inputs may differ from the target count by at most five.
The original row factors remain on their original bands, uniformly in the
spectator sector and the energy compression. -/
theorem installedPositionRow_originalCount_le
    (c : Constants) {L₀ H₀ : ℝ} (hL₀ : 0 < L₀) (hH₀ : 0 ≤ H₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)
      (L : ℝ) (σ : Equiv.Perm (Fin 3)), 0 < L → L₀ ≤ tripleRadii[B] (σ 0) → 2 * tripleRadii[B] (σ 0) ≤ H₀ →
      L₀ ≤ tripleRadii[B] (σ 1) → 2 * tripleRadii[B] (σ 1) ≤ H₀ → tripleRadii[B] (σ 2) ≤ H₀ →
      ∀ (η M : ℝ), 0 < η → 1 ≤ M →
      ∀ {I : ℝ → Type*}, (∀ a, HilbertBasis (I a) ℂ
        (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))) →
      ∀ (place : Option ResponseCalibrationSevenSlots),
      ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ {r : ℝ}, r₀ ≤ r → ∀ (D : ℝ)
        {H : Hilbert} (S : Sectors H) (m : ℕ) (nx ny n : Index j → ℕ) (x y : H.E),
        (∀ a, ((nx a + 5 : ℕ) : ℝ) ≤ (M*r)^2) → (∀ a, ((ny a + 5 : ℕ) : ℝ) ≤ (M*r)^2) →
        (∀ a, (n a : ℝ) ≤ (M*r)^2) → (∀ a, nx a ≤ n a + 5) → (∀ a, ny a ≤ n a + 5) →
        responseCalibrationSharp S nx x → responseCalibrationSharp S ny y →
        ‖responseCalibrationPositionRow (m := m) S c r D slots[ε]
          (installedPolarizedKernel c B L r ε) place x y‖ ≤
          (K * responseCalibrationOriginalRowMark c B ε place *
            responseCalibrationOriginalRowMain B (σ 2) r n + η) * (‖x‖ * ‖y‖) := by
  classical
  obtain ⟨K, hK, hMid⟩ := installedPositionMiddle_originalCount_le c hL₀ hH₀
  refine ⟨2 * c.hbar * K, mul_nonneg (mul_nonneg (by norm_num) c.quantum.le) hK, ?_⟩
  intro j B ε L σ hL h₀ h₀H h₁ h₁H h₂H η M hη hM I basis place
  let a := radius B.1
  let q := min 1 a⁻¹ * a
  let mark := responseCalibrationPositionMark slots[ε] place
  let O := responseCalibrationMarkCost c a (mark (.inl 1)) *
    responseCalibrationMarkCost c a (mark (.inl 0))
  let T := O * (2 * c.hbar * q)
  let C := K * min 1 (radius B.2.1)⁻¹ * Real.sqrt (tripleRadii[B] (σ 2)) *
    ∏ i, responseCalibrationMarkCost c (slotRadii[B] i) (mark (.inr i))
  let A := ∏ i, Real.sqrt (slotRadii[B] i)
  let U := C * A * M^5
  let δ := η / (2 * (1 + T * M^2))
  have ha : 0 ≤ a := (radius_pos B.1).le
  have hq : 0 ≤ q := mul_nonneg (le_min zero_le_one (inv_nonneg.mpr ha)) ha
  have hO : 0 ≤ O := mul_nonneg (responseCalibrationMarkCost_nonneg c ha _) (responseCalibrationMarkCost_nonneg c ha _)
  have hbar : 0 ≤ 2 * c.hbar * q := mul_nonneg (mul_nonneg (by norm_num) c.quantum.le) hq
  have hT : 0 ≤ T := mul_nonneg hO hbar
  have hM₀ := zero_le_one.trans hM
  have hRadius (i : Fin 5) : 0 < slotRadii[B] i := by
    rw [← middleIndex_radius]
    exact radius_pos _
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (mul_nonneg hK (le_min zero_le_one (inv_nonneg.mpr (radius_pos B.2.1).le))) (Real.sqrt_nonneg _))
    (Finset.prod_nonneg fun i _ => responseCalibrationMarkCost_nonneg c (hRadius i).le _)
  have hU : 0 ≤ U := mul_nonneg (mul_nonneg hC (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)) (pow_nonneg hM₀ _)
  have hδ : 0 < δ := div_pos hη (by positivity)
  obtain ⟨r₁, hr₁, hUse⟩ := hMid B ε L σ hL h₀ h₀H h₁ h₁H h₂H (fun i => mark (.inr i))
    δ M hδ hM 5 basis
  refine ⟨max r₁ (2 * (T * U * 5) / η), hr₁.trans (le_max_left _ _), ?_⟩
  intro r hr₀ D H S m nx ny n x y hnx hny hn hnx' hny' hx hy
  have hr₁' := (le_max_left r₁ (2 * (T * U * 5) / η)).trans hr₀
  have hr₂ := hr₁.trans hr₁'
  have hr := zero_lt_one.trans_le hr₂
  let z (k : ℕ) := Real.sqrt (k : ℝ) / r
  let G := ∏ i : Fin 5, Real.sqrt ((slotAnnulus[B] i).val * n (annulusIndex B (slotAnnulus[B] i))) / r
  let F := responseCalibrationOriginalRowMain B (σ 2) r n
  have hG : 0 ≤ G := Finset.prod_nonneg fun _ _ => div_nonneg (Real.sqrt_nonneg _) hr.le
  have hG' : C * G ≤ U := by
    have hSplit (i : Fin 5) :
        Real.sqrt ((slotAnnulus[B] i).val * n (annulusIndex B (slotAnnulus[B] i))) / r =
        Real.sqrt (slotRadii[B] i) * z (n (annulusIndex B (slotAnnulus[B] i))) := by
      rw [show (slotAnnulus[B] i).val = slotRadii[B] i from rfl,
        Real.sqrt_mul (hRadius i).le, mul_div_assoc]
    have hCap (k : Index j) : z (n k) ≤ M :=
      (div_le_iff₀ hr).2 ((Real.sqrt_le_sqrt (hn k)).trans_eq (Real.sqrt_sq (mul_nonneg hM₀ hr.le)))
    unfold G U
    simp_rw [hSplit]
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
    exact (Finset.prod_le_prod₀ (fun i _ => div_nonneg (Real.sqrt_nonneg _) hr.le)
      (fun i _ => hCap (annulusIndex B (slotAnnulus[B] i)))).trans_eq (by simp)
  have hF : F = (q * z (n B.1)^2) *
      (min 1 (radius B.2.1)⁻¹ * Real.sqrt (tripleRadii[B] (σ 2))) * G := by
    change responseCalibrationOriginalRowMain B (σ 2) r n = _
    rw [originalRowMain_factor]
    unfold G responseCalibrationOriginalAmplitude
    simp only [annulusIndex_slot, middleIndex_radius]
    rfl
  have hMPrice : 0 ≤ F := by
    rw [hF]
    exact mul_nonneg (mul_nonneg (mul_nonneg hq (sq_nonneg _))
      (mul_nonneg (le_min zero_le_one (inv_nonneg.mpr (radius_pos B.2.1).le)) (Real.sqrt_nonneg _))) hG
  have hMarks : 0 ≤ responseCalibrationOriginalRowMark c B ε place := by
    rw [originalRowMark_factor]
    exact mul_nonneg hO (Finset.prod_nonneg fun i _ => responseCalibrationMarkCost_nonneg c (hRadius i).le _)
  have hMain : 0 ≤ 2 * c.hbar * K * responseCalibrationOriginalRowMark c B ε place * F + η :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) c.quantum.le) hK) hMarks) hMPrice) hη.le
  by_cases hx₀ : nx B.1 = 0
  · rw [installedPositionRow_zeroExterior c B L r D ε S m hL hr place nx ny x y hx hy (Or.inl hx₀), norm_zero]
    exact mul_nonneg hMain (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  by_cases hy₀ : ny B.1 = 0
  · rw [installedPositionRow_zeroExterior c B L r D ε S m hL hr place nx ny x y hx hy (Or.inr hy₀), norm_zero]
    exact mul_nonneg hMain (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hnx₁ : nx B.1 - 1 + 1 = nx B.1 := by omega
  have hny₁ : ny B.1 - 1 + 1 = ny B.1 := by omega
  have hCmid : 0 ≤ C * G + δ := add_nonneg (mul_nonneg hC hG) hδ.le
  have hCap (k : Index j) (t : Index j → ℕ)
      (ht : ∀ a, ((t a+5 : ℕ) : ℝ) ≤ (M*r)^2) : (t k : ℝ) ≤ (M*r)^2 :=
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (ht k)
  have hPost (t : Index j → ℕ) (i : Annuli[B]) : postCount B t i ≤ t (annulusIndex B i) :=
    Nat.sub_le _ _
  have hxc : ((relativeEntry_countBandNumber (annulus B.1) (annulus_measurable B.1)).spectral S).P
      {((nx B.1 - 1 + 1 : ℕ) : ℝ)} x = x := hnx₁ ▸ hx B.1
  have hyc : ((relativeEntry_countBandNumber (annulus B.1) (annulus_measurable B.1)).spectral S).P
      {((ny B.1 - 1 + 1 : ℕ) : ℝ)} y = y := hny₁ ▸ hy B.1
  have hRow := installedPositionRow_annular_le_of_middleCountCuts c B L r D ε S m hL hr place
    (nx B.1 - 1) (ny B.1 - 1) x y hxc hyc hCmid
    (postCount B nx) (postCount B ny) (postCount_sharp B S nx x hx (Nat.pos_of_ne_zero hx₀))
    (postCount_sharp B S ny y hy (Nat.pos_of_ne_zero hy₀))
    (fun b u v hu hv huc hvc => hUse b hr₁' S m (postCount B nx) (postCount B ny) (n ∘ annulusIndex B) u v
      (fun i => (Nat.cast_le.mpr (Nat.add_le_add_right (hPost nx i) 5)).trans (hnx _))
      (fun i => (Nat.cast_le.mpr (hPost ny i)).trans (hCap _ _ hny))
      (fun i => hn _) (fun i => (hPost nx i).trans (hnx' _)) hu hv huc hvc)
  rw [hnx₁, hny₁] at hRow
  have hX := installedAnnularMass_normalized_le c B hr D S m inN[ε] (nx B.1) x
  have hY := installedAnnularMass_normalized_le c B hr D S m outN[ε] (ny B.1) y
  have hOutside := exterior_product_le hr₂ hM₀ (hCap _ _ hnx) (hCap _ _ hny) (hnx' B.1) (hny' B.1)
  change z (nx B.1) * z (ny B.1) ≤ M^2 ∧
    z (nx B.1) * z (ny B.1) ≤ z (n B.1)^2 + 5/r at hOutside
  have hErr₁ : T * δ * M^2 ≤ η/2 := by
    unfold δ
    rw [show T * (η / (2 * (1 + T * M^2))) * M^2 =
      (η * (T * M^2)) / (2 * (1 + T * M^2)) by ring]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + T * M^2))).2
    nlinarith
  have hErr₂ : T * U * 5 / r ≤ η/2 := by
    apply (div_le_iff₀ hr).2
    have h := (div_le_iff₀ hη).1 ((le_max_right r₁ (2 * (T * U * 5) / η)).trans hr₀)
    linarith only [h, mul_comm r η]
  have hBudget : T * (C * G + δ) * (z (nx B.1) * z (ny B.1)) ≤
      T * (C * G) * z (n B.1)^2 + η := by
    have hA₁ := mul_le_mul_of_nonneg_left hOutside.1 (mul_nonneg hT hδ.le)
    have hA₂ := mul_le_mul_of_nonneg_left hOutside.2 (mul_nonneg hT (mul_nonneg hC hG))
    have hA₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG' hT)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 5) hr.le)
    have hA₄ : T * U * (5/r) ≤ η/2 := by simpa only [← mul_div_assoc] using hErr₂
    nlinarith only [hA₁, hA₂, hA₃, hErr₁, hA₄]
  let root := Real.sqrt (2 * c.hbar * q)
  have hroot : root^2 = 2 * c.hbar * q := Real.sq_sqrt hbar
  have hFinal : T * (C * G) * z (n B.1)^2 + η =
      2 * c.hbar * K * responseCalibrationOriginalRowMark c B ε place * F + η := by
    rw [hF, originalRowMark_factor]
    unfold T C
    change O * (2 * c.hbar * q) * _ * _ + η = 2 * c.hbar * K * (O * _) * _ + η
    ring
  calc
    _ ≤ O * ((C * G + δ) * (root * z (nx B.1) * ‖x‖) * (root * z (ny B.1) * ‖y‖)) :=
      hRow.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hX hCmid) hY (Real.sqrt_nonneg _)
          (mul_nonneg hCmid (hX.trans' (Real.sqrt_nonneg _)))) hO)
    _ = (T * (C * G + δ) * (z (nx B.1) * z (ny B.1))) * (‖x‖ * ‖y‖) := by
      unfold T
      rw [← hroot]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hBudget
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (congrArg (fun q => q * (‖x‖ * ‖y‖)) hFinal)

end QG.Scalar.Scattering.ParticleCalibration
