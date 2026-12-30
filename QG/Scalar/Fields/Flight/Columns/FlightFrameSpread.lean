import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesMoments
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

noncomputable section

open MeasureTheory Set
open scoped Matrix SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private physical_complex_parseval_sq
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

set_option maxHeartbeats 1000000 in
theorem flight_frame_spread (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    {b : ℝ} (hb : 0 < b) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (y p : Space3)
      (Z : Matrix (Fin 3) (Fin 3) ℂ) (q : ℕ → Component → MvPolynomial (Fin 3) ℂ)
      (g : ℕ → Component → 𝓢(Space3, ℂ)), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    (∀ i ≤ n, ∀ a, (∀ x : Space3, g i a x = pilotGrazingEval Z (q i a) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j) →
    ∀ a, ∀ f : 𝓢(Space3, ℂ), (∀ x, f x = pilotGrazingSeries l y p Z q n a x) →
      let F := faceFlatComplexFourier f
      (∫ x, (min 1 ‖x-y‖ * ‖f x‖)^2) ≤ (C*l⁻¹)^2 ∧
      (∫ k, ‖F k‖^2) ≤ C^2 ∧
      (∫ k, ((1+‖k‖/l^2)^8 * ‖F k‖)^2) ≤ C^2 ∧
      (∫ k, ((1+b*‖k‖)⁻¹ * ‖F k‖)^2) ≤ (C*(l⁻¹)^2)^2 := by

  have hV : (0 : ℝ) ≤ 2 := by norm_num
  have hd : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨A, hA, hExterior⟩ := pilotGrazingSeries_exterior (τ := Component) n S hS hV 1 0
  obtain ⟨K₀, hK₀, hMoment₀⟩ := pilotGrazingSeries_moments n S hS hV hd 0 0
  obtain ⟨K₈, hK₈, hMoment₈⟩ := pilotGrazingSeries_moments n S hS hV hd 8 0
  obtain ⟨K₂, hK₂, hMoment₂⟩ := pilotGrazingSeries_moments n S hS hV hd 0 2
  let B := 4 / b
  let C := max K₈ (max (K₀ + A) (B * K₀ + 16 * K₂))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h₀ : 0 ≤ K₀ := zero_le_one.trans hK₀
  have h₂ : 0 ≤ K₂ := zero_le_one.trans hK₂
  have hC₈ : K₈ ≤ C := le_max_left _ _
  have hCPos : K₀ + A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCRec : B * K₀ + 16 * K₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC₀ : K₀ ≤ C := (le_add_of_nonneg_right hA).trans hCPos
  have hAddSq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 := by
    nlinarith only [mul_nonneg hx hy]
  refine ⟨C, hK₈.trans hC₈, ?_⟩
  intro l hl y p Z q g hp₀ hp₁ hg a f hf F
  obtain ⟨f', hf', hFourier, hTail⟩ := hExterior hl y p Z q g hp₁ hg a
  have he : f' = f := SchwartzMap.ext fun x => (hf' x).trans (hf x).symm
  subst f'
  have hSem (i : ℕ) (hi : i ≤ n) := (hg i hi a).2
  have hMass : (∫ k, ‖F k‖ ^ 2) ≤ K₀ ^ 2 := by
    simpa only [F, pow_zero, one_mul, mul_one] using
      (hMoment₀ hl y p (fun i => g i a) hp₀ hp₁ hSem f hFourier).2.1
  have hWeighted : (∫ k, ((1 + ‖k‖ / l ^ 2) ^ 8 * ‖F k‖) ^ 2) ≤ K₈ ^ 2 := by
    simpa only [F, pow_zero, one_mul, mul_one] using
      (hMoment₈ hl y p (fun i => g i a) hp₀ hp₁ hSem f hFourier).2.1
  let ρ := l⁻¹
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hρ : 0 ≤ ρ := inv_nonneg.mpr hl₀.le
  have hFI : Integrable (fun k => ‖F k‖ ^ 2) :=
    ((faceFlatComplexFourier f).memLp 2 volume).integrable_norm_pow (by decide)
  refine ⟨?_, hMass.trans (pow_le_pow_left₀ h₀ hC₀ 2),
    hWeighted.trans (pow_le_pow_left₀ (zero_le_one.trans hK₈) hC₈ 2), ?_⟩
  · let E : Set Space3 := {x | 1 ≤ l * ‖x - y‖}
    let W (x : Space3) := min 1 ‖x-y‖
    let J (x : Space3) := ((1 + l * ‖x-y‖) * ‖f x‖) ^ 2
    let P (x : Space3) := (W x * ‖f x‖) ^ 2
    have hE : MeasurableSet E := by dsimp [E]; apply measurableSet_le <;> fun_prop
    have hExt := (hTail 1 zero_lt_one E hE).1 (fun _ hx => hx)
    have hJInt : Integrable (E.indicator J) := (integrable_indicator_iff hE).2
      (by simpa only [J, pow_one] using hExt.1)
    have hJBound : (∫ x in E, J x) ≤ A ^ 2 := by
      simpa only [J, pow_one, pow_zero, div_one] using hExt.2
    have hFMass : (∫ x, ‖f x‖ ^ 2) ≤ K₀ ^ 2 := (physical_complex_parseval_sq f).symm.le.trans hMass
    have hF₁ : Integrable (fun x => ρ ^ 2 * ‖f x‖ ^ 2) :=
      ((f.memLp 2 volume).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _
    have hF₂ : Integrable (fun x => ρ ^ 2 * E.indicator J x) := hJInt.const_mul _
    have hMaj : Integrable (fun x => ρ ^ 2 * ‖f x‖ ^ 2 + ρ ^ 2 * E.indicator J x) := hF₁.add hF₂
    have hPoint (x : Space3) : P x ≤ ρ ^ 2 * ‖f x‖ ^ 2 + ρ ^ 2 * E.indicator J x := by
      have hW₀ : 0 ≤ W x := le_min zero_le_one (norm_nonneg _)
      by_cases hx : x ∈ E
      · have hDist : ‖x-y‖ ≤ ρ * (1 + l * ‖x-y‖) := by
          calc
            _ = ρ * (l * ‖x-y‖) := by rw [← mul_assoc, show ρ * l = 1 from inv_mul_cancel₀ hl₀.ne', one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hρ
        have hPow := pow_le_pow_left₀ (mul_nonneg hW₀ (norm_nonneg (f x)))
          (mul_le_mul_of_nonneg_right ((min_le_right 1 ‖x-y‖).trans hDist) (norm_nonneg _)) 2
        rw [indicator_of_mem hx]
        have hle : P x ≤ ρ ^ 2 * J x := by simpa only [P, J, mul_assoc, mul_pow] using hPow
        exact hle.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      · have hDist : ‖x-y‖ ≤ ρ := by
          change ¬ 1 ≤ l * ‖x-y‖ at hx
          rw [show ρ = 1 / l from (one_div l).symm]
          exact (le_div_iff₀ hl₀).2 (by simpa only [mul_comm] using (lt_of_not_ge hx).le)
        have hPow := pow_le_pow_left₀ (mul_nonneg hW₀ (norm_nonneg (f x)))
          (mul_le_mul_of_nonneg_right ((min_le_right 1 ‖x-y‖).trans hDist) (norm_nonneg _)) 2
        simpa only [P, indicator_of_notMem hx, mul_zero, add_zero, mul_pow] using hPow
    have hPI : Integrable P := by
      refine hMaj.mono' (by dsimp only [P, W]; fun_prop) (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPoint x
    change (∫ x, P x) ≤ (C * ρ) ^ 2
    calc
      _ ≤ ∫ x, ρ ^ 2 * ‖f x‖ ^ 2 + ρ ^ 2 * E.indicator J x := integral_mono hPI hMaj hPoint
      _ = ρ ^ 2 * (∫ x, ‖f x‖ ^ 2) + ρ ^ 2 * (∫ x in E, J x) := by
        rw [integral_add hF₁ hF₂]
        simp only [integral_const_mul, integral_indicator hE]
      _ ≤ ρ ^ 2 * K₀ ^ 2 + ρ ^ 2 * A ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hFMass (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hJBound (sq_nonneg _))
      _ = ρ ^ 2 * (K₀ ^ 2 + A ^ 2) := by ring
      _ ≤ ρ ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_left
        ((hAddSq h₀ hA).trans (pow_le_pow_left₀ (add_nonneg h₀ hA) hCPos 2)) (sq_nonneg _)
      _ = _ := by ring
  · let G (k : Space3) := (‖k - l ^ 2 • p‖ / l ^ 2) ^ 2 * ‖F k‖
    let R (k : Space3) := (1 + b * ‖k‖)⁻¹
    let P (k : Space3) := (R k * ‖F k‖) ^ 2
    have hMom := hMoment₂ hl y p (fun i => g i a) hp₀ hp₁ hSem f hFourier
    have hGI : Integrable (fun k => (G k) ^ 2) :=
      by simpa only [F, G, pow_zero, mul_one] using hMom.1
    have hGB : (∫ k, (G k) ^ 2) ≤ (K₂ * ρ ^ 2) ^ 2 :=
      by simpa only [F, G, ρ, pow_zero, mul_one] using hMom.2.1
    have hR₁ (k : Space3) : 1 ≤ 1 + b * ‖k‖ := le_add_of_nonneg_right (mul_nonneg hb.le (norm_nonneg _))
    have hR₀ (k : Space3) : 0 ≤ R k := inv_nonneg.mpr (zero_le_one.trans (hR₁ k))
    have hM₁ : Integrable (fun k => (B * ρ ^ 2) ^ 2 * ‖F k‖ ^ 2) := hFI.const_mul _
    have hM₂ : Integrable (fun k => (16 : ℝ) ^ 2 * (G k) ^ 2) := hGI.const_mul _
    have hMaj : Integrable (fun k => (B * ρ ^ 2) ^ 2 * ‖F k‖ ^ 2 + 16 ^ 2 * (G k) ^ 2) :=
      hM₁.add hM₂
    have hPoint (k : Space3) : P k ≤ (B * ρ ^ 2) ^ 2 * ‖F k‖ ^ 2 + 16 ^ 2 * (G k) ^ 2 := by
      by_cases hk : l ^ 2 / 4 ≤ ‖k‖
      · have hBound : R k ≤ B * ρ ^ 2 := by
          calc
            _ ≤ (b / 4 * l ^ 2)⁻¹ := inv_anti₀ (by positivity) (by
              have h := mul_le_mul_of_nonneg_left hk hb.le
              linarith only [h])
            _ = _ := by simp only [B, ρ, mul_inv, inv_div, ← inv_pow]
        have hPow := pow_le_pow_left₀ (mul_nonneg (hR₀ k) (norm_nonneg (F k)))
          (mul_le_mul_of_nonneg_right hBound (norm_nonneg (F k))) 2
        have hle : P k ≤ (B * ρ ^ 2) ^ 2 * ‖F k‖ ^ 2 := by simpa only [P, mul_pow] using hPow
        exact hle.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      · have hCarrier : (1 / 2 : ℝ) * l ^ 2 ≤ ‖l ^ 2 • p‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
          nlinarith only [mul_le_mul_of_nonneg_left hp₀ (sq_nonneg l)]
        have hTriangle : ‖l ^ 2 • p‖ - ‖k‖ ≤ ‖k-l ^ 2 • p‖ := by
          rw [norm_sub_rev]
          exact norm_sub_norm_le _ _
        have hDist : (1 / 4 : ℝ) ≤ ‖k - l ^ 2 • p‖ / l ^ 2 := by
          apply (le_div_iff₀ (sq_pos_of_pos hl₀)).2
          linarith only [lt_of_not_ge hk, hTriangle, hCarrier]
        have hFactor : 1 ≤ 16 * (‖k - l ^ 2 • p‖ / l ^ 2) ^ 2 := by
          nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hDist 2]
        have hle : R k * ‖F k‖ ≤ 16 * G k := by
          calc
            _ ≤ ‖F k‖ := mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hR₁ k))
            _ ≤ _ := by
              dsimp only [G]
              rw [← mul_assoc]
              exact le_mul_of_one_le_left (norm_nonneg _) hFactor
        have hPow := pow_le_pow_left₀ (mul_nonneg (hR₀ k) (norm_nonneg (F k))) hle 2
        have hle : P k ≤ 16 ^ 2 * (G k) ^ 2 := by simpa only [P, mul_pow] using hPow
        exact hle.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hPI : Integrable P := by
      refine hMaj.mono' (by dsimp only [P, R, F]; fun_prop) (.of_forall fun k => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPoint k
    change (∫ k, P k) ≤ (C * ρ ^ 2) ^ 2
    calc
      _ ≤ ∫ k, (B * ρ ^ 2) ^ 2 * ‖F k‖ ^ 2 + 16 ^ 2 * (G k) ^ 2 := integral_mono hPI hMaj hPoint
      _ = (B * ρ ^ 2) ^ 2 * (∫ k, ‖F k‖ ^ 2) + 16 ^ 2 * (∫ k, G k ^ 2) := by
        rw [integral_add hM₁ hM₂]
        simp only [integral_const_mul]
      _ ≤ (B * ρ ^ 2) ^ 2 * K₀ ^ 2 + 16 ^ 2 * (K₂ * ρ ^ 2) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hMass (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hGB (sq_nonneg _))
      _ = (ρ ^ 2) ^ 2 * ((B * K₀) ^ 2 + (16 * K₂) ^ 2) := by ring
      _ ≤ (ρ ^ 2) ^ 2 * C ^ 2 := by
        have hX := mul_nonneg hB h₀
        have hY := mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) h₂
        exact mul_le_mul_of_nonneg_left
          ((hAddSq hX hY).trans (pow_le_pow_left₀ (add_nonneg hX hY) hCRec 2)) (sq_nonneg _)
      _ = _ := by ring

end QG.Scalar.Fields
