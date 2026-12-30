import QG.Scalar.Fields.Flight.Columns.FlightFrameWeighted
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Boson QG.Scalar.Geometry

set_option autoImplicit false

theorem flight_frame_band {b : ℝ} (hb : 0 < b) :
    ∃ C ≥ (1:ℝ), ∀ {l M : ℝ}, 1 ≤ l → 0 ≤ M → ∀ f : Component → 𝓢(Space3, ℂ),
    (∀ a, let F := faceFlatComplexFourier (f a)
      (∫ k, ‖F k‖^2) ≤ M^2 ∧
      (∫ k, ((1+‖k‖/l^2)^8 * ‖F k‖)^2) ≤ M^2 ∧
      (∫ k, ((1+b*‖k‖)⁻¹ * ‖F k‖)^2) ≤ (M*(l⁻¹)^2)^2) →
    ∀ {z : Amp}, Amplitude z → (∀ᵐ k ∂volume, z k = radialMeshFibreProjection k
      (fun a => faceFlatComplexFourier (f a) k)) →
    let w := fun k : Space3 => (1+b*‖k‖)^8
    normAmp z ≤ C*M ∧
      Amplitude (weightedAmp z w) ∧ normAmp (weightedAmp z w) ≤ C*M*l^16 ∧
      normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) ≤ C*M*(l⁻¹)^2 := by

  let c : ℝ := max 1 b
  let P : ℝ := c ^ 8
  let B := Real.sqrt (Fintype.card Component)
  let C := 1 + B * P
  have hc : 1 ≤ c := le_max_left _ _
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hP : 1 ≤ P := one_le_pow₀ hc
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hC₁ : B * P ≤ C := le_add_of_nonneg_left zero_le_one
  have hC₂ : B ≤ C := (le_mul_of_one_le_right hB hP).trans hC₁
  refine ⟨C, le_add_of_nonneg_right (mul_nonneg hB hP₀), ?_⟩
  intro l M hl hM f hf z hz he w
  let F (a : Component) := faceFlatComplexFourier (f a)
  let v (k : Space3) := (1 + ‖k‖ / l ^ 2) ^ 8
  let s (k : Space3) := (1 + b * ‖k‖)⁻¹
  have hw : Measurable w := by dsimp only [w]; fun_prop
  have hv : Measurable v := by dsimp only [v]; fun_prop
  have hs : Measurable s := by dsimp only [s]; fun_prop
  have hw₀ (k : Space3) : 0 ≤ w k := by dsimp only [w]; positivity
  have hv₀ (k : Space3) : 0 ≤ v k := by dsimp only [v]; positivity
  have hs₀ (k : Space3) : 0 ≤ s k := by dsimp only [s]; positivity
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hl₂ : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have hProject (u : Space3 → ℝ) (hu : Measurable u) (hu₀ : ∀ k, 0 ≤ u k)
      {T : ℝ} (hT : 0 ≤ T) (huMem : ∀ a, MemLp (fun k => u k • F a k) 2 volume)
      (huNorm : ∀ a, (∫ k, (u k * ‖F a k‖) ^ 2) ≤ T ^ 2) :
      Amplitude (weightedAmp z u) ∧ normAmp (weightedAmp z u) ≤ B * T := by
    have hComp (a : Component) :
        MemLp (fun k => u k • (F a k - (0 : Amp) k a)) 2 volume ∧
        (∫ k, ‖u k • (F a k - (0 : Amp) k a)‖ ^ 2) ≤ T ^ 2 := by
      simpa only [Pi.zero_apply, sub_zero, norm_smul,
        fun k => Real.norm_of_nonneg (hu₀ k)] using And.intro (huMem a) (huNorm a)
    simpa only [sub_zero, B] using
      flight_frame_weighted (f := fun k a => F a k) hz zero_amplitude he hu hT hComp
  have hOne := hProject (fun _ => 1) measurable_const (fun _ => zero_le_one) hM
    (fun a => by simpa only [one_smul] using (F a).memLp 2 volume)
    (fun a => by simpa only [one_mul] using (hf a).1)
  have hId : weightedAmp z (fun _ => 1) = z := by
    funext k
    simp only [weightedAmp, one_smul]
  have hLowMem (a : Component) : MemLp (fun k => s k • F a k) 2 volume := by
    refine ((F a).memLp 2 volume).mono
      (hs.aestronglyMeasurable.smul (F a).continuous.aestronglyMeasurable)
      (.of_forall fun k => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hs₀ k)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (mul_nonneg hb.le (norm_nonneg k))))
  have hLow := hProject s hs hs₀ (mul_nonneg hM (sq_nonneg l⁻¹)) hLowMem (fun a => (hf a).2.2)
  let H (k : Space3) := (1 + c * (1 + ‖k‖ ^ 2)) ^ 8
  have hH : Function.HasTemperateGrowth H :=
    ((Function.HasTemperateGrowth.const (1 : ℝ)).add
      ((Function.HasTemperateGrowth.const c).mul
        ((Function.HasTemperateGrowth.const (1 : ℝ)).add
          (Function.hasTemperateGrowth_norm_sq Space3)))).pow 8
  have hH₀ (k : Space3) : 0 ≤ H k := by dsimp only [H]; positivity
  have hMem (u : Space3 → ℝ) (hu : Measurable u) (hu₀ : ∀ k, 0 ≤ u k)
      (huH : ∀ k, u k ≤ H k) (a : Component) : MemLp (fun k => u k • F a k) 2 volume := by
    let G := SchwartzMap.smulLeftCLM ℂ H (F a)
    have hG (k : Space3) : G k = H k • F a k :=
      SchwartzMap.smulLeftCLM_apply_apply hH (F a) k
    refine (G.memLp 2 volume).mono
      (hu.aestronglyMeasurable.smul (F a).continuous.aestronglyMeasurable)
      (.of_forall fun k => ?_)
    rw [hG, norm_smul, norm_smul, Real.norm_of_nonneg (hu₀ k), Real.norm_of_nonneg (hH₀ k)]
    exact mul_le_mul_of_nonneg_right (huH k) (norm_nonneg _)
  have hNorm (k : Space3) : ‖k‖ ≤ 1 + ‖k‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖k‖ - 1), sq_nonneg ‖k‖]
  have hbC : b ≤ c := le_max_right _ _
  have hHighMem := hMem w hw hw₀ fun k => by
    apply pow_le_pow_left₀ (by positivity : 0 ≤ 1 + b * ‖k‖)
    exact add_le_add (le_refl (1 : ℝ)) (mul_le_mul hbC (hNorm k) (norm_nonneg _) hc₀)
  have hScaledMem := hMem v hv hv₀ fun k => by
    apply pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖k‖ / l ^ 2)
    exact add_le_add (le_refl (1 : ℝ)) ((div_le_self (norm_nonneg k) hl₂).trans
      ((hNorm k).trans (le_mul_of_one_le_left (by positivity) hc)))
  let D := P * l ^ 16
  have hD : 0 ≤ D := mul_nonneg hP₀ (pow_nonneg hl₀.le _)
  have hDom (k : Space3) : w k ≤ D * v k := by
    have hbase : 1 + b * ‖k‖ ≤ (c * l ^ 2) * (1 + ‖k‖ / l ^ 2) := by
      calc
        _ ≤ c * l ^ 2 + c * ‖k‖ :=
          add_le_add (one_le_mul_of_one_le_of_one_le hc hl₂)
            (mul_le_mul_of_nonneg_right hbC (norm_nonneg _))
        _ = _ := by field_simp
    calc
      _ ≤ ((c * l ^ 2) * (1 + ‖k‖ / l ^ 2)) ^ 8 :=
        pow_le_pow_left₀ (by positivity : 0 ≤ 1 + b * ‖k‖) hbase 8
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]
  have hSqInt (u : Space3 → ℝ) (hu₀ : ∀ k, 0 ≤ u k) (a : Component)
      (huM : MemLp (fun k => u k • F a k) 2 volume) :
      Integrable (fun k => (u k * ‖F a k‖) ^ 2) := by
    simpa only [norm_smul, fun k => Real.norm_of_nonneg (hu₀ k)] using
      huM.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hHighNorm (a : Component) : (∫ k, (w k * ‖F a k‖) ^ 2) ≤ (D * M) ^ 2 := by
    have hLM := (hSqInt v hv₀ a (hScaledMem a)).const_mul (D ^ 2)
    calc
      _ ≤ ∫ k, D ^ 2 * (v k * ‖F a k‖) ^ 2 := by
        apply integral_mono (hSqInt w hw₀ a (hHighMem a)) hLM
        intro k
        change (w k * ‖F a k‖) ^ 2 ≤ D ^ 2 * (v k * ‖F a k‖) ^ 2
        rw [← mul_pow, ← mul_assoc]
        exact pow_le_pow_left₀ (mul_nonneg (hw₀ k) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hDom k) (norm_nonneg _)) 2
      _ = D ^ 2 * (∫ k, (v k * ‖F a k‖) ^ 2) := integral_const_mul _ _
      _ ≤ (D * M) ^ 2 := by
        rw [mul_pow D M 2]
        exact mul_le_mul_of_nonneg_left (hf a).2.1 (sq_nonneg D)
  have hHigh := hProject w hw hw₀ (mul_nonneg hD hM) hHighMem hHighNorm
  refine ⟨?_, hHigh.1, ?_, ?_⟩
  · exact (hId ▸ hOne.2).trans (mul_le_mul_of_nonneg_right hC₂ hM)
  · calc
      _ ≤ B * (D * M) := hHigh.2
      _ = (B * P) * M * l ^ 16 := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hM)
        (pow_nonneg hl₀.le _)
  · calc
      _ ≤ B * (M * (l⁻¹) ^ 2) := hLow.2
      _ = B * M * (l⁻¹) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ hM) (sq_nonneg _)

end QG.Scalar.Fields
