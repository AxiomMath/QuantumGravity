import QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates
import QG.Scalar.Geometry.Radial.Mesh.RadialActivationFourierPrice
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactProjection

/-! Quantitative projection over the actual relative activation slabs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule activation active decay r units)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private retainedIndex from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows
open private installed_window_coefficients from QG.Scalar.Geometry.Radial.Mesh.RadialMeshInstalledMoment

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

local instance radialActivationProjectionLocal1 : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance radialActivationProjectionLocal2 : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩


variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem native_firstMoment_of_profile :
    ∃ K ≥ (0 : ℝ), ∀ (A : Continuation g J) (t : ℝ) (s : Schedule)
      (j : ℕ) (R : ℝ), active R j → ∀ (a : Space3), ‖a‖ ≤ s.band j →
      ∀ {F : ℝ → ℂ} {C : ℝ}, 0 ≤ C →
      (∀ u > 0, ContDiffAt ℝ 1 F u ∧ ‖F u‖ ≤ C ∧ ‖u • deriv F u‖ ≤ C) →
      (∀ᵐ k ∂(volume : Measure Space3), native R j (A.y t) k sc =
        ((R / r j) ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) •
          F ((R / r j) * ‖k‖)) →
      let W := nativeRadialMeshWindows s j
      letI : Fact (0 < W.period) := ⟨W.period_pos⟩
      let coefficient (i : Fin W.count) (q : RadialMeshIndex) :=
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
          ‖radialMeshCoefficient W.period (W.left i)
            (fun k => W.window i k • DS.translate a (native R j (A.y t)) k sc) q‖ ^ 2
      (∀ i, Summable (coefficient i)) ∧
        Real.sqrt (∑ i, ∑' q, coefficient i q) ≤ K * C * s.band j ^ 5 := by
  obtain ⟨D, hD, hχ⟩ := logMeshWindow_deriv_bound
  let κ := Real.sqrt (2 * Real.log 2) * 16 / Real.sqrt units.hbar
  let V := ‖(memLp_const (p := 2) (1 : ℂ) (μ := radialMeshMeasure 2)).toLp
    (fun _ => (1 : ℂ))‖
  let Q := (2 / (2 * Real.pi)) ^ 2 * (D + 3 * Real.log 2) ^ 2 + 16
  let K := Real.sqrt (Q * (4 * κ * V)^2 * 8)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨K, Real.sqrt_nonneg _, fun A t s j R hAct a ha F C hC hF hNative => ?_⟩
  let B := κ * C
  have hB : 0 ≤ B := by dsimp [B, κ]; positivity
  let b := s.band j
  let z := native R j (A.y t)
  let L := R / r j
  let W := nativeRadialMeshWindows s j
  let c := Real.sqrt (2 * Real.log 2) * L ^ 2 / Real.sqrt units.hbar
  let F' (u : ℝ) := c • F u
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  have hR := active_ratio R j hAct
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hR.1
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcB : c ≤ κ := by
    have hL2 : L^2 ≤ 16 := (pow_le_pow_left₀ hL.le hR.2 2).trans_eq (by norm_num)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hF' (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ 1 F' u ∧ ‖F' u‖ ≤ B ∧ ‖u • deriv F' u‖ ≤ B := by
    obtain ⟨hs, hb, hd⟩ := hF u hu
    refine ⟨hs.const_smul c, ?_, ?_⟩
    · change ‖c • F u‖ ≤ B
      rw [norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul hcB hb (norm_nonneg _) (by dsimp [κ]; positivity)
    · change ‖u • deriv (fun q => c • F q) u‖ ≤ B
      rw [deriv_fun_const_smul _ (hs.differentiableAt (by norm_num)),
        smul_comm u c, norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul hcB hd (norm_nonneg _) (by dsimp [κ]; positivity)
  have hNative' : ∀ᵐ k ∂(volume : Measure Space3), z k sc =
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • F' (L * ‖k‖) := by
    filter_upwards [hNative] with k hk
    change z k sc = _ at hk
    rw [hk]
    change (L^2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • F (L * ‖k‖) =
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • c • F (L * ‖k‖)
    rw [smul_smul]
    congr 1
    have hp : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    dsimp only [c]
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  have hz : Amplitude z := (continuation_active_native_fourier A t R j hAct).1
  let Mq (i : Fin W.count) (q : RadialMeshIndex) :=
    (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
      ‖radialMeshCoefficient W.period (W.left i)
        (fun k => W.window i k • DS.translate a z k sc) q‖ ^ 2
  have hLocal (i : Fin W.count) : Summable (Mq i) ∧
      ∑' q, Mq i q ≤ Q * (B * nativeRadialMeshWindowRadius s j i * (2*b^2)^2 * V)^2 := by
    let m := (retainedIndex s j i).val
    obtain ⟨k, hLeft, hWindow, hRadius⟩ := nativeRadialMeshWindow_unwrap s j i
    have hmk : k = m := by
      have hl : W.left i = (m : ℝ) / 2 - 1 := rfl
      rw [hl] at hLeft
      exact_mod_cast (show (k : ℝ) = m by linarith)
    subst k
    have hUpper : logMeshWindowRadius m ≤ 2*b := by
      apply hRadius
      rw [show (m : ℝ) / 2 + 3/8 - (m : ℝ) / 2 = 3/8 by ring]
      norm_num
    have hS : 1 ≤ 2*b^2 := by nlinarith [one_le_pow₀ hb (n := 2)]
    have hScale : logMeshWindowRadius m * ‖a‖ ≤ 2*b^2 := by
      calc
        _ ≤ (2*b)*b := mul_le_mul hUpper ha (norm_nonneg _) (by positivity)
        _ = _ := by ring
    obtain ⟨hPm, hSm, hBm⟩ := radialMeshPlacedWindow_firstMoment hL hB hD hF' hχ m a hS hScale
    have he (q : RadialMeshIndex) := installed_window_coefficients i m hLeft hWindow hz a L F' hNative' hPm q
    have hEq : Mq i = fun q =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
          ‖(radialMeshProductBasis 2).repr (hPm.toLp _) q‖^2 := by
      funext q
      exact congrArg (fun w : ℂ =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 * ‖w‖^2) (he q)
    rw [hEq]
    exact ⟨hSm, hBm⟩
  refine ⟨fun i => (hLocal i).1, ?_⟩
  change Real.sqrt (∑ i, ∑' q, Mq i q) ≤ K * C * b^5
  have hSum : (∑ i, ∑' q, Mq i q) ≤ Q * (4*B*V)^2 * (8*b^2) * b^8 := by
    calc
      _ ≤ ∑ i, Q * (B * nativeRadialMeshWindowRadius s j i * (2*b^2)^2 * V)^2 :=
        Finset.sum_le_sum (fun i _ => (hLocal i).2)
      _ = (Q * (4*B*V)^2 * b^8) * ∑ i, nativeRadialMeshWindowRadius s j i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := by
        rw [mul_right_comm _ (8*b^2)]
        exact mul_le_mul_of_nonneg_left (nativeRadialMeshWindowRadius_sum_sq s j) (by positivity)
  calc
    _ ≤ Real.sqrt (Q * (4*B*V)^2 * (8*b^2) * b^8) := Real.sqrt_le_sqrt hSum
    _ = _ := by
      rw [show Q * (4*B*V)^2 * (8*b^2) * b^8 =
        (Q * (4*κ*V)^2 * 8) * (C * b^5)^2 by dsimp only [B]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      exact (mul_assoc _ _ _).symm

/-- For the actual translated native orbit the low and log/angular truncation
costs are linear in the order-zero through order-two slice decay bound.
The high-frequency term takes the original order-p Fourier energy separately. -/
theorem continuation_native_projection_of_slice_decay :
    ∃ K ≥ (0 : ℝ), ∀ (A : Continuation g J) (t : ℝ) (s : Schedule)
      {B : ℝ}, 0 ≤ B → decay (A.y t) 0 B → decay (A.y t) 1 B → decay (A.y t) 2 B →
      ∀ (p j : ℕ) (R : ℝ), active R j → ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          K * B * ((1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j + 1 / s.band j ^ 27) +
            (2 * 4 ^ p * xNorm p (A.y t)) / (Real.sqrt units.hbar * s.band j ^ p) := by
  obtain ⟨V, hV, hProfile⟩ :=
    continuation_native_radial_euler_of_decay (P := P) (δ := δ) (J := J) (g := g)
  obtain ⟨W, hW, hMom⟩ := native_firstMoment_of_profile (P := P) (δ := δ) (J := J) (g := g)
  let C := 16 * V / Real.sqrt units.hbar
  let C₀ := 3 * C * Real.sqrt (∫ x, shellMajorant 0 x ^ 2)
  let C₁ := W * V
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀, C]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, fun A t s B hB h₀ h₁ h₂ p j R hR a ha => ?_⟩
  obtain ⟨F, hF, hNative⟩ := hProfile A t hB h₀ h₁ h₂
  let z := DS.translate a (native R j (A.y t))
  let b := s.band j
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hz : Amplitude z := amplitude_translated (continuation_active_native_fourier A t R j hR).1 a
  have hR' := active_ratio R j hR
  have hL : 0 < R / r j := (by norm_num : (0 : ℝ) < 1/4).trans_le hR'.1
  have hLpow : (R / r j) ^ 2 ≤ 16 :=
    (pow_le_pow_left₀ hL.le hR'.2 2).trans_eq (by norm_num)
  have hE : ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ → ‖k‖ ≤ 1 →
      ‖native R j (A.y t) k sc‖ ≤ C * B * (1 + |Real.log ‖k‖|) / Real.sqrt ‖k‖ := by
    filter_upwards [hNative R j hR] with k hk hkn _
    rw [hk, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (16 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) * (V * B) := by
        gcongr
        exact (hF _ (mul_pos hL hkn)).2.1
      _ = C * B / Real.sqrt ‖k‖ := by dsimp [C]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by
        nlinarith [mul_nonneg (by positivity : 0 ≤ C * B) (abs_nonneg (Real.log ‖k‖))])
        (Real.sqrt_nonneg _)
  obtain ⟨hSum, hMoment⟩ := hMom A t s j R hR a ha (mul_nonneg hV hB) hF (hNative R j hR)
  let low := (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j
  have hLow₀ : 0 ≤ low := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hlog := Real.log_nonneg hr
    have hr₀ : 0 < r j := zero_lt_one.trans_le hr
    dsimp only [low]
    positivity
  have hLow := continuation_active_native_infrared_of_pointwise A t R s j hR
    (by positivity : 0 ≤ C * B) hE a
  have hHigh := continuation_active_native_high_tail_le A t R j hR hb p a
  have hTrunc : W * (V * B) * b ^ 5 / b ^ (32 : ℕ) = C₁ * B / b ^ (27 : ℕ) := by
    dsimp only [C₁]
    rw [show (32 : ℕ) = 5 + 27 by norm_num, pow_add]
    field_simp
  change lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤ _
  refine (nativeRadialPhysicalProject_scalar_error_le z hz hb₀ hSum).trans ?_
  calc
    _ ≤ (3 * (C * B) * Real.sqrt (∫ x, shellMajorant 0 x ^ 2)) * low +
        (2 * 4 ^ p * xNorm p (A.y t)) / (Real.sqrt units.hbar * b ^ p) +
        W * (V * B) * b ^ 5 / b ^ 32 :=
      add_le_add (add_le_add hLow hHigh) (div_le_div_of_nonneg_right hMoment (by positivity))
    _ = C₀ * B * low + C₁ * B * (1 / b ^ (27 : ℕ)) +
        (2 * 4 ^ p * xNorm p (A.y t)) / (Real.sqrt units.hbar * b ^ p) := by
      rw [hTrunc]
      dsimp only [C₀]
      ring
    _ ≤ ((C₀ + C₁) * B) * low + ((C₀ + C₁) * B) * (1 / b ^ (27 : ℕ)) +
        (2 * 4 ^ p * xNorm p (A.y t)) / (Real.sqrt units.hbar * b ^ p) := by
      refine add_le_add ?_ le_rfl
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hC₁) hB) hLow₀)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hC₀) hB) (by positivity))
    _ = _ := by
      change _ = (C₀ + C₁) * B * (low + 1 / b ^ (27 : ℕ)) + _
      ring

/-- An explicit growth criterion on the original activation slabs. A common
order-zero through order-two slice decay price may grow like band to power
eighteen, and the order-(q+9) Fourier energy may grow like band to power q.
The error is uniform for both profiles, every active ratio and every physical
placement of norm at most band, in Fourier Lebesgue L². -/
theorem referencePath_native_projection_activation_of_decay {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (s : Schedule) (q : ℕ)
    {D X : ℝ} (hD : 0 ≤ D)
    (hPrice : ∀ᶠ j in atTop, ∀ i : Bool, ∀ t ∈ Icc 0 (200 * s.h (j + 4)),
      let y := QG.Canonical.ClockMargins.referencePath a i t
      (∀ n ≤ 2, decay y n (D * s.band j ^ 18)) ∧
        xNorm (q + 9) y ≤ X * s.band j ^ q) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ x : Space3, ‖x‖ ≤ s.band j →
        let z := DS.translate x (native R j (QG.Canonical.ClockMargins.referencePath a i t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          1 / s.band j ^ (8 : ℕ) := by
  have hBoth (i : Bool) : ∀ᶠ j in atTop, ∀ R, active R j →
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ x : Space3, ‖x‖ ≤ s.band j →
        let z := DS.translate x (native R j (QG.Canonical.ClockMargins.referencePath a i t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          1 / s.band j ^ (8 : ℕ) := by
    obtain ⟨K, hK, hBound⟩ :=
      continuation_native_projection_of_slice_decay (g := (a.ref i).g)
    let C := 3 * K * D + 2 * 4 ^ (q + 9) * X / Real.sqrt units.hbar
    filter_upwards [hPrice, radial_mesh_infrared_rate s 27,
      (s.slow s.band (by simp)).1.eventually_ge_atTop C] with j hP hIR hC R hR t ht x hx
    let A := (a.ref i).evolution
    let t₀ := A.launch 8 + t
    let b := s.band j
    have hb : 0 < b := (s.slow s.band (by simp)).2.2 j
    have ht' : t ∈ Icc 0 (200 * s.h (j + 4)) := ⟨ht.1, ht.2.trans (activation_relative_le_fourth s hR)⟩
    have h := hP i t ht'
    change (∀ n ≤ 2, decay (A.y t₀) n (D * b ^ 18)) ∧
      xNorm (q + 9) (A.y t₀) ≤ X * b ^ q at h
    refine (hBound A t₀ s (B := D * b ^ 18) (by positivity)
      (h.1 0 (by decide)) (h.1 1 (by decide)) (h.1 2 le_rfl) (q + 9) j R hR x hx).trans ?_
    have hHigh : (2 * 4 ^ (q + 9) * xNorm (q + 9) (A.y t₀)) /
        (Real.sqrt units.hbar * b ^ (q + 9)) ≤
          (2 * 4 ^ (q + 9) * X / Real.sqrt units.hbar) / b ^ (9 : ℕ) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 (by positivity)) (by positivity)).trans_eq ?_
      simp only [pow_add]
      field_simp
    have hTail : K * (D * b ^ (18 : ℕ)) *
        ((1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j + 1 / b ^ 27) ≤
          3 * K * D / b ^ (9 : ℕ) := by
      refine (mul_le_mul_of_nonneg_left (add_le_add hIR (le_refl (1 / b ^ (27 : ℕ))))
        (show 0 ≤ K * (D * b ^ (18 : ℕ)) by positivity)).trans_eq ?_
      change K * (D * b ^ (18 : ℕ)) * (2 / b ^ (27 : ℕ) + 1 / b ^ (27 : ℕ)) = _
      rw [show (27 : ℕ) = 18 + 9 by norm_num, pow_add]
      field_simp
      ring
    calc
      _ ≤ 3 * K * D / b ^ (9 : ℕ) + (2 * 4 ^ (q + 9) * X / Real.sqrt units.hbar) / b ^ (9 : ℕ) :=
        add_le_add hTail hHigh
      _ = C / b ^ (9 : ℕ) := (add_div _ _ _).symm
      _ ≤ b / b ^ (9 : ℕ) := div_le_div_of_nonneg_right hC (by positivity)
      _ = _ := by
        change b / b ^ (9 : ℕ) = 1 / b ^ (8 : ℕ)
        rw [show (9 : ℕ) = 8 + 1 by rfl, pow_succ]
        field_simp
  have hDyad : ∀ᶠ j in atTop, ∀ R, active R j → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ x : Space3, ‖x‖ ≤ s.band j →
        let z := DS.translate x (native R j (QG.Canonical.ClockMargins.referencePath a i t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          1 / s.band j ^ (8 : ℕ) := by
    filter_upwards [hBoth false, hBoth true] with j hf ht R hR i
    cases i
    · exact hf R hR
    · exact ht R hR
  exact eventually_active_stage_of_eventually hDyad

end QG.Scalar.Geometry
