import QG.Scalar.Measurements.Stations.Rays.StationCutMode
import QG.Scalar.Measurements.Stations.Rays.StationCutOperations
import QG.Scalar.Measurements.Stations.Rays.StationCutSpace

/-! Uniform energy control for restriction to the interior and pullback to the unit collar. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace QG.Scalar.Measurements.Stations

open private stationCutCoordinate stationCutCoordinate_memLp stationCutCoordinate_ae
  stationCut_inner from QG.Scalar.Measurements.Stations.Rays.StationCutMode
open private stationCap_hardy from QG.Scalar.Measurements.Stations.Rays.StationCapOrders

set_option autoImplicit false

private def collarCapDensity (n : ℕ) (f p : ℝ → ℝ) (x : ℝ) : ℝ :=
  (p x)^2 + Area.Cone.degreeDensity n f x

private def collarModeDensity (L : ℝ) (n : ℕ) (f p : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x/L)^2 + collarCapDensity n f p x

private theorem collarCapDensity_int {L : ℝ} (hL : 0 < L) (n : ℕ) {f p : ℝ → ℝ}
    (h : StationCutRegular L f p) :
    IntervalIntegrable (collarCapDensity n f p) volume 0 L := by
  obtain ⟨hD, hQ, _⟩ := stationCap_hardy hL h.1 h.2.1
  exact ((h.2.2.pow 2).intervalIntegrable_of_Icc hL.le).add (hD.add (hQ.const_mul _))

private theorem collarModeDensity_norm {L : ℝ} (hL : 0 < L) (n : ℕ) {f p : ℝ → ℝ}
    (h : StationCutRegular L f p) :
    IntervalIntegrable (collarModeDensity L n f p) volume 0 L ∧
      (∫ x in (0:ℝ)..L, collarModeDensity L n f p x) = ‖stationCutMode L n f p‖^2 := by
  let c := stationCutCoordinate L n f p
  have hInt (i : Fin 4) : IntervalIntegrable (fun x => (c i x)^2) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2
      (stationCutCoordinate_memLp hL n h i).integrable_sq
  have hShape : collarModeDensity L n f p =
      fun x => (c 0 x)^2 + ((c 1 x)^2 + ((c 2 x)^2 + (c 3 x)^2)) := by
    funext x
    change (f x/L)^2 + ((p x)^2 + ((deriv f x)^2 + (n:ℝ)*(n+1)*(f x/x)^2)) =
      (f x/L)^2 + ((p x)^2 + ((deriv f x)^2 + (Real.sqrt ((n:ℝ)*(n+1)) * (f x/x))^2))
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hRead (i : Fin 4) :
      ‖stationCutMode L n f p i‖^2 = ∫ x in (0:ℝ)..L, (c i x)^2 := by
    rw [← real_inner_self_eq_norm_sq,
      stationCut_inner (stationCutCoordinate_ae hL n h i) (stationCutCoordinate_ae hL n h i)]
    simp only [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, pow_two, c]
  rw [hShape]
  refine ⟨(hInt 0).add ((hInt 1).add ((hInt 2).add (hInt 3))), ?_⟩
  rw [intervalIntegral.integral_add (hInt 0) ((hInt 1).add ((hInt 2).add (hInt 3))),
    intervalIntegral.integral_add (hInt 1) ((hInt 2).add (hInt 3)),
    intervalIntegral.integral_add (hInt 2) (hInt 3), PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_four, hRead, add_assoc]

private theorem collarSqMulLe {a B : ℝ} (h : |a| ≤ B) (t : ℝ) :
    (a*t)^2 ≤ B^2*t^2 := by
  rw [mul_pow, ← sq_abs a]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (abs_nonneg a) ((abs_nonneg a).trans h)).2 h) (sq_nonneg t)

private theorem collarPull_pointwise {D A b d y : ℝ} (hD : 0 ≤ D)
    (hb : 0 < b) (hbd : b+d ≤ 2*D) (hd : 0 < d) (hdD : d ≤ D)
    {w f p : ℝ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hy : y ∈ Ioo (0:ℝ) 1) (hQuarter : (1:ℝ)/4 ≤ y)
    (hw : |w y| ≤ 1) (hw' : |deriv w y| ≤ A)
    {g q : ℝ → ℝ} {x : ℝ} (hx : x = b+d*(1-y))
    (hg : g y = w y * f x) (hq : q y = d*w y * p x)
    (hg' : deriv g y = deriv w y * f x - d*w y * deriv f x) :
    collarCapDensity m g q y ≤
      (1 + D^2 + 2*D^2 + 2*A^2*(2*D)^2 + (8*D)^2) *
        collarModeDensity (b+d) n f p x := by
  have hxPos : 0 < x := by
    rw [hx]
    exact add_pos_of_pos_of_nonneg hb (mul_nonneg hd.le (sub_nonneg.mpr hy.2.le))
  have hxLe : x ≤ b+d := by
    rw [hx]
    linarith only [mul_nonneg hd.le hy.1.le]
  have hdw : |d*w y| ≤ D := by
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_of_le_one_right hd.le hw).trans hdD
  have hP : (q y)^2 ≤ D^2 * (p x)^2 := by rw [hq]; exact collarSqMulLe hdw (p x)
  have hLpos : 0 < b+d := add_pos hb hd
  have hRatio : x/y ≤ 8*D := by
    apply (div_le_iff₀ hy.1).2
    have hScale := mul_le_mul_of_nonneg_left hQuarter (show 0 ≤ (8:ℝ)*D by positivity)
    nlinarith only [hScale, hxLe, hbd]
  have hWScale : |w y * (x/y)| ≤ 8*D := by
    have hRatio₀ := div_nonneg hxPos.le hy.1.le
    rw [abs_mul, abs_of_nonneg hRatio₀]
    exact (mul_le_of_le_one_left hRatio₀ hw).trans hRatio
  have hQuot : g y/y = (w y * (x/y)) * (f x/x) := by
    rw [hg]
    field_simp [hxPos.ne', hy.1.ne']
  have hMN : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hOrders : (m:ℝ)*(m+1) ≤ (n:ℝ)*(n+1) := by gcongr
  have hAngular : (m:ℝ)*(m+1)*(g y/y)^2 ≤
      (8*D)^2*((n:ℝ)*(n+1)*(f x/x)^2) := by
    calc
      (m:ℝ)*(m+1)*(g y/y)^2 ≤ (n:ℝ)*(n+1)*(g y/y)^2 :=
        mul_le_mul_of_nonneg_right hOrders (sq_nonneg _)
      _ ≤ (n:ℝ)*(n+1)*((8*D)^2*(f x/x)^2) := by
        rw [hQuot]
        exact mul_le_mul_of_nonneg_left (collarSqMulLe hWScale (f x/x)) (by positivity)
      _ = (8*D)^2*((n:ℝ)*(n+1)*(f x/x)^2) := by ring
  have hConfig : (f x)^2 ≤ (2*D)^2*(f x/(b+d))^2 := by
    have hMul := collarSqMulLe (a := b+d) (B := 2*D) (by rw [abs_of_pos hLpos]; exact hbd) (f x/(b+d))
    simpa only [mul_div_cancel₀ _ hLpos.ne'] using hMul
  have hDiff : (deriv g y)^2 ≤ 2*A^2*(2*D)^2*(f x/(b+d))^2 + 2*D^2*(deriv f x)^2 := by
    have hW := (collarSqMulLe hw' (f x)).trans (mul_le_mul_of_nonneg_left hConfig (sq_nonneg A))
    have hV := collarSqMulLe hdw (deriv f x)
    rw [hg']
    nlinarith only [hW, hV, sq_nonneg (deriv w y*f x + d*w y*deriv f x)]
  let C := 1 + D^2 + 2*D^2 + 2*A^2*(2*D)^2 + (8*D)^2
  have hB₀ : 0 ≤ 2*A^2*(2*D)^2 := by positivity
  have hC₀ : 2*A^2*(2*D)^2 ≤ C := by dsimp [C]; linarith only [sq_nonneg D, sq_nonneg (8*D)]
  have hC₁ : D^2 ≤ C := by dsimp [C]; linarith only [sq_nonneg D, sq_nonneg (8*D), hB₀]
  have hC₂ : 2*D^2 ≤ C := by dsimp [C]; linarith only [sq_nonneg D, sq_nonneg (8*D), hB₀]
  have hC₃ : (8*D)^2 ≤ C := by dsimp [C]; linarith only [sq_nonneg D, hB₀]
  change collarCapDensity m g q y ≤ C * collarModeDensity (b+d) n f p x
  unfold collarModeDensity collarCapDensity Area.Cone.degreeDensity
  linarith only [hP, hDiff, hAngular,
    mul_le_mul_of_nonneg_right hC₀ (sq_nonneg (f x/(b+d))),
    mul_le_mul_of_nonneg_right hC₁ (sq_nonneg (p x)),
    mul_le_mul_of_nonneg_right hC₂ (sq_nonneg (deriv f x)),
    mul_le_mul_of_nonneg_right hC₃ (show 0 ≤ (n:ℝ)*(n+1)*(f x/x)^2 by positivity)]

set_option maxHeartbeats 1400000 in
theorem stationCollarPull {D : ℝ} (hD : 1 ≤ D) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw₀ : ∀ y ≤ (1:ℝ)/4, w y = 0)
    (hw₁ : ∀ y ∈ Icc (0:ℝ) 1, |w y| ≤ 1) :
    ∃ K ≥ (1:ℝ), ∀ {b d : ℝ}, 0 < b → b ≤ D → 0 < d → d ≤ D → d⁻¹ ≤ D →
      ∀ {m n : ℕ}, m ≤ n → ∀ {f p : ℝ → ℝ}, StationCutRegular (b+d) f p →
      let g := fun y => w y * f (b+d*(1-y))
      let q := fun y => d * w y * p (b+d*(1-y))
      StationCutRegular b f p ∧ StationCutRegular 1 g q ∧
      ‖stationCutMode b n f p‖^2 + ‖stationCutMode 1 m g q‖^2 ≤
        K * ‖stationCutMode (b+d) n f p‖^2 := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hwDiff : ContDiff ℝ 1 w := hw.of_le (by simp)
  obtain ⟨A₀, hA₀⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hwDiff.continuous_deriv (by simp)).continuousOn
  let A := max A₀ 0
  have hW (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : |deriv w y| ≤ A := by
    have h' := (hA₀ y hy).trans (le_max_left A₀ (0:ℝ))
    simpa only [Real.norm_eq_abs] using h'
  let C := 1 + D^2 + 2*D^2 + 2*A^2*(2*D)^2 + (8*D)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨5 + 5*(C*D), by linarith only [mul_nonneg hC hD₀], ?_⟩
  intro b d hb hbD hd hdD hdInv m n hmn f p h g q
  let L := b+d
  have hL : 0 < L := add_pos hb hd
  let φ (y : ℝ) := b+d*(1-y)
  have hφ : MapsTo φ (Icc 0 1) (Icc b L) := by
    intro y hy
    refine ⟨le_add_of_nonneg_right (mul_nonneg hd.le (sub_nonneg.mpr hy.2)), ?_⟩
    change b + d*(1-y) ≤ b+d
    have hLe := mul_le_mul_of_nonneg_left (sub_le_self 1 hy.1) hd.le
    linarith only [hLe]
  have hφFull : MapsTo φ (Icc 0 1) (Icc 0 L) :=
    fun _ hy => ⟨hb.le.trans (hφ hy).1, (hφ hy).2⟩
  have hφSmooth : ContDiff ℝ 1 φ :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hφDeriv (y : ℝ) : HasDerivAt φ (-d) y := by
    simpa only [φ, zero_sub, mul_neg, mul_one, zero_add] using
      (hasDerivAt_const y b).fun_add
        (((hasDerivAt_const y (1:ℝ)).fun_sub (hasDerivAt_id' y)).const_mul d)
  have hiSub : Icc (0:ℝ) b ⊆ Icc 0 L := Icc_subset_Icc le_rfl (le_add_of_nonneg_right hd.le)
  have hi : StationCutRegular b f p :=
    ⟨fun x hx => h.1 x (hiSub hx), h.2.1, h.2.2.mono hiSub⟩
  have ho : StationCutRegular 1 g q := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      exact hwDiff.contDiffAt.mul ((h.1 (φ y) (hφFull hy)).comp y hφSmooth.contDiffAt)
    · simp only [g, hw₀ 0 (by norm_num), zero_mul]
    · exact (continuousOn_const.mul hw.continuous.continuousOn).mul
        (h.2.2.comp hφSmooth.continuous.continuousOn hφFull)
  have hDeriv (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      deriv g y = deriv w y * f (φ y) - d * w y * deriv f (φ y) := by
    have hW' : HasDerivAt w (deriv w y) y := hwDiff.contDiffAt.differentiableAt_one.hasDerivAt
    have hF' := (h.1 (φ y) (hφFull hy)).differentiableAt_one.hasDerivAt
    have hG : HasDerivAt g (deriv w y * f (φ y) + w y * (deriv f (φ y) * (-d))) y :=
      hW'.fun_mul (hF'.comp y (hφDeriv y))
    rw [hG.deriv]
    ring
  let E := collarModeDensity L n f p
  have hE₀ (x : ℝ) : 0 ≤ E x := by dsimp [E, collarModeDensity, collarCapDensity, Area.Cone.degreeDensity]; positivity
  obtain ⟨hEInt, hENorm⟩ := collarModeDensity_norm hL n h
  have hEIntIn : IntervalIntegrable E volume 0 b := by
    apply hEInt.mono_set
    simpa only [uIcc_of_le hb.le, uIcc_of_le hL.le] using hiSub
  have hECont : ContinuousOn E (Icc b L) := by
    have hContF (x : ℝ) (hx : x ∈ Icc b L) : ContDiffAt ℝ 1 f x := h.1 x ⟨hb.le.trans hx.1, hx.2⟩
    have hf : ContinuousOn f (Icc b L) := fun x hx => (hContF x hx).continuousAt.continuousWithinAt
    have hdf : ContinuousOn (deriv f) (Icc b L) := fun x hx =>
      ((hContF x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
    have hp := h.2.2.mono (Icc_subset_Icc hb.le le_rfl)
    have hQuot := hf.div continuousOn_id (fun _ hx => (hb.trans_le hx.1).ne')
    exact ((hf.div_const L).pow 2).add ((hp.pow 2).add ((hdf.pow 2).add ((hQuot.pow 2).const_mul _)))
  have hEComp : IntervalIntegrable (fun y => E (φ y)) volume 0 1 :=
    (hECont.comp hφSmooth.continuous.continuousOn hφ).intervalIntegrable_of_Icc zero_le_one
  have hInnerCap : stationCapData b n f p ≤ ‖stationCutMode L n f p‖^2 := by
    calc
      stationCapData b n f p ≤ ∫ x in (0:ℝ)..b, E x :=
        intervalIntegral.integral_mono_on_of_le_Ioo hb.le (collarCapDensity_int hb n hi) hEIntIn
          (fun x _ => le_add_of_nonneg_left (sq_nonneg (f x/L)))
      _ ≤ ∫ x in (0:ℝ)..L, E x := intervalIntegral.integral_mono_interval le_rfl hb.le
        (le_add_of_nonneg_right hd.le) (Eventually.of_forall hE₀) hEInt
      _ = ‖stationCutMode L n f p‖^2 := hENorm
  have hPoint (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : collarCapDensity m g q y ≤ C*E (φ y) := by
    by_cases hQuarter : (1:ℝ)/4 ≤ y
    · exact collarPull_pointwise hD₀ hb (by linarith only [hbD, hdD]) hd hdD hmn hy hQuarter
        (hw₁ y (Ioo_subset_Icc_self hy)) (hW y (Ioo_subset_Icc_self hy))
        rfl rfl rfl (hDeriv y (Ioo_subset_Icc_self hy))
    · have hLt := lt_of_not_ge hQuarter
      have hgZero : g y = 0 := by simp only [g, hw₀ y hLt.le, zero_mul]
      have hqZero : q y = 0 := by simp only [q, hw₀ y hLt.le, mul_zero, zero_mul]
      have hLeft : ∀ᶠ t in 𝓝 y, t < (1:ℝ)/4 := Iio_mem_nhds hLt
      have hNear : g =ᶠ[𝓝 y] (fun _ : ℝ => 0) := hLeft.mono fun t ht => by
        simp only [g, hw₀ t ht.le, zero_mul]
      have hdZero : deriv g y = 0 := by simpa only [deriv_const] using hNear.deriv_eq
      simpa only [collarCapDensity, Area.Cone.degreeDensity, hgZero, hqZero, hdZero,
        zero_div, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero] using mul_nonneg hC (hE₀ (φ y))
  have hChange : (∫ y in (0:ℝ)..1, E (φ y)) = d⁻¹ * ∫ x in b..L, E x := by
    have hφEq (y : ℝ) : φ y = L-d*y := by dsimp [φ, L]; ring
    simp_rw [hφEq]
    rw [intervalIntegral.integral_comp_sub_mul E hd.ne']
    simp only [mul_one, mul_zero, sub_zero, smul_eq_mul]
    rw [show L-d = b by dsimp [L]; ring]
  have hEOut : (∫ x in b..L, E x) ≤ ‖stationCutMode L n f p‖^2 := by
    rw [← hENorm]
    exact intervalIntegral.integral_mono_interval hb.le (le_add_of_nonneg_right hd.le) le_rfl
      (Eventually.of_forall hE₀) hEInt
  have hEOut₀ : 0 ≤ ∫ x in b..L, E x :=
    intervalIntegral.integral_nonneg_of_forall (le_add_of_nonneg_right hd.le) hE₀
  have hOuterCap : stationCapData 1 m g q ≤ (C*D) * ‖stationCutMode L n f p‖^2 := by
    calc
      stationCapData 1 m g q ≤ ∫ y in (0:ℝ)..1, C*E (φ y) :=
        intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
          (collarCapDensity_int zero_lt_one m ho) (hEComp.const_mul C) hPoint
      _ = C * (d⁻¹ * ∫ x in b..L, E x) := by rw [intervalIntegral.integral_const_mul, hChange]
      _ ≤ C * (D * ‖stationCutMode L n f p‖^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hdInv hEOut hEOut₀ hD₀) hC
      _ = (C*D) * ‖stationCutMode L n f p‖^2 := by ring
  refine ⟨hi, ho, ?_⟩
  have hIn := ((stationCutMode_bound hb n hi).2).trans (mul_le_mul_of_nonneg_left hInnerCap (by norm_num))
  have hOut := ((stationCutMode_bound zero_lt_one m ho).2).trans
    (mul_le_mul_of_nonneg_left hOuterCap (by norm_num))
  change ‖stationCutMode b n f p‖^2 + ‖stationCutMode 1 m g q‖^2 ≤
    (5 + 5*(C*D)) * ‖stationCutMode L n f p‖^2
  linarith only [hIn, hOut]

end QG.Scalar.Measurements.Stations
