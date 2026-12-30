import QG.Scalar.Measurements.Stations.Rays.StationCutMode
import QG.Scalar.Measurements.Stations.Rays.StationCapOrders

/-! Energy bound for gluing an interior cut to a weighted, reversed collar. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open private stationCap_hardy from QG.Scalar.Measurements.Stations.Rays.StationCapOrders

set_option autoImplicit false
set_option maxHeartbeats 2500000

private def collarDensity (n : ℕ) (f p : ℝ → ℝ) (x : ℝ) : ℝ :=
  (p x)^2 + Area.Cone.degreeDensity n f x

private theorem collarDensity_nonneg (n : ℕ) (f p : ℝ → ℝ) (x : ℝ) :
    0 ≤ collarDensity n f p x := by
  unfold collarDensity Area.Cone.degreeDensity
  positivity

private theorem collarDensity_integrable {b : ℝ} (hb : 0 < b) (n : ℕ)
    {f p : ℝ → ℝ} (h : StationCutRegular b f p) :
    IntervalIntegrable (collarDensity n f p) volume 0 b := by
  obtain ⟨hDeriv, hQuot, _⟩ := stationCap_hardy hb h.1 h.2.1
  exact (h.2.2.pow 2 |>.intervalIntegrable_of_Icc hb.le).add
    (hDeriv.add (hQuot.const_mul ((n:ℝ)*(n+1))))

private theorem collarSq_le {g : ℝ → ℝ} {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    (g y)^2 ≤ (g y / y)^2 := by
  have hSq : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ hy.1.le hy.2.le 2
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hy.1 2)).2 (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hSq (sq_nonneg (g y)))

private theorem collarPush_density {D C b d : ℝ} (hb : 0 < b) (hbInv : b⁻¹ ≤ D)
    (hd : 0 < d) (hdInv : d⁻¹ ≤ D) {m n : ℕ} (hmn : n ≤ m+2)
    {w g q F P : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwBound : ∀ y ∈ Icc (0:ℝ) 1, |w y| ≤ 1)
    (hwDeriv : ∀ y ∈ Icc (0:ℝ) 1, ‖deriv w y‖ ≤ C)
    (hg : StationCutRegular 1 g q) (hF : StationCutRegular (b+d) F P)
    (hJoin : ∀ y ∈ Ioo (0:ℝ) 1, F (b+d*(1-y)) = w y * g y ∧
      P (b+d*(1-y)) = d⁻¹ * w y * q y) (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    collarDensity n F P (b+d*(1-y)) ≤
      (5*D^2) * collarDensity m g q y + (D^2*(2*C^2+6)) * (g y)^2 := by
  let X (s : ℝ) := b+d*(1-s)
  have hXlower : b < X y := lt_add_of_pos_right b (mul_pos hd (sub_pos.mpr hy.2))
  have hXupper : X y < b+d := by
    have ht : 1-y < 1 := sub_lt_self _ hy.1
    simpa only [X, mul_one] using add_lt_add_right (mul_lt_mul_of_pos_left ht hd) b
  have hXpos : 0 < X y := hb.trans hXlower
  have hXInv : (X y)⁻¹ ≤ D := (inv_anti₀ hb hXlower.le).trans hbInv
  have hY := Ioo_subset_Icc_self hy
  have hW2 : (w y)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hwBound y hY) 2
  have hWD2 : (deriv w y)^2 ≤ C^2 := by
    have h : |deriv w y| ≤ C := by simpa only [Real.norm_eq_abs] using hwDeriv y hY
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hWeighted (u : ℝ) : (w y * u)^2 ≤ u^2 := by
    rw [mul_pow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hW2 (sq_nonneg u)
  have hD2 := pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hdInv 2
  have hMomentum : (P (X y))^2 ≤ D^2 * (q y)^2 := by
    change (P (b+d*(1-y)))^2 ≤ _
    rw [(hJoin y hy).2, mul_assoc, mul_pow]
    exact mul_le_mul hD2 (hWeighted _) (sq_nonneg _) (sq_nonneg _)
  have hSlope : HasDerivAt X (-d) y := by
    have h := (hasDerivAt_const y b).add (((hasDerivAt_id y).const_sub 1).const_mul d)
    change HasDerivAt X (0+d*(-1)) y at h
    simpa only [zero_add, mul_neg, mul_one] using h
  have hChain := ((hF.1 (X y) ⟨hXpos.le, hXupper.le⟩).differentiableAt_one.hasDerivAt).comp y hSlope
  have hProduct := ((hw.differentiable (by simp) y).hasDerivAt).mul
    ((hg.1 y hY).differentiableAt_one.hasDerivAt)
  have hLocal : F ∘ X =ᶠ[𝓝 y] (fun s => w s * g s) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
    exact (hJoin s hs).1
  have hDerivative : deriv F (X y) = -d⁻¹ * (deriv w y * g y + w y * deriv g y) := by
    calc
      _ = (deriv w y * g y + w y * deriv g y) / (-d) :=
        (eq_div_iff (neg_ne_zero.mpr hd.ne')).mpr
          (hChain.deriv.symm.trans (hLocal.deriv_eq.trans hProduct.deriv))
      _ = _ := by rw [div_eq_mul_inv, inv_neg, mul_comm]
  have hSlopeBound : (deriv F (X y))^2 ≤ D^2 * (2*C^2*(g y)^2 + 2*(deriv g y)^2) := by
    have hLeft : (deriv w y * g y)^2 ≤ C^2*(g y)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hWD2 (sq_nonneg _)
    have hSum : (deriv w y * g y + w y * deriv g y)^2 ≤
        2*C^2*(g y)^2 + 2*(deriv g y)^2 := by
      nlinarith only [hLeft, hWeighted (deriv g y), sq_nonneg (deriv w y * g y - w y * deriv g y)]
    rw [hDerivative, mul_pow, neg_sq]
    exact mul_le_mul hD2 hSum (sq_nonneg _) (sq_nonneg _)
  have hRatio : (F (X y) / X y)^2 ≤ D^2*(g y)^2 := by
    have hValue : F (X y) = w y * g y := (hJoin y hy).1
    rw [hValue, div_eq_inv_mul, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hXpos.le) hXInv 2)
      (hWeighted _) (sq_nonneg _) (sq_nonneg _)
  let M : ℝ := (m:ℝ)*(m+1)
  let N : ℝ := (n:ℝ)*(n+1)
  have hNM : N ≤ 5*M+6 := by
    have hCast : (n:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast hmn
    calc
      N ≤ ((m:ℝ)+2)*((m:ℝ)+3) := by
        unfold N
        apply mul_le_mul hCast
        · linarith only [hCast]
        · positivity
        · positivity
      _ ≤ 5*M+6 := by
        dsimp only [M]
        nlinarith only [sq_nonneg (m:ℝ)]
  have hAngular : N*(F (X y)/X y)^2 ≤ D^2*(5*(M*(g y/y)^2) + 6*(g y)^2) := by
    calc
      _ ≤ (5*M+6)*(D^2*(g y)^2) := mul_le_mul hNM hRatio (sq_nonneg _) (by dsimp [M]; positivity)
      _ = D^2*(5*(M*(g y)^2) + 6*(g y)^2) := by ring
      _ ≤ _ := by
        have hM : 0 ≤ M := by dsimp [M]; positivity
        have hG : M*(g y)^2 ≤ M*(g y/y)^2 :=
          mul_le_mul_of_nonneg_left (collarSq_le hy) hM
        exact mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left hG (by norm_num)) _) (sq_nonneg _)
  have h0 : 0 ≤ D^2*(q y)^2 := by positivity
  have h1 : 0 ≤ D^2*(deriv g y)^2 := by positivity
  change (P (X y))^2 + ((deriv F (X y))^2 + N*(F (X y)/X y)^2) ≤
    (5*D^2)*((q y)^2 + ((deriv g y)^2 + M*(g y/y)^2)) + (D^2*(2*C^2+6))*(g y)^2
  nlinarith only [hMomentum, hSlopeBound, hAngular, h0, h1]

theorem stationCollarPush {D : ℝ} (hD : 1 ≤ D) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ y ∈ Icc (0:ℝ) 1, |w y| ≤ 1) :
    ∃ K ≥ (1:ℝ), ∀ {b d : ℝ}, 0 < b → b⁻¹ ≤ D → 0 < d → d ≤ D → d⁻¹ ≤ D →
      ∀ {m n : ℕ}, n ≤ m+2 → ∀ {f p g q F P : ℝ → ℝ},
      StationCutRegular b f p → StationCutRegular 1 g q → StationCutRegular (b+d) F P →
      (∀ x ∈ Ioo 0 b, F x = f x ∧ P x = p x) →
      (∀ y ∈ Ioo (0:ℝ) 1, F (b+d*(1-y)) = w y * g y ∧
        P (b+d*(1-y)) = d⁻¹ * w y * q y) →
      ‖stationCutMode (b+d) n F P‖^2 ≤
        K * (‖stationCutMode b n f p‖^2 + ‖stationCutMode 1 m g q‖^2) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hw.continuous_deriv (by simp)).continuousOn
  let A := 5*D^2
  let B := D^2*(2*C^2+6)
  let K := 5*(1+D*(A+4*B))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hK : 1 ≤ K := by
    have hProd : 0 ≤ D*(A+4*B) := by positivity
    dsimp only [K]
    linarith only [hProd]
  refine ⟨K, hK, ?_⟩
  intro b d hb hbInv hd hdD hdInv m n hmn f p g q F P hf hg hF hInner hOuter
  let X (y : ℝ) := b+d*(1-y)
  let E := collarDensity n F P
  let H := collarDensity m g q
  let V := stationCapData 1 m g q
  have hFull : 0 < b+d := add_pos hb hd
  have hStep : b ≤ b+d := le_add_of_nonneg_right hd.le
  have hMaps : MapsTo X (Icc (0:ℝ) 1) (Icc b (b+d)) := by
    intro y hy
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hd.le (sub_nonneg.mpr hy.2))
    · have h : 1-y ≤ 1 := sub_le_self _ hy.1
      simpa only [X, mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left h hd.le) b
  have hInside : Icc b (b+d) ⊆ Icc 0 (b+d) := Icc_subset_Icc_left hb.le
  have hPos (x : ℝ) (hx : x ∈ Icc b (b+d)) : 0 < x := hb.trans_le hx.1
  have hContF : ContinuousOn F (Icc b (b+d)) := fun x hx =>
    (hF.1 x (hInside hx)).continuousAt.continuousWithinAt
  have hContDF : ContinuousOn (deriv F) (Icc b (b+d)) := fun x hx =>
    ((hF.1 x (hInside hx)).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hContE : ContinuousOn E (Icc b (b+d)) :=
    ((hF.2.2.mono hInside).pow 2).add ((hContDF.pow 2).add
      ((hContF.div continuousOn_id fun x hx => (hPos x hx).ne').pow 2 |>.const_mul ((n:ℝ)*(n+1))))
  have hContX : Continuous X := continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  have hComp : IntervalIntegrable (fun y => E (X y)) volume 0 1 :=
    (hContE.comp hContX.continuousOn hMaps).intervalIntegrable_of_Icc zero_le_one
  have hIntIn : IntervalIntegrable E volume 0 b := (collarDensity_integrable hFull n hF).mono_set (by
    rw [uIcc_of_le hb.le, uIcc_of_le hFull.le]
    exact Icc_subset_Icc_right hStep)
  have hIntOut : IntervalIntegrable E volume b (b+d) := hContE.intervalIntegrable_of_Icc hStep
  have hIn : (∫ x in (0:ℝ)..b, E x) = stationCapData b n f p := by
    apply intervalIntegral.integral_congr_Ioo_of_le hb.le
    intro x hx
    have hEq : F =ᶠ[𝓝 x] f := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
      exact (hInner z hz).1
    change (P x)^2 + Area.Cone.degreeDensity n F x = (p x)^2 + Area.Cone.degreeDensity n f x
    rw [Area.Cone.degreeDensity, Area.Cone.degreeDensity, (hInner x hx).1, (hInner x hx).2, hEq.deriv_eq]
  have hOut : (∫ x in b..b+d, E x) = d * ∫ y in (0:ℝ)..1, E (X y) := by
    have he : X = fun y => (b+d)-d*y := by funext y; dsimp only [X]; ring
    simp only [he]
    rw [intervalIntegral.integral_comp_sub_mul E hd.ne']
    simp only [mul_one, mul_zero, add_sub_cancel_right, sub_zero, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hd.ne', one_mul]
  have hIntH : IntervalIntegrable H volume 0 1 := collarDensity_integrable one_pos m hg
  obtain ⟨hDeriv, hQuot, hHardy⟩ := stationCap_hardy one_pos hg.1 hg.2.1
  have hIntG : IntervalIntegrable (fun y => (g y)^2) volume 0 1 :=
    ((show ContinuousOn g (Icc (0:ℝ) 1) from fun y hy =>
      (hg.1 y hy).continuousAt.continuousWithinAt).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hDerivLe : (∫ y in (0:ℝ)..1, (deriv g y)^2) ≤ V := by
    apply intervalIntegral.integral_mono zero_le_one hDeriv hIntH
    intro y
    change (deriv g y)^2 ≤ (q y)^2 + ((deriv g y)^2 + (m:ℝ)*(m+1)*(g y/y)^2)
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hG : (∫ y in (0:ℝ)..1, (g y)^2) ≤ 4*V :=
    (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hIntG hQuot
      (fun _ hy => collarSq_le hy)).trans (hHardy.trans (mul_le_mul_of_nonneg_left hDerivLe (by norm_num)))
  have hCompBound : (∫ y in (0:ℝ)..1, E (X y)) ≤ (A+4*B)*V := by
    calc
      _ ≤ ∫ y in (0:ℝ)..1, A*H y+B*(g y)^2 :=
        intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hComp
          ((hIntH.const_mul A).add (hIntG.const_mul B))
          (collarPush_density hb hbInv hd hdInv hmn hw hw₁ hC hg hF hOuter)
      _ = A*V + B*(∫ y in (0:ℝ)..1, (g y)^2) := by
        rw [intervalIntegral.integral_add (hIntH.const_mul A) (hIntG.const_mul B)]
        simp only [intervalIntegral.integral_const_mul, H, V, stationCapData, collarDensity]
      _ ≤ A*V + B*(4*V) := add_le_add_right (mul_le_mul_of_nonneg_left hG hB) _
      _ = _ := by ring
  have hV₀ : 0 ≤ V := intervalIntegral.integral_nonneg_of_forall zero_le_one (collarDensity_nonneg m g q)
  have hResult : stationCapData (b+d) n F P ≤ stationCapData b n f p + D*(A+4*B)*V := by
    change (∫ x in (0:ℝ)..b+d, E x) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hIntIn hIntOut, hIn, hOut]
    apply add_le_add_right
    exact (mul_le_mul_of_nonneg_left hCompBound hd.le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hdD (by positivity))
  let J := ‖stationCutMode b n f p‖^2
  let L := ‖stationCutMode 1 m g q‖^2
  have hJ : stationCapData b n f p ≤ J := (stationCutMode_bound hb n hf).1
  have hL : V ≤ L := (stationCutMode_bound one_pos m hg).1
  have hCompare : stationCapData (b+d) n F P ≤ (1+D*(A+4*B))*(J+L) := by
    calc
      _ ≤ J + D*(A+4*B)*L := hResult.trans
        (add_le_add hJ (mul_le_mul_of_nonneg_left hL (by positivity)))
      _ ≤ _ := by
        have hL₀ : 0 ≤ L := sq_nonneg _
        have hProduct : 0 ≤ D*(A+4*B)*J := by positivity
        nlinarith only [hL₀, hProduct]
  calc
    _ ≤ 5 * stationCapData (b+d) n F P := (stationCutMode_bound hFull n hF).2
    _ ≤ K * (J+L) := by
      rw [show K = 5*(1+D*(A+4*B)) from rfl, mul_assoc]
      exact mul_le_mul_of_nonneg_left hCompare (by norm_num)

end QG.Scalar.Measurements.Stations
