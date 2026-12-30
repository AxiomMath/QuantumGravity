import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingInvariant
import QG.Canonical.Faces
import Mathlib.Analysis.ODE.Gronwall

/-! Fixed positive-time clearances about the central grazing ray. -/

noncomputable section
open Set Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel QG.Canonical

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The inward radial face and the full radial ADM symbol on one common
annulus of the given predicted diamond. -/
structure PilotGrazingChart {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b : ℝ} {z : Label} (G : Canonical.Null.Diamond e b z) where
  T : ℝ
  lo : ℝ
  hi : ℝ
  A : ℝ
  M : ℝ
  v : ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ
  R : ℝ → ℝ
  time_pos : 0 < T
  radius_pos : 0 < lo
  lip_nonneg : 0 ≤ A
  speed_nonneg : 0 ≤ M
  initial_face : R 0 = b
  face : ∀ t ∈ Icc 0 T, ∃ r ∈ Ioc 0 G.rim, G.q (0,r) = (t,R t)
  face_ode : ∀ t ∈ Icc 0 T, HasDerivAt R (-(v t (R t) + V t (R t))) t
  radial_symbol : ∀ t ∈ Icc 0 T, ∀ y : Space3, ‖y‖ ∈ Ioo lo hi →
    ∀ p, ScalarModel.Stations.coneFrequency G.g t y p = pilotRadialCone v V t y p
  radial_smooth : ∀ t ∈ Icc 0 T, ∀ r ∈ Ioo lo hi,
    DifferentiableAt ℝ (v t) r ∧ DifferentiableAt ℝ (V t) r
  speed : ∀ t ∈ Icc 0 T, ∀ r ∈ Ioo lo hi, |v t r| ≤ M
  inward_lip : ∀ t ∈ Icc 0 T, ∀ r ∈ Ioo lo hi,
    |(v t r + V t r) - (v t (R t) + V t (R t))| ≤ A * |R t - r|

private theorem short_interval {T lo A M B depth radius : ℝ}
    (hT : 0 < T) (hlo : 0 < lo) (hM : 0 ≤ M) (hd : 0 < depth) (hO : 0 < radius) :
    ∃ τ > 0, τ ≤ T ∧ (M / lo) * τ ≤ radius / 2 ∧
      ∀ t ∈ Icc 0 τ, gronwallBound 0 A (A * depth + B) t ≤ depth / 2 := by
  have hG : Continuous (gronwallBound 0 A (A * depth + B)) := by
    by_cases hA : A = 0
    · rw [hA, gronwallBound_K0]
      fun_prop
    · rw [gronwallBound_of_K_ne_0 hA]
      fun_prop
  obtain ⟨δ, hδ, hNear⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hG) 0
    (show gronwallBound 0 A (A * depth + B) 0 < depth / 2 by
      rw [gronwallBound_x0]; positivity)
  let τ := min T (min (δ / 2) (radius / (2 * (M / lo + 1))))
  have hτ : 0 < τ := lt_min hT (lt_min (half_pos hδ) (div_pos hO (by positivity)))
  have hτδ : τ ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτO : τ ≤ radius / (2 * (M / lo + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hRate := (le_div_iff₀ (by positivity : 0 < 2 * (M / lo + 1))).mp hτO
  refine ⟨τ, hτ, min_le_left _ _, by nlinarith, ?_⟩
  intro t ht
  have hBall : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans hτδ).trans_lt (half_lt_self hδ)
  exact le_of_lt (hNear hBall)

private theorem short_gap {T A B D n : ℝ} (hn : 0 < n) (hD : 0 < D) (hA : 0 ≤ A)
    {f f' : ℝ → ℝ} (hzero : f 0 = D / n)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Icc 0 T, |f' t| ≤ A * |f t| + B / n)
    (hG : ∀ t ∈ Icc 0 T, gronwallBound 0 A (A * D + B) t ≤ D / 2) :
    ∀ t ∈ Icc 0 T, D / (2 * n) ≤ f t ∧ f t ≤ 2 * D / n := by
  let g (t : ℝ) := n * f t - D
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt g (n * f' t) t :=
    ((hderiv t ht).const_mul n).sub_const D
  have hg₀ : g 0 = 0 := by
    dsimp only [g]
    rw [hzero]
    field_simp
    ring
  have hscaled (t : ℝ) (ht : t ∈ Ico 0 T) : ‖n * f' t‖ ≤ A * ‖g t‖ + (A * D + B) := by
    have h := mul_le_mul_of_nonneg_left (hbound t (Ico_subset_Icc_self ht)) hn.le
    have hnD : n * (B / n) = B := by field_simp
    have hdiff : n * |f t| ≤ |g t| + D := by
      rw [← abs_of_pos hn, ← abs_mul, show n * f t = g t + D by dsimp only [g]; ring]
      simpa only [abs_of_pos hD] using abs_add_le (g t) D
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hn]
    calc
      n * |f' t| ≤ A * (n * |f t|) + B := by
        rwa [mul_add, hnD, mul_left_comm] at h
      _ ≤ A * (|g t| + D) + B := by gcongr
      _ = _ := by ring
  have hG' := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show ‖g 0‖ ≤ 0 by simp [hg₀]) hscaled
  intro t ht
  have hd := (hG' t ht).trans (by simpa only [sub_zero] using hG t ht)
  rw [Real.norm_eq_abs, abs_le] at hd
  dsimp only [g] at hd
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < 2 * n)]
    linarith only [hd.1]
  · rw [le_div_iff₀ hn]
    linarith only [hd.2, hD]

private theorem normalized_tangent {y p : Space3} (hy : y ≠ 0) (hp : p ≠ 0) :
    (‖grazingAngularPart y p‖ / ‖p‖) ^ 2 =
      1 - (⟪grazingUnitRadius y, p⟫_ℝ / ‖p‖) ^ 2 := by
  rw [div_pow, grazingAngularPart_norm_sq hy, div_pow]
  field_simp [norm_ne_zero_iff.mpr hp]

private theorem tangent_bound {b lo m K s : ℝ} {y₀ p₀ y p : Space3}
    (hlo : 0 < lo) (hm : 0 < m) (hK : 0 < K) (hs : 0 ≤ s)
    (hy₀ : y₀ ≠ 0) (hb : ‖y₀‖ ≤ b) (hp₀ : ‖p₀‖ = K) (hy : lo ≤ ‖y‖)
    (hp : m * K ≤ ‖p‖)
    (hInit : 1 - (⟪y₀, p₀⟫_ℝ / (‖y₀‖ * K)) ^ 2 = s)
    (hCons : pilotGrazingMomentumSq y p = pilotGrazingMomentumSq y₀ p₀) :
    (‖grazingAngularPart y p‖ / ‖p‖) ^ 2 ≤ (b / (lo * m)) ^ 2 * s := by
  have hy' := norm_pos_iff.mp (hlo.trans_le hy)
  have hp' := (mul_pos hm hK).trans_le hp
  have hp₀' := norm_pos_iff.mp (hp₀.symm ▸ hK)
  have hScale : (lo * m * K) ^ 2 ≤ (‖y‖ * ‖p‖) ^ 2 := by
    rw [show lo * m * K = lo * (m * K) by ring]
    gcongr
  have hEq : (‖y‖ * ‖p‖) ^ 2 * (‖grazingAngularPart y p‖ / ‖p‖) ^ 2 =
      pilotGrazingMomentumSq y p := by
    rw [pilotGrazingMomentumSq_eq hy']
    field_simp [hp'.ne']
  have h₀ : pilotGrazingMomentumSq y₀ p₀ ≤ (b * K) ^ 2 * s := by
    rw [pilotGrazingMomentumSq_sine hy₀ hp₀', hp₀, hInit]
    gcongr
  have h := (mul_le_mul_of_nonneg_right hScale (sq_nonneg (‖grazingAngularPart y p‖ / ‖p‖))).trans
    (show _ ≤ (b * K) ^ 2 * s by rwa [hEq, hCons])
  apply (mul_le_mul_iff_of_pos_left (show 0 < (lo * m * K) ^ 2 by positivity)).mp
  convert h using 1
  field_simp

/-- Uniform core of the first two grazing endpoint windows. All motion is on the
canonical predicted ray. The comparison constants and positive interval precede
the resolution and carrier. The fixed disk-ball radius is half the disk radius. -/
theorem pilotGrazing_ray_margin {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {b : ℝ} {z : Label} {G : Canonical.Null.Diamond e b z}
    (J : PilotGrazingChart G) (D : PilotSettings.Design) (O : ScalarModel.Null.Disk)
    {m : ℝ} (hm : 0 < m) :
    let S := (b / (J.lo * m)) ^ 2 * D.grazingSine ^ 2
    ∃ τ > 0, τ ≤ J.T ∧ ∀ {N : ℕ} {K : ℝ}, max 1 (2 * S) ≤ (N : ℝ) → 0 < K →
      ∀ {y p : ℝ → Space3}, ScalarModel.Stations.ray G.g 0 J.T y p →
      (∀ t ∈ Icc 0 J.T, ‖y t‖ ∈ Ioo J.lo J.hi ∧ m * K ≤ ‖p t‖) →
      (b - ‖y 0‖ = D.depth / N) → ‖p 0‖ = K → ⟪y 0, p 0⟫_ℝ < 0 →
      (1 - (⟪y 0, p 0⟫_ℝ / (‖y 0‖ * K)) ^ 2 = D.grazingSine ^ 2 / N) →
      StationPlacement.direction (y 0) = O.center →
      ∀ t ∈ Icc 0 τ,
        D.depth / (2 * N) ≤ J.R t - ‖y t‖ ∧ J.R t - ‖y t‖ ≤ 2 * D.depth / N ∧
        ⟪y t, p t⟫_ℝ < 0 ∧
        dist (StationPlacement.direction (y t)) O.center ≤ (J.M / J.lo) * Real.sqrt (S / N) * t ∧
        Metric.ball (StationPlacement.direction (y t)) (O.radius / 2) ⊆ O.region := by
  let S := (b / (J.lo * m)) ^ 2 * D.grazingSine ^ 2
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hD := D.depthPositive
  obtain ⟨τ, hτ, hτT, hτO, hτG⟩ := short_interval (A := J.A) (B := J.M * S)
    J.time_pos J.radius_pos J.speed_nonneg hD O.small.1
  refine ⟨τ, hτ, hτT, ?_⟩
  intro N K hN hK y p hray hAnn hDepth hK₀ hIn hSine hCenter
  have hN' : 0 < (N : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hN)
  have hSmall : S / N < 1 := by
    have h := (le_max_right 1 (2 * S)).trans hN
    rw [div_lt_iff₀ hN', one_mul]
    linarith
  have hzero : (0 : ℝ) ∈ Icc 0 J.T := ⟨le_rfl,J.time_pos.le⟩
  have hy (t : ℝ) (ht : t ∈ Icc 0 J.T) : y t ≠ 0 :=
    norm_pos_iff.mp (J.radius_pos.trans (hAnn t ht).1.1)
  have hCons := pilotGrazing_ray_momentumSq hray J.radius_pos.le J.radial_symbol
    (fun t ht => (hAnn t ht).1) (fun t ht => J.radial_smooth t ht _ (hAnn t ht).1)
  have hBound (t : ℝ) (ht : t ∈ Icc 0 J.T) :
      (‖grazingAngularPart (y t) (p t)‖ / ‖p t‖) ^ 2 ≤ S / N := by
    have hb₀ : ‖y 0‖ ≤ b := by linarith [div_nonneg hD.le hN'.le]
    have h := tangent_bound J.radius_pos hm hK
      (show 0 ≤ D.grazingSine ^ 2 / N by positivity) (hy 0 hzero) hb₀ hK₀
      (hAnn t ht).1.1.le (hAnn t ht).2 hSine (hCons t ht)
    simpa only [S, mul_div_assoc] using h
  have hNonzero (t : ℝ) (ht : t ∈ Icc 0 J.T) : ⟪y t,p t⟫_ℝ ≠ 0 := by
    intro h
    have hk := hBound t ht
    rw [normalized_tangent (hy t ht) (hray t ht).1, grazingUnitRadius, real_inner_smul_left,
      h, mul_zero, zero_div, (show (0 : ℝ) ^ 2 = 0 by norm_num), sub_zero] at hk
    exact (not_lt_of_ge hk) hSmall
  have hInward (t : ℝ) (ht : t ∈ Icc 0 J.T) : ⟪y t,p t⟫_ℝ < 0 := by
    by_contra! hOut
    have hCont : ContinuousOn (fun u => ⟪y u,p u⟫_ℝ) (Icc 0 t) := by
      apply ContinuousOn.inner
      · exact fun u hu => (hray u ⟨hu.1,hu.2.trans ht.2⟩).2.1.continuousAt.continuousWithinAt
      · exact fun u hu => (hray u ⟨hu.1,hu.2.trans ht.2⟩).2.2.continuousAt.continuousWithinAt
    obtain ⟨u, hu, hu₀⟩ := intermediate_value_Icc ht.1 hCont
      (show (0 : ℝ) ∈ Icc ⟪y 0,p 0⟫_ℝ ⟪y t,p t⟫_ℝ from ⟨hIn.le,hOut⟩)
    exact hNonzero u ⟨hu.1,hu.2.trans ht.2⟩ hu₀
  let ν (t : ℝ) := ⟪grazingUnitRadius (y t), p t⟫_ℝ / ‖p t‖
  have hAngle (t : ℝ) (ht : t ∈ Icc 0 J.T) : 0 ≤ 1 + ν t ∧ 1 + ν t ≤ S / N := by
    have hp' : 0 < ‖p t‖ := norm_pos_iff.mpr (hray t ht).1
    have hν : ν t ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hp'.le
      rw [grazingUnitRadius, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hInward t ht).le
    have hν' : -1 ≤ ν t := by
      dsimp only [ν]
      rw [le_div_iff₀ hp']
      have hC := neg_le_of_abs_le (abs_real_inner_le_norm (grazingUnitRadius (y t)) (p t))
      rw [grazingUnitRadius_norm (hy t ht), one_mul] at hC
      simpa only [neg_one_mul] using hC
    have hB := hBound t ht
    rw [normalized_tangent (hy t ht) (hray t ht).1] at hB
    change 1 - ν t ^ 2 ≤ S / N at hB
    have hPlus : 0 ≤ 1 + ν t := by linarith
    have hProd := mul_nonneg (neg_nonneg.mpr hν) hPlus
    exact ⟨hPlus, by nlinarith only [hProd, hB]⟩
  let f (t : ℝ) := J.R t - ‖y t‖
  let f' (t : ℝ) := (J.v t ‖y t‖ + J.V t ‖y t‖) -
    (J.v t (J.R t) + J.V t (J.R t)) - J.v t ‖y t‖ * (1 + ν t)
  let u (t : ℝ) := (J.v t ‖y t‖ / (‖y t‖ * ‖p t‖)) • grazingAngularPart (y t) (p t)
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 J.T) :
      HasDerivAt f (f' t) t ∧ HasDerivAt (fun t => StationPlacement.direction (y t)) (u t) t := by
    obtain ⟨hv,hV⟩ := J.radial_smooth t ht _ (hAnn t ht).1
    obtain ⟨hd, _⟩ := pilotGrazing_ray_equations hray J.radial_symbol ht (hy t ht) (hAnn t ht).1 hv hV
    obtain ⟨hRad, hAng⟩ := pilotGrazing_radial_angular_deriv (hy t ht) (hray t ht).1 hd
    exact ⟨((J.face_ode t ht).sub hRad).congr_deriv (by dsimp only [f', ν]; ring), hAng⟩
  have hGapRate (t : ℝ) (ht : t ∈ Icc 0 J.T) :
      |f' t| ≤ J.A * |f t| + (J.M * S) / N := by
    obtain ⟨ha,ha'⟩ := hAngle t ht
    have hLip := J.inward_lip t ht _ (hAnn t ht).1
    have hSpeed := J.speed t ht _ (hAnn t ht).1
    dsimp only [f', f]
    calc
      _ ≤ |(J.v t ‖y t‖ + J.V t ‖y t‖) - (J.v t (J.R t) + J.V t (J.R t))| +
        |J.v t ‖y t‖ * (1 + ν t)| := abs_sub _ _
      _ ≤ J.A * |J.R t - ‖y t‖| + J.M * (S / N) := by
        rw [abs_mul, abs_of_nonneg ha]
        exact add_le_add hLip (mul_le_mul hSpeed ha' ha J.speed_nonneg)
      _ = _ := by ring
  have hAngularRate (t : ℝ) (ht : t ∈ Icc 0 J.T) :
      ‖u t‖ ≤ (J.M / J.lo) * Real.sqrt (S / N) := by
    have hr : 0 < ‖y t‖ := norm_pos_iff.mpr (hy t ht)
    have hp : 0 < ‖p t‖ := norm_pos_iff.mpr (hray t ht).1
    have hV := J.speed t ht _ (hAnn t ht).1
    have hΘ : ‖grazingAngularPart (y t) (p t)‖ / ‖p t‖ ≤ Real.sqrt (S / N) := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (div_nonneg hS hN'.le)]
      exact hBound t ht
    have hSpeed : |J.v t ‖y t‖| / ‖y t‖ ≤ J.M / J.lo :=
      (div_le_div_of_nonneg_right hV hr.le).trans
        (div_le_div_of_nonneg_left J.speed_nonneg J.radius_pos (hAnn t ht).1.1.le)
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hr hp)]
    calc
      _ = |J.v t ‖y t‖| / ‖y t‖ * (‖grazingAngularPart (y t) (p t)‖ / ‖p t‖) := by
        field_simp
      _ ≤ _ := mul_le_mul hSpeed hΘ (by positivity) (div_nonneg J.speed_nonneg J.radius_pos.le)
  have hST : Icc (0 : ℝ) τ ⊆ Icc 0 J.T := Icc_subset_Icc_right hτT
  have hGap := short_gap hN' hD J.lip_nonneg
    (show f 0 = D.depth / N by dsimp only [f]; rwa [J.initial_face])
    (fun t ht => (hDeriv t (hST ht)).1) (fun t ht => hGapRate t (hST ht)) hτG
  have hAng := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hDeriv t (hST ht)).2.hasDerivWithinAt)
    (fun t ht => hAngularRate t (hST (Ico_subset_Icc_self ht)))
  intro t ht
  have hDist : dist (StationPlacement.direction (y t)) O.center ≤
      (J.M / J.lo) * Real.sqrt (S / N) * t := by
    simpa only [dist_eq_norm, ← hCenter, sub_zero] using hAng t ht
  have hΘ : Real.sqrt (S / N) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hSmall.le
  refine ⟨(hGap t ht).1, (hGap t ht).2, hInward t (hST ht), hDist, ?_⟩
  intro q hq
  rw [ScalarModel.Null.Disk.region, Metric.mem_ball]
  have hClose : dist (StationPlacement.direction (y t)) O.center ≤ O.radius / 2 :=
    hDist.trans ((mul_le_mul_of_nonneg_right (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hΘ
        (div_nonneg J.speed_nonneg J.radius_pos.le)) ht.1).trans
      ((mul_le_mul_of_nonneg_left ht.2 (div_nonneg J.speed_nonneg J.radius_pos.le)).trans hτO))
  have hq' := Metric.mem_ball.mp hq
  linarith [dist_triangle q (StationPlacement.direction (y t)) O.center]

end QG.Scalar.Laboratory.NativePilotAdmission
