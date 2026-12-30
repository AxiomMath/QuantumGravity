import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRemainder
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialError

/-! Pointwise and radial expansion of the original signed focusing density. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

private theorem norm_le_of_second_order {E : Type*} [SeminormedAddCommGroup E]
    {x y : E} {r M D : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hD : 0 ≤ D)
    (hy : ‖y‖ ≤ M * r) (hxy : ‖x - y‖ ≤ D * r^2) :
    ‖x‖ ≤ (M + D) * r := by
  have hr₂ : r^2 ≤ r := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  calc
    ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ D * r^2 + M * r := add_le_add hxy hy
    _ ≤ D * r + M * r := add_le_add (mul_le_mul_of_nonneg_left hr₂ hD) le_rfl
    _ = (M + D) * r := by ring

private theorem norm_square_error {E : Type*} [NonUnitalSeminormedRing E]
    {x y : E} {r M D : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hD : 0 ≤ D)
    (hy : ‖y‖ ≤ M * r) (hxy : ‖x - y‖ ≤ D * r^2) :
    ‖x * x - y * y‖ ≤ D * (2 * M + D) * r^3 := by
  have hx := norm_le_of_second_order hr hr₁ hD hy hxy
  rw [show x * x - y * y = (x - y) * x + y * (x - y) by noncomm_ring]
  calc
    _ ≤ ‖(x - y) * x‖ + ‖y * (x - y)‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ * ‖x‖ + ‖y‖ * ‖x - y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ D * r^2 * ((M + D) * r) + M * r * (D * r^2) :=
      add_le_add (mul_le_mul hxy hx (norm_nonneg _) (mul_nonneg hD (sq_nonneg r)))
        (mul_le_mul hy hxy (norm_nonneg _) ((norm_nonneg _).trans hy))
    _ = _ := by ring

private theorem abs_trace_le (A : Mat3) : |A.trace| ≤ 3 * ‖A‖ := by
  have hEntry (i : Axis) : ‖A i i‖ ≤ ‖A‖ :=
    (PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 (A i)) i).trans
      (PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 (fun j : Axis => WithLp.toLp 2 (A j))) i)
  rw [← Real.norm_eq_abs, Matrix.trace]
  calc
    _ ≤ ∑ i : Axis, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Axis, ‖A‖ := Finset.sum_le_sum fun i _ => hEntry i
    _ = _ := by simp [Axis]

/-- The quadratic coefficient at the round screen, with the original
scalar normalization and the original inverse-shape trace normalization. -/
def rayFocusingQuadratic (c : Constants) (s : ℝ) (A : Mat3) : ℝ :=
  s^2 + (A * A).trace / c.kappa^2

/-- A uniform size bound for the leading coefficient. -/
theorem rayFocusingQuadratic_abs_le (c : Constants) {s Ms MA : ℝ} {A : Mat3}
    (hs : |s| ≤ Ms) (hA : ‖A‖ ≤ MA) :
    |rayFocusingQuadratic c s A| ≤ Ms^2 + 3 * MA^2 / c.kappa^2 := by
  have hTrace : |(A * A).trace| ≤ 3 * MA^2 := by
    calc
      _ ≤ 3 * ‖A * A‖ := abs_trace_le _
      _ ≤ 3 * (‖A‖ * ‖A‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
      _ ≤ 3 * MA^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hA hA (norm_nonneg _) ((norm_nonneg _).trans hA)) (by norm_num)
  unfold rayFocusingQuadratic
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg s), abs_div, abs_of_nonneg (sq_nonneg c.kappa)]
  exact add_le_add (by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2)
    (div_le_div_of_nonneg_right hTrace (sq_nonneg _))

set_option maxHeartbeats 500000 in
/-- On a signed ray, the scalar and matrix derivative errors give the cubic
remainder of the literal focusing density. All matrix norms are Frobenius. -/
theorem rayFocusingDensity_error (c : Constants) (g : Metric4) (φ : Function4)
    (U : Rays) (n : Space3) (t : ℝ) {a s Ms MA Ds DA DI : ℝ} {A : Mat3}
    (ha : |a| ≤ 1) (hDs : 0 ≤ Ds) (hDA : 0 ≤ DA) (hDI : 0 ≤ DI)
    (hs : |s| ≤ Ms) (hA : ‖A‖ ≤ MA)
    (hScalar : |deriv (φ ∘ U n) t - a * s| ≤ Ds * |a|^2)
    (hShape : ‖deriv (shape g U n) t - a • A‖ ≤ DA * |a|^2)
    (hInv : ‖(shape g U n t)⁻¹ - 1‖ ≤ DI * |a|) :
    let E := DA + DI * (MA + DA)
    |rayFocusingDensity c g φ U n t - a^2 * rayFocusingQuadratic c s A| ≤
      (Ds * (2 * Ms + Ds) + 3 * (E * (2 * MA + E)) / c.kappa^2) * |a|^3 := by
  let r := |a|
  let p := deriv (φ ∘ U n) t
  let T := deriv (shape g U n) t
  let V := (shape g U n t)⁻¹
  let E := DA + DI * (MA + DA)
  change |rayFocusingDensity c g φ U n t - a^2 * rayFocusingQuadratic c s A| ≤ _
  have hr : 0 ≤ r := abs_nonneg a
  have hMA : 0 ≤ MA := (norm_nonneg _).trans hA
  have hE : 0 ≤ E := add_nonneg hDA (mul_nonneg hDI (add_nonneg hMA hDA))
  have hScalarMain : ‖a * s‖ ≤ Ms * r := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm Ms r]
    exact mul_le_mul_of_nonneg_left hs hr
  have hScalarSq : |p^2 - a^2 * s^2| ≤ Ds * (2 * Ms + Ds) * r^3 := by
    simpa only [Real.norm_eq_abs, show p * p - (a*s) * (a*s) = p^2 - a^2*s^2 by ring] using
      norm_square_error hr ha hDs hScalarMain (show ‖p - a*s‖ ≤ Ds*r^2 by
        rwa [Real.norm_eq_abs])
  have hShapeMain : ‖a • A‖ ≤ MA * r := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm MA r]
    exact mul_le_mul_of_nonneg_left hA hr
  have hT : ‖T‖ ≤ (MA + DA) * r := norm_le_of_second_order hr ha hDA hShapeMain hShape
  have hVT : ‖V * T - a • A‖ ≤ E * r^2 := by
    have hId : V * T - a • A = (T - a • A) + (V - 1) * T := by noncomm_ring
    rw [hId]
    calc
      _ ≤ ‖T - a • A‖ + ‖(V - 1) * T‖ := norm_add_le _ _
      _ ≤ ‖T - a • A‖ + ‖V - 1‖ * ‖T‖ := add_le_add le_rfl (norm_mul_le _ _)
      _ ≤ DA * r^2 + (DI * r) * ((MA + DA) * r) :=
        add_le_add hShape (mul_le_mul hInv hT (norm_nonneg _) (mul_nonneg hDI hr))
      _ = E * r^2 := by dsimp [E]; ring
  have hTraceId : ((V*T) * (V*T) - (a • A) * (a • A)).trace =
      ((V*T) * (V*T)).trace - a^2 * (A*A).trace := by
    rw [Matrix.trace_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    simp [pow_two, smul_eq_mul]
  have hTraceSq : |((V*T) * (V*T)).trace - a^2 * (A*A).trace| ≤ 3 * (E * (2*MA + E)) * r^3 := by
    rw [← hTraceId]
    calc
      _ ≤ 3 * ‖(V*T) * (V*T) - (a • A) * (a • A)‖ := abs_trace_le _
      _ ≤ 3 * (E * (2*MA + E) * r^3) :=
        mul_le_mul_of_nonneg_left (norm_square_error hr ha hE hShapeMain hVT) (by norm_num)
      _ = _ := by ring
  have hExact : rayFocusingDensity c g φ U n t - a^2 * rayFocusingQuadratic c s A =
      (p^2 - a^2 * s^2) + (((V*T) * (V*T)).trace - a^2 * (A*A).trace) / c.kappa^2 := by
    unfold rayFocusingDensity rayFocusingQuadratic
    change p^2 + (V*T*V*T).trace / c.kappa^2 -
      a^2 * (s^2 + (A*A).trace / c.kappa^2) = _
    rw [show V*T*V*T = (V*T)*(V*T) by noncomm_ring]
    ring
  rw [hExact]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_nonneg (sq_nonneg c.kappa)]
  calc
    _ ≤ Ds * (2 * Ms + Ds) * r^3 + (3 * (E * (2*MA + E)) * r^3) / c.kappa^2 :=
      add_le_add hScalarSq (div_le_div_of_nonneg_right hTraceSq (sq_nonneg _))
    _ = _ := by ring

private theorem focusing_radius_stress_error_of_linear
    {a t R P P₂ M C D E : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hR : |R| ≤ M) (hR₁ : |R - t| ≤ D * |a|) (hP₂ : |P₂| ≤ E)
    (hP : |P - a^2 * P₂| ≤ C * |a|^3) :
    |R * P - a^2 * (t * P₂)| ≤ (M * C + D * E) * |a|^3 := by
  rw [show R * P - a^2 * (t * P₂) = R * (P - a^2 * P₂) + (R - t) * (a^2 * P₂) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul R, abs_mul (R - t), abs_mul (a^2), abs_pow]
  calc
    _ ≤ M * (C * |a|^3) + (D * |a|) * (|a|^2 * E) :=
      add_le_add (mul_le_mul hR hP (abs_nonneg _) hM)
        (mul_le_mul hR₁ (mul_le_mul_of_nonneg_left hP₂ (sq_nonneg _)) (by positivity)
          (mul_nonneg hD (abs_nonneg _)))
    _ = _ := by ring

/-- Multiplication by the actual affine radius gives the quadratic
coefficient with its flat affine radial weight. A first-order bound
on the radius difference is sufficient for the cubic remainder. -/
theorem rayFocusingWeightedDensity_error (c : Constants) (g : Metric4) (φ : Function4)
    (U : Rays) (n : Space3) {b t a s Ms MA Ds DA DI DR : ℝ} {A : Mat3}
    (ht : t ∈ Icc 0 b)
    (ha : |a| ≤ 1) (hDs : 0 ≤ Ds) (hDA : 0 ≤ DA) (hDI : 0 ≤ DI) (hDR : 0 ≤ DR)
    (hs : |s| ≤ Ms) (hA : ‖A‖ ≤ MA)
    (hScalar : |deriv (φ ∘ U n) t - a * s| ≤ Ds * |a|^2)
    (hShape : ‖deriv (shape g U n) t - a • A‖ ≤ DA * |a|^2)
    (hInv : ‖(shape g U n t)⁻¹ - 1‖ ≤ DI * |a|)
    (hRadius : |Real.sqrt (radiusSq g U t n) - t| ≤ DR * |a|) :
    let E := DA + DI * (MA + DA)
    let C := Ds * (2 * Ms + Ds) + 3 * (E * (2 * MA + E)) / c.kappa^2
    let N := Ms^2 + 3 * MA^2 / c.kappa^2
    |Real.sqrt (radiusSq g U t n) * rayFocusingDensity c g φ U n t -
      a^2 * (t * rayFocusingQuadratic c s A)| ≤ ((b + DR) * C + DR * N) * |a|^3 := by
  have hM : 0 ≤ b + DR := add_nonneg (ht.1.trans ht.2) hDR
  have hR : |Real.sqrt (radiusSq g U t n)| ≤ b + DR := by
    let R := Real.sqrt (radiusSq g U t n)
    calc
      |R| = |(R - t) + t| := by rw [sub_add_cancel]
      _ ≤ |R - t| + |t| := abs_add_le _ _
      _ ≤ DR * |a| + t := by rw [abs_of_nonneg ht.1]; exact add_le_add hRadius le_rfl
      _ ≤ DR * 1 + b := add_le_add (mul_le_mul_of_nonneg_left ha hDR) ht.2
      _ = b + DR := by ring
  exact focusing_radius_stress_error_of_linear hM hDR hR hRadius
    (rayFocusingQuadratic_abs_le c hs hA)
    (rayFocusingDensity_error c g φ U n t ha hDs hDA hDI hs hA hScalar hShape hInv)

/-- Keep the exact kernel of the original Volterra identity. Its mass
is the coefficient `b² / 2` in the cubic radial remainder. -/
theorem rayFocusingRadial_error (c : Constants) (g : Metric4) (φ : Function4)
    (U : Rays) (n : Space3) (s : ℝ → ℝ) (A : ℝ → Mat3)
    {b a Ms MA Ds DA DI DR : ℝ} (hb : 0 ≤ b) (ha : |a| ≤ 1)
    (hDs : 0 ≤ Ds) (hDA : 0 ≤ DA) (hDI : 0 ≤ DI) (hDR : 0 ≤ DR)
    (hs : ∀ t ∈ Ioc 0 b, |s t| ≤ Ms) (hA : ∀ t ∈ Ioc 0 b, ‖A t‖ ≤ MA)
    (hScalar : ∀ t ∈ Ioc 0 b, |deriv (φ ∘ U n) t - a * s t| ≤ Ds * |a|^2)
    (hShape : ∀ t ∈ Ioc 0 b, ‖deriv (shape g U n) t - a • A t‖ ≤ DA * |a|^2)
    (hInv : ∀ t ∈ Ioc 0 b, ‖(shape g U n t)⁻¹ - 1‖ ≤ DI * |a|)
    (hRadius : ∀ t ∈ Ioc 0 b, |Real.sqrt (radiusSq g U t n) - t| ≤ DR * |a|) :
    let E := DA + DI * (MA + DA)
    let C := Ds * (2 * Ms + Ds) + 3 * (E * (2 * MA + E)) / c.kappa^2
    let N := Ms^2 + 3 * MA^2 / c.kappa^2
    let G := fun t => Real.sqrt (radiusSq g U t n) * rayFocusingDensity c g φ U n t
    let J := fun t => t * rayFocusingQuadratic c (s t) (A t)
    IntervalIntegrable (fun t => (b-t) * G t) volume 0 b →
    IntervalIntegrable (fun t => (b-t) * J t) volume 0 b →
      |(∫ t in (0 : ℝ)..b, (b-t) * G t) - a^2 * (∫ t in (0 : ℝ)..b, (b-t) * J t)| ≤
      (b^2 / 2) * ((b + DR) * C + DR * N) * |a|^3 := by
  intro E C N G J hG hJ
  apply focusing_radial_integral_error hb hG hJ
  intro t ht
  exact rayFocusingWeightedDensity_error c g φ U n ⟨ht.1.le, ht.2⟩ ha hDs hDA hDI hDR
    (hs t ht) (hA t ht) (hScalar t ht) (hShape t ht) (hInv t ht) (hRadius t ht)

/-- For a symmetric shape derivative, the trace in the quadratic coefficient
is its squared Frobenius norm. -/
theorem rayFocusingQuadratic_of_isSymm (c : Constants) (s : ℝ) {A : Mat3}
    (hA : A.IsSymm) : rayFocusingQuadratic c s A = s^2 + ‖A‖^2 / c.kappa^2 := by
  have hTrace : (A * A).trace = ‖A‖^2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [show A j i = A i j from congrFun (congrFun hA i) j, pow_two]
  simp only [rayFocusingQuadratic, hTrace]

/-- The coefficient of the radial integral is bounded uniformly along the ray. -/
theorem rayFocusingRadialQuadratic_abs_le (c : Constants) (s : ℝ → ℝ) (A : ℝ → Mat3)
    {b Ms MA : ℝ} (hb : 0 ≤ b)
    (hs : ∀ t ∈ Ioc 0 b, |s t| ≤ Ms) (hA : ∀ t ∈ Ioc 0 b, ‖A t‖ ≤ MA)
    (hInt : IntervalIntegrable (fun t => (b-t) * (t * rayFocusingQuadratic c (s t) (A t)))
      volume 0 b) :
    |∫ t in (0 : ℝ)..b, (b-t) * (t * rayFocusingQuadratic c (s t) (A t))| ≤
      (b^2 / 2) * (b * (Ms^2 + 3 * MA^2 / c.kappa^2)) := by
  have hZero : IntervalIntegrable (fun t : ℝ => (b-t) * 0) volume 0 b := by simp
  have hPoint (t : ℝ) (ht : t ∈ Ioc 0 b) :
      |t * rayFocusingQuadratic c (s t) (A t)| ≤ b * (Ms^2 + 3 * MA^2 / c.kappa^2) := by
    rw [abs_mul, abs_of_nonneg ht.1.le]
    exact mul_le_mul ht.2 (rayFocusingQuadratic_abs_le c (hs t ht) (hA t ht)) (abs_nonneg _) hb
  simpa only [mul_zero, intervalIntegral.integral_zero, sub_zero, abs_one, one_pow, mul_one] using
    focusing_radial_integral_error (a := 1) hb hInt hZero (fun t ht => by
      simpa only [mul_zero, sub_zero, abs_one, one_pow, mul_one] using hPoint t ht)

local instance focusingDensitySolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

/-- The original signed bundle has the geometric focusing remainder when its
ray derivatives and radius satisfy the displayed uniform bounds. The leading
angular integral is the radial quadratic coefficient with the original kernel. -/
theorem weakBundle_focusing_remainder_of_density_estimates {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (s : Angle → ℝ → ℝ) (A : Angle → ℝ → Mat3)
    {Ms MA Ds DA DI DR : ℝ}
    (hMs : 0 ≤ Ms) (hMA : 0 ≤ MA) (hDs : 0 ≤ Ds) (hDA : 0 ≤ DA)
    (hDI : 0 ≤ DI) (hDR : 0 ≤ DR)
    (hs : ∀ n t, t ∈ Ioc 0 I.B → |s n t| ≤ Ms)
    (hA : ∀ n t, t ∈ Ioc 0 I.B → ‖A n t‖ ≤ MA) :
    let y := toEnergy c f
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
    let φ := fun a : ℝ => scalarPath (e.flow (a • y))
    let R := fun a (n : Angle) t => Real.sqrt (radiusSq (g a) (U a) t n.val)
    let P := fun a (n : Angle) t => rayFocusingDensity c (g a) (φ a) (U a) n.val t
    let W := fun a n => ∫ t in (0 : ℝ)..I.B, (I.B-t) * R a n t * P a n t
    let J := fun n => ∫ t in (0 : ℝ)..I.B, (I.B-t) * (t * rayFocusingQuadratic c (s n t) (A n t))
    (∀ n, IntervalIntegrable
      (fun t => (I.B-t) * (t * rayFocusingQuadratic c (s n t) (A n t))) volume 0 I.B) →
    AEMeasurable J solid →
    I.B * (∫ n, J n ∂solid) = focus I Y →
    (∀ᶠ a in 𝓝 (0 : ℝ), ∀ n : Angle, ContDiffOn ℝ 2 (R a n) (Icc 0 I.B) ∧
      IntervalIntegrable (fun t => (I.B-t) * R a n t * P a n t) volume 0 I.B) →
    (∀ᶠ a in 𝓝 (0 : ℝ), AEMeasurable (W a) solid) →
    (∀ᶠ a in 𝓝 (0 : ℝ), ∀ n : Angle, ∀ t ∈ Ioc 0 I.B,
      |deriv (φ a ∘ U a n.val) t - a * s n t| ≤ Ds * |a|^2 ∧
      ‖deriv (shape (g a) (U a) n.val) t - a • A n t‖ ≤ DA * |a|^2 ∧
      ‖(shape (g a) (U a) n.val t)⁻¹ - 1‖ ≤ DI * |a| ∧
      |R a n t - t| ≤ DR * |a|) →
    ∃ K > (0 : ℝ), QG.Canonical.AreaSource.Remainder
      (QG.Canonical.Null.loss e I f U) (8 * Real.pi * c.G * focus I Y) K := by
  intro y g φ R P W J hJRad hJMeas hAngular hReg hWMeas hDeriv
  have hb : 0 < I.B := by unfold Band.B; linarith [I.inside.1, I.inside.2]
  let E := DA + DI * (MA + DA)
  let C := Ds * (2 * Ms + Ds) + 3 * (E * (2 * MA + E)) / c.kappa^2
  let N := Ms^2 + 3 * MA^2 / c.kappa^2
  let K := (I.B^2 / 2) * ((I.B + DR) * C + DR * N)
  let L := (I.B^2 / 2) * (I.B * N)
  have hK : 0 ≤ K := by dsimp [K, C, E, N]; positivity
  have hJBound (n : Angle) : |J n| ≤ L :=
    rayFocusingRadialQuadratic_abs_le c (s n) (A n) hb.le (hs n) (hA n) (hJRad n)
  have hJ : Integrable J solid := Integrable.of_bound hJMeas.aestronglyMeasurable L
    (ae_of_all solid fun n => by simpa only [Real.norm_eq_abs] using hJBound n)
  apply weakBundle_focusing_remainder hBundle hJ hAngular (C := K) (M := K + L) hK hReg
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, |a| ≤ 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)] with a ha
    exact abs_le.mpr ⟨ha.1.le, ha.2.le⟩
  filter_upwards [hNear, hReg, hWMeas, hDeriv] with a ha hRa hWa hDa
  have hExp (n : Angle) : |W a n - a^2 * J n| ≤ K * |a|^3 := by
    have hG : IntervalIntegrable (fun t => (I.B-t) * (R a n t * P a n t)) volume 0 I.B := by
      simpa only [← mul_assoc] using (hRa n).2
    have hW : (∫ t in (0 : ℝ)..I.B, (I.B-t) * (R a n t * P a n t)) = W a n := by
      simp only [W, mul_assoc]
    rw [← hW]
    exact rayFocusingRadial_error c (g a) (φ a) (U a) n.val (s n) (A n) hb.le ha hDs hDA hDI hDR
      (hs n) (hA n) (fun t ht => (hDa n t ht).1) (fun t ht => (hDa n t ht).2.1)
      (fun t ht => (hDa n t ht).2.2.1) (fun t ht => (hDa n t ht).2.2.2) hG (hJRad n)
  have hSize (n : Angle) : |W a n| ≤ (K + L) * |a|^2 := by
    have hPow : |a|^3 ≤ |a|^2 := by
      calc
        |a|^3 = |a|^2 * |a| := by ring
        _ ≤ |a|^2 * 1 := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
        _ = |a|^2 := mul_one _
    calc
      |W a n| = |(W a n - a^2 * J n) + a^2 * J n| := by rw [sub_add_cancel]
      _ ≤ |W a n - a^2 * J n| + |a^2 * J n| := abs_add_le _ _
      _ ≤ K * |a|^3 + |a|^2 * L := by
        rw [abs_mul, abs_pow]
        exact add_le_add (hExp n) (mul_le_mul_of_nonneg_left (hJBound n) (sq_nonneg _))
      _ ≤ K * |a|^2 + |a|^2 * L := add_le_add (mul_le_mul_of_nonneg_left hPow hK) le_rfl
      _ = (K + L) * |a|^2 := by ring
  have hWI : Integrable (W a) solid := Integrable.of_bound hWa.aestronglyMeasurable ((K + L) * |a|^2)
    (ae_of_all solid fun n => by simpa only [Real.norm_eq_abs] using hSize n)
  have hWI₂ : Integrable (fun n => (W a n)^2) solid := by
    simpa only [pow_two] using hWI.bdd_mul hWa.aestronglyMeasurable
      (ae_of_all solid fun n => by simpa only [Real.norm_eq_abs] using hSize n)
  exact ⟨hWI, hWI₂, fun n => ⟨hExp n, hSize n⟩⟩

end QG.Scalar.Laboratory
