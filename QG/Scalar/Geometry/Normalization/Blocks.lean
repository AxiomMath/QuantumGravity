import QG.ScalarModel.Amplitudes
import QG.Boson.Boost
import QG.Boson.Products
import QG.Boson.TensorTests.Screen
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Finite rotation-stable spaces of annular projected coordinate polynomials. -/

noncomputable section
open QG.ScalarModel QG.Boson MeasureTheory Filter
open QG.Boson.TensorTests
open scoped InnerProductSpace ContDiff ComplexConjugate Topology

namespace QG.Scalar.Geometry

/-- A smooth radial cutoff on a compact annulus away from zero. -/
structure AnnularCutoff where
  profile : ℝ → ℝ
  smooth : ContDiff ℝ ∞ profile
  innerRadius : ℝ
  outerRadius : ℝ
  inner_pos : 0 < innerRadius
  inner_lt_outer : innerRadius < outerRadius
  vanishes : ∀ r, r ∉ Set.Icc innerRadius outerRadius → profile r = 0

abbrev Monomial (d : ℕ) := Fin d → Option Axis

/-- The factors indexed by `none` have degree zero. -/
def monomial {d : ℕ} (w : Monomial d) (k : Space3) : ℝ :=
  ∏ i, (w i).elim 1 (fun j => k j)

def polynomialGenerator {d : ℕ} (χ : AnnularCutoff) (w : Monomial d)
    (a : Component) : Amp :=
  fun k => (↑(χ.profile ‖k‖ * monomial w k) : ℂ) • screenCoordinate a k

def polynomialBlock (χ : AnnularCutoff) (d : ℕ) : Submodule ℂ Amp :=
  Submodule.span ℂ (Set.range fun wa : Monomial d × Component =>
    polynomialGenerator χ wa.1 wa.2)

theorem polynomialGenerator_mem {d : ℕ} (χ : AnnularCutoff) (w : Monomial d)
    (a : Component) : polynomialGenerator χ w a ∈ polynomialBlock χ d :=
  Submodule.subset_span ⟨(w, a), rfl⟩

instance (χ : AnnularCutoff) (d : ℕ) : FiniteDimensional ℂ (polynomialBlock χ d) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem polynomialGenerator_zero_of_outside {d : ℕ} (χ : AnnularCutoff)
    (w : Monomial d) (a : Component) {k : Space3}
    (hk : ‖k‖ ∉ Set.Icc χ.innerRadius χ.outerRadius) :
    polynomialGenerator χ w a k = 0 := by
  simp [polynomialGenerator, χ.vanishes _ hk]

private theorem monomial_smooth {d : ℕ} (w : Monomial d) :
    ContDiff ℝ ∞ (monomial w) := by
  apply contDiff_prod
  intro i _
  cases w i with
  | none => exact contDiff_const
  | some j => exact (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) j).contDiff

private theorem polynomialGenerator_smooth {d : ℕ} (χ : AnnularCutoff)
    (w : Monomial d) (a b : Component) :
    ContDiff ℝ ∞ (fun k => polynomialGenerator χ w a k b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show ‖(0 : Space3)‖ < χ.innerRadius by simpa using χ.inner_pos)] with k h
    exact congrFun (polynomialGenerator_zero_of_outside χ w a
      (fun hk => (not_le_of_gt h) hk.1)) b
  · have h : ContDiffAt ℝ ∞ (fun q : Space3 => χ.profile ‖q‖ * monomial w q) k :=
      (χ.smooth.contDiffAt.comp k (contDiffAt_norm ℝ hk)).mul (monomial_smooth w).contDiffAt
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k h).mul
      (contDiffAt_screenCoordinate a b hk)

private theorem polynomialGenerator_compact {d : ℕ} (χ : AnnularCutoff)
    (w : Monomial d) (a b : Component) :
    HasCompactSupport (fun k => polynomialGenerator χ w a k b) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : Space3) χ.outerRadius)
    Metric.isClosed_closedBall
  intro k hk
  have hk' : ¬ ‖k‖ ≤ χ.outerRadius := by simpa [Metric.mem_closedBall, dist_zero_right] using hk
  exact congrFun (polynomialGenerator_zero_of_outside χ w a (fun h => hk' h.2)) b

theorem polynomialGenerator_annular {d : ℕ} (χ : AnnularCutoff)
    (w : Monomial d) (a : Component) : Annular (polynomialGenerator χ w a) := by
  refine ⟨⟨fun b => (polynomialGenerator_smooth χ w a b).continuous.memLp_of_hasCompactSupport
    (polynomialGenerator_compact χ w a b), Eventually.of_forall fun k => ?_⟩,
    fun b m => (polynomialGenerator_smooth χ w a b).of_le (by simp),
    ⟨χ.innerRadius, χ.outerRadius, χ.inner_pos, χ.inner_lt_outer,
      fun _ => polynomialGenerator_zero_of_outside χ w a⟩⟩
  exact screen_smul _ (screenCoordinate_screen _ _)

theorem polynomialBlock_annular {χ : AnnularCutoff} {d : ℕ} {f : Amp}
    (hf : f ∈ polynomialBlock χ d) : Annular f := by
  have h : Amplitude f ∧ (∀ a (m : ℕ), ContDiff ℝ m (fun k => f k a)) ∧
      (∀ k, ‖k‖ ∉ Set.Icc χ.innerRadius χ.outerRadius → f k = 0) := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨w, a⟩, rfl⟩ := hf
      exact ⟨(polynomialGenerator_annular χ w a).1, (polynomialGenerator_annular χ w a).2.1,
        fun _ => polynomialGenerator_zero_of_outside χ w a⟩
    | zero =>
      exact ⟨zero_amplitude, fun _ _ => contDiff_const, fun _ _ => rfl⟩
    | add f g _ _ hf hg =>
      exact ⟨amplitude_add hf.1 hg.1, fun a m => (hf.2.1 a m).add (hg.2.1 a m),
        fun k hk => by simp [hf.2.2 k hk, hg.2.2 k hk]⟩
    | smul c f _ hf =>
      exact ⟨amplitude_smul c hf.1, fun a m => contDiff_const.mul (hf.2.1 a m),
        fun k hk => by simp [hf.2.2 k hk]⟩
  exact ⟨h.1, h.2.1, χ.innerRadius, χ.outerRadius, χ.inner_pos, χ.inner_lt_outer, h.2.2⟩


private def screenEntry (k : Space3) (x i : Axis) : ℝ :=
  (if x = i then 1 else 0) - k i * (k x / ∑ j, (k j)^2)

private theorem screenCoordinate_tensor (k : Space3) (x y i j : Axis) :
    screenCoordinate (tt x y) k (tt i j) =
      if k = 0 then 0 else
        (↑((screenEntry k x i * screenEntry k y j + screenEntry k y i * screenEntry k x j -
          screenEntry k x y * screenEntry k i j) / 2) : ℂ) := rfl

private theorem screenEntry_neg (k : Space3) (x i : Axis) :
    screenEntry (-k) x i = screenEntry k x i := by
  simp [screenEntry, PiLp.neg_apply, neg_div]

private theorem screenCoordinate_conj_neg (a b : Component) (k : Space3) :
    conj (screenCoordinate a (-k) b) = screenCoordinate a k b := by
  rcases a with ⟨x, y⟩ | ⟨⟩ <;> rcases b with ⟨i, j⟩ | ⟨⟩
  · change conj (screenCoordinate (tt x y) (-k) (tt i j)) = screenCoordinate (tt x y) k (tt i j)
    by_cases hk : k = 0
    · simp [screenCoordinate_tensor, hk]
    · simp only [screenCoordinate_tensor, neg_eq_zero, ite_eq_right hk, screenEntry_neg,
        Complex.conj_ofReal]
  all_goals simp [screenCoordinate]

def monomialParity {d : ℕ} (w : Monomial d) : ℝ :=
  ∏ i, (w i).elim 1 (fun _ => -1)

private theorem monomial_neg {d : ℕ} (w : Monomial d) (k : Space3) :
    monomial w (-k) = monomialParity w * monomial w k := by
  unfold monomialParity monomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases w i <;> simp [PiLp.neg_apply]

theorem polynomialGenerator_mate {d : ℕ} (χ : AnnularCutoff) (w : Monomial d)
    (a : Component) :
    realMate (polynomialGenerator χ w a) =
      (monomialParity w : ℂ) • polynomialGenerator χ w a := by
  funext k b
  simp [realMate, polynomialGenerator, Pi.smul_apply, smul_eq_mul, monomial_neg,
    screenCoordinate_conj_neg, mul_left_comm, mul_assoc]

theorem polynomialGenerator_sign {d : ℕ} (χ : AnnularCutoff) (w : Monomial d)
    (a : Component) :
    signAmp (polynomialGenerator χ w a) =
      (if a = sc then (-1 : ℂ) else 1) • polynomialGenerator χ w a := by
  funext k b
  rcases a with ⟨x, y⟩ | ⟨⟩ <;> rcases b with ⟨i, j⟩ | ⟨⟩
  all_goals simp [signAmp, polynomialGenerator, sc, screenCoordinate, Pi.smul_apply, smul_eq_mul]

def signAmpLinear : Amp →ₗ[ℂ] Amp where
  toFun := signAmp
  map_add' f g := by
    funext k i
    by_cases hi : i = sc <;> simp [signAmp, hi, add_comm]
  map_smul' c f := by
    funext k i
    by_cases hi : i = sc <;> simp [signAmp, hi, Pi.smul_apply, smul_eq_mul]

def realMateSemilinear : Amp →ₛₗ[starRingEnd ℂ] Amp where
  toFun := realMate
  map_add' f g := by
    funext k i
    simp [realMate]
  map_smul' c f := by
    funext k i
    simp [realMate, Pi.smul_apply, smul_eq_mul]

theorem polynomialBlock_sign {χ : AnnularCutoff} {d : ℕ} {f : Amp}
    (hf : f ∈ polynomialBlock χ d) : signAmp f ∈ polynomialBlock χ d := by
  change signAmpLinear f ∈ polynomialBlock χ d
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨w, a⟩, rfl⟩ := hf
    change signAmp _ ∈ _
    rw [polynomialGenerator_sign]
    exact Submodule.smul_mem _ _ (polynomialGenerator_mem χ w a)
  | zero => simp
  | add f g _ _ hf hg => simpa only [map_add] using Submodule.add_mem _ hf hg
  | smul c f _ hf => simpa only [map_smul] using Submodule.smul_mem _ c hf

theorem polynomialBlock_mate {χ : AnnularCutoff} {d : ℕ} {f : Amp}
    (hf : f ∈ polynomialBlock χ d) : realMate f ∈ polynomialBlock χ d := by
  change realMateSemilinear f ∈ polynomialBlock χ d
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨w, a⟩, rfl⟩ := hf
    change realMate _ ∈ _
    rw [polynomialGenerator_mate]
    exact Submodule.smul_mem _ _ (polynomialGenerator_mem χ w a)
  | zero => simp
  | add f g _ _ hf hg => simpa only [map_add] using Submodule.add_mem _ hf hg
  | smul c f _ hf => simpa only [map_smulₛₗ] using Submodule.smul_mem _ (conj c) hf

private def spatialPart (A : Lorentz) : Space3 →ₗ[ℝ] Space3 :=
  (LinearMap.snd ℝ ℝ Space3).comp (A.L.toLinearMap.comp (LinearMap.inr ℝ ℝ Space3))

private theorem rest_time (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (x : Four) :
    (A.L x).1 = x.1 := by
  have h := A.metric (1, 0) x
  rw [hA] at h
  simpa [minkowski] using h

private theorem rest_spatial (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (x : Four) :
    (A.L x).2 = spatialPart A x.2 := by
  have h : x = x.1 • (1, 0) + (0, x.2) := by ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, hA]
  change x.1 • (0 : Space3) + (A.L (0, x.2)).2 = _
  rw [smul_zero, zero_add]
  rfl

private theorem inverse_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    (inverseBoost A).L (1, 0) = (1, 0) := by
  apply A.L.injective
  change A.L (A.L.symm (1, 0)) = A.L (1, 0)
  rw [A.L.apply_symm_apply, hA]

private theorem rest_momentum (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (k : Space3) :
    momentumMap A k = spatialPart A k :=
  rest_spatial A hA (nullVec k)

theorem rest_momentum_norm (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (k : Space3) :
    ‖momentumMap A k‖ = ‖k‖ :=
  (momentum_time_eq A k).symm.trans (rest_time A hA _)

private def spatialEntry (A : Lorentz) (i j : Axis) : ℝ :=
  spatialPart A (axis j) i

private theorem axis_expansion (k : Space3) : (∑ j, k j • axis j) = k := by
  have hc (i j : Axis) : axis j i = if i = j then 1 else 0 := by
    simp [axis, PiLp.single_apply]
  ext i
  change (∑ j, k j • axis j) i = k i
  simp [hc, WithLp.ofLp_sum, Finset.sum_apply, mul_ite]

private theorem spatialPart_apply (A : Lorentz) (k : Space3) (i : Axis) :
    spatialPart A k i = ∑ j, k j * spatialEntry A i j := by
  conv_lhs => rw [← axis_expansion k]
  simp [spatialEntry, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply]

private theorem rest_screenMap (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (k : Space3) (r i : Axis) :
    screenMap A k r i = spatialEntry A i r - (k r / ‖k‖^2) * spatialPart A k i := by
  have hz (u : Space3) : (A.L (0, u)).1 = 0 := rest_time A hA (0, u)
  unfold screenMap
  dsimp only
  rw [hz, zero_div, zero_smul, sub_zero, rest_spatial A hA, map_sub, map_smul]
  rfl

private theorem rest_screen_sum (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (k : Space3) (i : Axis) (u : Axis → ℂ) (hu : ∑ r, (k r : ℂ) * u r = 0) :
    ∑ r, (screenMap A k r i : ℂ) * u r = ∑ r, (spatialEntry A i r : ℂ) * u r := by
  have he (r : Axis) : (screenMap A k r i : ℂ) * u r =
      (spatialEntry A i r : ℂ) * u r -
        ((spatialPart A k i : ℂ) / (‖k‖ : ℂ)^2) * ((k r : ℂ) * u r) := by
    push_cast [rest_screenMap A hA]
    ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hu, mul_zero, sub_zero]

private theorem rest_transport_tt (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    {k : Space3} {u : Fibre} (hu : Screen k u) (i j : Axis) :
    transportFibre A k u (tt i j) =
      ∑ r, ∑ s, (spatialEntry A i r * spatialEntry A j s : ℝ) * u (tt r s) := by
  simp only [transportFibre_tt, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  have hrow (r : Axis) : ∑ s, (k s : ℂ) * u (tt r s) = 0 := by
    simpa only [hu.1 r] using hu.2.2 r
  simp_rw [rest_screen_sum A hA k j _ (hrow _), Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [show ∀ (a b c : ℂ), a * (b * c) = b * (a * c) from mul_left_comm,
    ← Finset.mul_sum, rest_screen_sum A hA k i _ (hu.2.2 s)]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _

def componentEntry (A : Lorentz) (a b : Component) : ℝ :=
  match a, b with
  | .inl (i, j), .inl (r, s) => spatialEntry A i r * spatialEntry A j s
  | .inr _, .inr _ => 1
  | _, _ => 0

private theorem rest_transport_component (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    {k : Space3} {u : Fibre} (hu : Screen k u) (a : Component) :
    transportFibre A k u a = ∑ b, (componentEntry A a b : ℂ) * u b := by
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change transportFibre A k u (tt i j) = _
    simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, componentEntry, tt] using
      rest_transport_tt A hA hu i j
  · simp [Fintype.sum_sum_type, componentEntry, sc, transportFibre]

private theorem pairFibre_screen_ext {k : Space3} (hk : k ≠ 0) {u v : Fibre}
    (hu : Screen k u) (hv : Screen k v)
    (h : ∀ z, Screen k z → pairFibre u z = pairFibre v z) : u = v := by
  funext b
  have he (f : Fibre) (hf : Screen k f) :
      conj (pairFibre f (screenCoordinate b k)) = f b := by
    rw [← screenCoordinate_pair hk hf b]
    simp [pairFibre, map_mul, mul_comm]
  rw [← he u hu, ← he v hv, h _ (screenCoordinate_screen b k)]

private theorem rotation_screenCoordinate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    {k : Space3} (hk : k ≠ 0) (a : Component) :
    transportFibre A k (screenCoordinate a k) =
      ∑ b, (componentEntry (inverseBoost A) a b : ℂ) • screenCoordinate b (momentumMap A k) := by
  have hz : momentumMap A k ≠ 0 := momentum_ne_zero A hk
  have hs (b : Component) := screenCoordinate_screen b (momentumMap A k)
  apply pairFibre_screen_ext hz (transportFibre_screen A hk (screenCoordinate_screen a k))
  · exact Finset.sum_induction _ (fun u => Screen (momentumMap A k) u)
      (fun _ _ => screen_add) (screen_zero _) (fun b _ => screen_smul _ (hs b))
  intro z hzs
  have hback := transportFibre_screen (inverseBoost A) hz hzs
  rw [momentum_inverse] at hback
  have hround :
      transportFibre A k (transportFibre (inverseBoost A) (momentumMap A k) z) = z := by
    have h := transportFibre_inverse (inverseBoost A) hz hzs
    rwa [momentum_inverse] at h
  conv_lhs => rw [← hround]
  rw [transportFibre_pair A hk hback]
  change (∑ b, conj (screenCoordinate a k b) *
      transportFibre (inverseBoost A) (momentumMap A k) z b) = _
  rw [screenCoordinate_pair hk hback, rest_transport_component _ (inverse_rest A hA) hzs]
  unfold pairFibre
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum, screenCoordinate_pair hz hzs]

private def optionEntry (A : Lorentz) (a b : Option Axis) : ℝ :=
  match a, b with
  | some i, some j => spatialEntry A i j
  | none, none => 1
  | _, _ => 0

def monomialEntry {d : ℕ} (A : Lorentz) (w v : Monomial d) : ℝ :=
  ∏ i, optionEntry A (w i) (v i)

private theorem monomial_spatial {d : ℕ} (A : Lorentz) (w : Monomial d) (k : Space3) :
    monomial w (spatialPart A k) = ∑ v, monomialEntry A w v * monomial v k := by
  unfold monomial monomialEntry
  calc
    _ = ∏ i, ∑ j, optionEntry A (w i) j * j.elim 1 (fun a => k a) := by
      apply Finset.prod_congr rfl
      intro i _
      cases w i <;> simp [Fintype.sum_option, optionEntry, spatialPart_apply, mul_comm]
    _ = ∑ v : Monomial d, ∏ i, optionEntry A (w i) (v i) * (v i).elim 1 (fun a => k a) :=
      Fintype.prod_sum _
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

private theorem rest_transform_apply (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (f : Amp) {k : Space3} (hk : k ≠ 0) :
    transformAmp A f k =
      transportFibre A (momentumMap (inverseBoost A) k) (f (momentumMap (inverseBoost A) k)) := by
  have hratio : Real.sqrt (‖momentumMap (inverseBoost A) k‖ / ‖k‖) = 1 := by
    rw [rest_momentum_norm _ (inverse_rest A hA), div_self (norm_ne_zero_iff.mpr hk), Real.sqrt_one]
  funext a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change transformAmp A f k (tt i j) = transportFibre A _ _ (tt i j)
    rw [transportFibre_tt]
    change (Real.sqrt (‖momentumMap (inverseBoost A) k‖ / ‖k‖) : ℂ) * _ = _
    rw [hratio, Complex.ofReal_one, one_mul]
    rfl
  · change (Real.sqrt (‖momentumMap (inverseBoost A) k‖ / ‖k‖) : ℂ) * _ = _
    rw [hratio, Complex.ofReal_one, one_mul]
    rfl

/-- The coefficients in the rotation of a projected polynomial are constants in momentum. -/
theorem rotation_polynomialGenerator {d : ℕ} (χ : AnnularCutoff) (w : Monomial d)
    (a : Component) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    transformAmp A (polynomialGenerator χ w a) =
      ∑ v : Monomial d, ∑ b : Component,
        (↑(monomialEntry (inverseBoost A) w v * componentEntry (inverseBoost A) a b) : ℂ) •
          polynomialGenerator χ v b := by
  funext k c
  by_cases hk : k = 0
  · subst k
    have hχ : χ.profile 0 = 0 := χ.vanishes 0 (fun h => χ.inner_pos.not_ge h.1)
    rcases c with ⟨i, j⟩ | ⟨⟩
    all_goals simp [transformAmp, nullVec, polynomialGenerator, hχ, Pi.smul_apply, Finset.sum_apply]
  have hp := momentum_ne_zero (inverseBoost A) hk
  have hr := rest_momentum_norm (inverseBoost A) (inverse_rest A hA) k
  have hm : monomial w (momentumMap (inverseBoost A) k) =
      ∑ v, monomialEntry (inverseBoost A) w v * monomial v k := by
    rw [rest_momentum _ (inverse_rest A hA), monomial_spatial]
  rw [rest_transform_apply A hA _ hk]
  change transportFibre A (momentumMap (inverseBoost A) k)
      (fun b => (↑(χ.profile ‖momentumMap (inverseBoost A) k‖ *
        monomial w (momentumMap (inverseBoost A) k)) : ℂ) *
        screenCoordinate a (momentumMap (inverseBoost A) k) b) c = _
  rw [transportFibre_smul, rotation_screenCoordinate A hA hp a,
    momentum_inverse_right, hr, hm]
  simp only [polynomialGenerator, Complex.ofReal_mul, Complex.ofReal_sum, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => by ring

def transformAmpLinear (A : Lorentz) : Amp →ₗ[ℂ] Amp where
  toFun := transformAmp A
  map_add' f g := by
    funext k a
    rcases a with ⟨i, j⟩ | ⟨⟩ <;>
      simp [transformAmp, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext k a
    exact congrFun (transform_multiplier A (fun _ => c) f k) a

theorem polynomialBlock_transform {χ : AnnularCutoff} {d : ℕ} {f : Amp}
    (hf : f ∈ polynomialBlock χ d) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    transformAmp A f ∈ polynomialBlock χ d := by
  change transformAmpLinear A f ∈ polynomialBlock χ d
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨w, a⟩, rfl⟩ := hf
    change transformAmp A _ ∈ _
    rw [rotation_polynomialGenerator χ w a A hA]
    exact Submodule.sum_mem _ fun v _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (polynomialGenerator_mem χ v b)
  | zero => simp
  | add f g _ _ hf hg => simpa only [map_add] using Submodule.add_mem _ hf hg
  | smul c f _ hf => simpa only [map_smul] using Submodule.smul_mem _ c hf

theorem polynomialBlock_succ (χ : AnnularCutoff) (d : ℕ) :
    polynomialBlock χ d ≤ polynomialBlock χ (d + 1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨w, a⟩, rfl⟩
  have hm (k : Space3) : monomial (Fin.snoc w none) k = monomial w k := by
    rw [monomial, Fin.prod_univ_castSucc]
    simp [monomial]
  have he : polynomialGenerator χ (Fin.snoc w none) a = polynomialGenerator χ w a := by
    funext k
    simp [polynomialGenerator, hm]
  change polynomialGenerator χ w a ∈ polynomialBlock χ (d + 1)
  rw [← he]
  exact polynomialGenerator_mem χ _ a

theorem polynomialBlock_mono (χ : AnnularCutoff) : Monotone (polynomialBlock χ) :=
  monotone_nat_of_le_succ (polynomialBlock_succ χ)

end QG.Scalar.Geometry
