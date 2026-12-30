import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialPrimitive
import QG.Scalar.Measurements.Stations.Waves.StationWaveFinite

/-! Annular approximation of the two equatorial data in the flat energy. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Measurements.Stations

open private derivative_lt_top from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore

set_option autoImplicit false

private def stationLift_error (n : ℕ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv f x - deriv g x)^2 + (n:ℝ)*(n+1)*((f x-g x)/x)^2

private theorem stationLift_approx_slot {b ε : ℝ} (hb : 0 < b) (m : ModeIndex)
    {f : ℝ → ℝ} (hf : StationWaveEdge b f) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo 0 b ∧
      IntegrableOn (stationLift_error (m.degree+1) f g) (Ioo 0 b) ∧
      (∫ x in Ioo 0 b, stationLift_error (m.degree+1) f g x) ≤ ε := by
  let F := (Ioo 0 b).indicator f
  let n := m.degree + 1
  have hDom := hf.single hb m
  have hMeas : Measurable F := by simpa [stationWaveSingle, F] using (hDom.1.1 m).1
  have hAC : AbsolutelyContinuousOnInterval F 0 b := by
    simpa [stationWaveSingle, F] using hDom.2.1 m
  have hFin : (∫⁻ x in Ioo 0 b, ENNReal.ofReal ((deriv F x)^2)) < ⊤ := by
    simpa [stationWaveSingle, F] using derivative_lt_top hDom.2.2 m
  obtain ⟨g, hg, hs, he⟩ := faceRadial_core hb hMeas hAC
    (by simp [F]) (by simp [F]) hFin n hε
  let E := stationLift_error n f g
  have hEq (x : ℝ) (hx : x ∈ Ioo 0 b) :
      E x = (deriv (F-g) x)^2 + (n:ℝ)*(n+1)*((F-g) x/x)^2 := by
    have hLocal : F =ᶠ[𝓝 x] f :=
      (isOpen_Ioo.eventually_mem hx).mono fun t ht => indicator_of_mem ht f
    have hDiff := (hf.regular x (Ioo_subset_Icc_self hx)).differentiableAt_one
    have hDiff' := hg.differentiable (by simp) x
    rw [(hLocal.sub (EventuallyEq.rfl (f := g))).deriv_eq,
      (hDiff.hasDerivAt.sub hDiff'.hasDerivAt).deriv, Pi.sub_apply, hLocal.eq_of_nhds]
    rfl
  have hBound : (∫⁻ x in Ioo 0 b, ENNReal.ofReal (E x)) < ENNReal.ofReal ε := by
    rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
      fun x hx => congrArg ENNReal.ofReal (hEq x hx))]
    exact he
  have hFC : ContinuousOn f (Ioo 0 b) := fun x hx =>
    (hf.regular x (Ioo_subset_Icc_self hx)).continuousAt.continuousWithinAt
  have hFd : ContinuousOn (deriv f) (Ioo 0 b) := fun x hx =>
    ((hf.regular x (Ioo_subset_Icc_self hx)).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hE : ContinuousOn E (Ioo 0 b) :=
    ((hFd.sub (hg.continuous_deriv (by simp)).continuousOn).pow 2).add
      (continuousOn_const.mul
        (((hFC.sub hg.continuous.continuousOn).div continuousOn_id (fun _ hx => hx.1.ne')).pow 2))
  have hPos (x : ℝ) : 0 ≤ E x := by dsimp [E, stationLift_error]; positivity
  have hInt : IntegrableOn E (Ioo 0 b) :=
    ⟨hE.aestronglyMeasurable measurableSet_Ioo,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hPos)).2
        (hBound.trans ENNReal.ofReal_lt_top)⟩
  exact ⟨g, hg, hs, hInt, (ENNReal.ofReal_le_ofReal_iff hε.le).1
    ((ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hPos)).trans_le hBound.le)⟩

private theorem stationLift_approx_pair {b : ℝ} {F : ℕ → ℝ → ℝ} {f A : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 b)) (hf : ContinuousOn f (Icc 0 b))
    (hF : ∀ i, ContinuousOn (F i) (Icc 0 b))
    {T : ℕ → ℝ} (hT : Tendsto T atTop (𝓝 0))
    (hError : ∀ i, (∫ x in Ioo 0 b, (f x - F i x)^2) ≤ T i) :
    Tendsto (fun i => ∫ x in Ioo 0 b, A x * F i x) atTop
      (𝓝 (∫ x in Ioo 0 b, A x * f x)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 b)
  let C := Real.sqrt (∫ x, A x ^ 2 ∂μ)
  have hLp {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 b)) : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq ((hu.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo)).2 ((hu.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hTest {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 b)) :
      Integrable (fun x => A x * u x) μ :=
    (hA.mul hu).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [tendsto_iff_dist_tendsto_zero]
  have hRate : Tendsto (fun i => C * Real.sqrt (T i)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_apply] using
      ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hT).const_mul C
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hRate
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => |A x|) (g := fun x => |f x - F i x|)
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => abs_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs, Pi.sub_apply] using (hLp hA).norm)
    (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs, Pi.sub_apply] using (hLp (hf.sub (hF i))).norm)
  have hAbs : (∫ x, |A x * (f x - F i x)| ∂μ) ≤
      C * Real.sqrt (∫ x, (f x - F i x)^2 ∂μ) := by
    simpa only [C, abs_mul, Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs] using hCS
  rw [dist_comm, Real.dist_eq, ← integral_sub (hTest hf) (hTest (hF i))]
  simp_rw [← mul_sub]
  exact abs_integral_le_integral_abs.trans (hAbs.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hError i)) (Real.sqrt_nonneg _)))

theorem stationLift_approx {b : ℝ} (hb : 0 < b) (m : ModeIndex)
    {f p : ℝ → ℝ} (hf : StationWaveEdge b f) (hp : StationWaveEdge b p)
    (hi : IntegrableOn (fun x => (p x)^2 + (deriv f x)^2 +
      (1 + angular m / x^2) * (f x)^2) (Ioc 0 b))
    {A D : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 b)) (hD : ContinuousOn D (Icc 0 b)) :
    ∃ g q : ℕ → ℝ → ℝ,
      (∀ i, (ContDiff ℝ ∞ (g i) ∧ tsupport (g i) ⊆ Ioo 0 b) ∧
        (ContDiff ℝ ∞ (q i) ∧ tsupport (q i) ⊆ Ioo 0 b)) ∧
      Tendsto (fun i => ∫ x in (0:ℝ)..b, A x * q i x - D x * g i x) atTop
        (𝓝 (∫ x in (0:ℝ)..b, A x * p x - D x * f x)) ∧
      ∀ i, (∫ x in (0:ℝ)..b, (q i x)^2 + (deriv (g i) x)^2 +
        (1 + angular m / x^2) * (g i x)^2) ≤
        2 * (∫ x in (0:ℝ)..b, (p x)^2 + (deriv f x)^2 +
          (1 + angular m / x^2) * (f x)^2) + 1 / ((i:ℝ)+1) := by
  let n := m.degree + 1
  let M : ℝ := (n:ℝ)*(n+1)
  let K := 1+b^2
  let ε (i : ℕ) := (1/((i:ℝ)+1))/(4*K)
  let weight (x : ℝ) := 1 + angular m / x^2
  have hK : 1 ≤ K := by dsimp [K]; linarith only [sq_nonneg b]
  have hM : 1 ≤ M := by
    simp only [M, n, Nat.cast_add, Nat.cast_one]
    nlinarith only [Nat.cast_nonneg (α := ℝ) m.degree, sq_nonneg (m.degree : ℝ)]
  have hM' : angular m ≤ M := by
    simp only [angular, M, n, Nat.cast_add, Nat.cast_one]
    nlinarith only [Nat.cast_nonneg (α := ℝ) m.degree]
  have hweight (x : ℝ) : 1 ≤ weight x :=
    le_add_of_nonneg_right (div_nonneg (by unfold angular; positivity) (sq_nonneg _))
  have hWeight (a : ℝ) (x : ℝ) (hx : x ∈ Ioo 0 b) : weight x * a^2 ≤ K * (M * (a/x)^2) := by
    have hX : x^2 ≤ b^2 := pow_le_pow_left₀ hx.1.le hx.2.le 2
    have hScale : x^2 + angular m ≤ K * M := by
      dsimp only [K]
      nlinarith only [hX, hM', mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hM)]
    calc
      _ = (x^2 + angular m) * (a/x)^2 := by
        dsimp only [weight]
        field_simp [hx.1.ne']
      _ ≤ (K*M) * (a/x)^2 := mul_le_mul_of_nonneg_right hScale (sq_nonneg _)
      _ = _ := mul_assoc _ _ _
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε, K]; positivity
  choose g hg hs hgInt hgErr using fun i => stationLift_approx_slot hb m hf (hε i)
  choose q hq ht hqInt hqErr using fun i => stationLift_approx_slot hb m hp (hε i)
  have hF : ContinuousOn f (Icc 0 b) := fun x hx => (hf.regular x hx).continuousAt.continuousWithinAt
  have hP : ContinuousOn p (Icc 0 b) := fun x hx => (hp.regular x hx).continuousAt.continuousWithinAt
  have hSq (a d : ℝ) : a^2 ≤ 2 * (d^2 + (d-a)^2) := by nlinarith only [sq_nonneg (2*d-a)]
  have hErrPos (u v : ℝ → ℝ) (x : ℝ) :
      M * ((u x-v x)/x)^2 ≤ stationLift_error n u v x :=
    le_add_of_nonneg_left (sq_nonneg _)
  have hUnweighted (u v : ℝ → ℝ) (x : ℝ) (hx : x ∈ Ioo 0 b) :
      (u x-v x)^2 ≤ K * stationLift_error n u v x :=
    (le_mul_of_one_le_left (sq_nonneg _) (hweight x)).trans
      ((hWeight _ x hx).trans (mul_le_mul_of_nonneg_left (hErrPos u v x) (by linarith only [hK])))
  have hL2 {u v : ℝ → ℝ} {i : ℕ} (hu : ContinuousOn u (Icc 0 b))
      (hv : ContinuousOn v (Icc 0 b))
      (hInt : IntegrableOn (stationLift_error n u v) (Ioo 0 b))
      (hErr : (∫ x in Ioo 0 b, stationLift_error n u v x) ≤ ε i) :
      (∫ x in Ioo 0 b, (u x-v x)^2) ≤ K * ε i := by
    calc
      _ ≤ ∫ x in Ioo 0 b, K * stationLift_error n u v x :=
        setIntegral_mono_on (((hu.sub hv).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (hInt.const_mul K) measurableSet_Ioo (hUnweighted u v)
      _ = _ * ∫ x in Ioo 0 b, stationLift_error n u v x := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hErr (by linarith only [hK])
  have hScale (i : ℕ) : 2*K*(ε i + ε i) = 1/((i:ℝ)+1) := by
    have hK' : K ≠ 0 := by linarith only [hK]
    dsimp only [ε]
    field_simp
    ring
  refine ⟨g, q, fun i => ⟨⟨hg i, hs i⟩, ⟨hq i, ht i⟩⟩, ?_, ?_⟩
  · have hRate : Tendsto (fun i => K * ε i) atTop (𝓝 0) := by
      have hEq (i : ℕ) : K * ε i = (1/((i:ℝ)+1))/4 := by linarith only [hScale i]
      simp_rw [hEq]
      simpa only [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (4:ℝ)
    have hConvP := stationLift_approx_pair hA hP (fun i => (hq i).continuous.continuousOn)
      hRate (fun i => hL2 hP (hq i).continuous.continuousOn (hqInt i) (hqErr i))
    have hConvF := stationLift_approx_pair hD hF (fun i => (hg i).continuous.continuousOn)
      hRate (fun i => hL2 hF (hg i).continuous.continuousOn (hgInt i) (hgErr i))
    simp only [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    have hPairInt {a u : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 b)) (hu : ContinuousOn u (Icc 0 b)) :
        IntegrableOn (fun x => a x * u x) (Ioo 0 b) :=
      (ha.mul hu).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    simp_rw [integral_sub (hPairInt hA (hq _).continuous.continuousOn)
      (hPairInt hD (hg _).continuous.continuousOn), integral_sub (hPairInt hA hP) (hPairInt hD hF)]
    exact hConvP.sub hConvF
  · intro i
    let E (x : ℝ) := (p x)^2 + (deriv f x)^2 + weight x * (f x)^2
    let G (x : ℝ) := (q i x)^2 + (deriv (g i) x)^2 + weight x * (g i x)^2
    let e (x : ℝ) := stationLift_error n f (g i) x + stationLift_error n p (q i) x
    let J (x : ℝ) := 2 * E x + (2*K) * e x
    have hE : IntegrableOn E (Ioo 0 b) := hi.mono_set Ioo_subset_Ioc_self
    have he : IntegrableOn e (Ioo 0 b) := (hgInt i).add (hqInt i)
    have hJ : IntegrableOn J (Ioo 0 b) := (hE.const_mul 2).add (he.const_mul (2*K))
    have hPoint (x : ℝ) (hx : x ∈ Ioo 0 b) : G x ≤ J x := by
      have hValue := (hWeight (f x-g i x) x hx)
      have hVel := hUnweighted p (q i) x hx
      have hConfig := mul_le_mul_of_nonneg_left (hSq (g i x) (f x))
        (zero_le_one.trans (hweight x))
      have hDeriv := hSq (deriv (g i) x) (deriv f x)
      have hTime := hSq (q i x) (p x)
      have hExtra := mul_nonneg (show 0 ≤ K - 1 by linarith only [hK])
        (sq_nonneg (deriv f x - deriv (g i) x))
      dsimp only [G, J, E, e, stationLift_error]
      dsimp only [stationLift_error] at hVel
      change weight x * (f x-g i x)^2 ≤ K * ((n:ℝ)*(n+1)*((f x-g i x)/x)^2) at hValue
      nlinarith only [hValue, hVel, hConfig, hDeriv, hTime, hExtra]
    have hweightc : ContinuousOn weight (Ioo 0 b) :=
      continuousOn_const.add (continuousOn_const.div (continuousOn_id.pow 2)
        (fun _ hx => pow_ne_zero _ hx.1.ne'))
    have hGc : ContinuousOn G (Ioo 0 b) :=
      (((hq i).continuous.continuousOn.pow 2).add
        (((hg i).continuous_deriv (by simp)).continuousOn.pow 2)).add
        (hweightc.mul ((hg i).continuous.continuousOn.pow 2))
    have hNonneg (x : ℝ) : 0 ≤ G x :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (zero_le_one.trans (hweight x)) (sq_nonneg _))
    have hG : IntegrableOn G (Ioo 0 b) :=
      hJ.mono_nonneg (hGc.aestronglyMeasurable measurableSet_Ioo) (Eventually.of_forall hNonneg)
        ((ae_restrict_mem measurableSet_Ioo).mono hPoint)
    simp only [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    change (∫ x in Ioo 0 b, G x) ≤ 2 * (∫ x in Ioo 0 b, E x) + 1/((i:ℝ)+1)
    calc
      _ ≤ ∫ x in Ioo 0 b, J x := setIntegral_mono_on hG hJ measurableSet_Ioo hPoint
      _ = 2 * (∫ x in Ioo 0 b, E x) + (2*K) * (∫ x in Ioo 0 b, e x) := by
        exact (integral_add (hE.const_mul 2) (he.const_mul (2*K))).trans
          (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))
      _ ≤ 2 * (∫ x in Ioo 0 b, E x) + (2*K) * (ε i + ε i) := by
        rw [show (∫ x in Ioo 0 b, e x) = _ from integral_add (hgInt i) (hqInt i)]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (add_le_add (hgErr i) (hqErr i))
          (show 0 ≤ 2*K by linarith only [hK]))
      _ = _ := by rw [hScale]

end QG.Scalar.Measurements.Stations
