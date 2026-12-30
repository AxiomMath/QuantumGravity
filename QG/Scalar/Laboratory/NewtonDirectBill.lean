import QG.Scalar.Fields.Newton.Cubic.NewtonConfigOpening
import QG.Scalar.Laboratory.NewtonOpeningBills

/-! Direct first-energy bills for the exact Newton launch on a fixed ray. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral QG.Scalar.Fields QG.Scalar.Integration
open private newtonOpening_centre newtonOpening_displacement from QG.Scalar.Fields.Newton.Cubic.NewtonConfigOpening
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The free first shifted energy of the pulled-back launch has a quadratic
price in the ray strength, eventually in the scale at each fixed strength. -/
theorem newton_direct_ray_free_firstGraph {f : Factors x} (hf : Assigned x f)
    (w : Field x) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hc : x.θ.boundary = A.boundary S b) (z : Label) :
    ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
      x.F.energy.graphBound 1 (x.J.symm (launch w (a • z) L)) (B * L * a^2) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hc]
    rfl
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hc]
    rfl
  have hJ : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hf
  let g := amplitude c.hbar z
  have hg : Amplitude g := amplitude_valid c.quantum z
  have hw (j : ℕ) : Amplitude (weightAmp (labelWeight j) g) :=
    weighted_amplitude_valid j c.quantum z
  let N := normAmp (weightAmp (labelWeight 6) g)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  obtain ⟨Q, hQ, hQuadratic⟩ := RegisteredQuiet.quadratic_power A S b hN 1
  obtain ⟨H, hH, hCentre⟩ := newtonOpening_centre A z 2
  obtain ⟨K, hK, hDisplacement⟩ := newtonOpening_displacement c S
  let C := (1 + K * H) * Q
  have hC : 0 < C := by dsimp only [C]; positivity
  let D := 2 + c.hbar * H^2
  have hD : 0 < D := by dsimp only [D]; positivity [c.quantum]
  refine ⟨D, hD, ?_⟩
  have hSmall : ∀ᶠ a : ℝ in 𝓝[>] 0, |a| ≤ 1 :=
    ((continuous_abs.continuousAt (x := (0 : ℝ))).continuousWithinAt.eventually_lt_const
      (by simp : |(0 : ℝ)| < 1)).mono fun _ ha => ha.le
  filter_upwards [hSmall, (self_mem_nhdsWithin : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a)] with a ha₁ ha
  let e := a^2
  have he : 0 < e := sq_pos_of_pos ha
  have hConstant : ∀ᶠ L : ℝ in atTop, 2 ≤ L * e :=
    (eventually_ge_atTop (2/e)).mono fun _ hL => (div_le_iff₀ he).mp hL
  have hLog : ∀ᶠ L : ℝ in atTop, RegisteredQuiet.scaleCost L ^ 18 ≤ e / C * L := by
    simpa only [mul_one, Real.rpow_one] using
      scaleCost_pow_eventually_le one_pos one_pos (div_pos he hC) 18
  filter_upwards [eventually_ge_atTop (1 : ℝ), hConstant, hLog] with L hL hTwo hLog
  have hL₀ := zero_lt_one.trans_le hL
  let u := a • g
  have hu : Amplitude u := line_valid hg a
  have hwu (j : ℕ) : Amplitude (weightAmp (labelWeight j) u) := by
    rw [show u = a • g from rfl, weightAmp_real_smul]
    exact line_valid (hw j) a
  have hNu : normAmp (weightAmp (labelWeight 6) u) ≤ N := by
    rw [show u = a • g from rfl, weightAmp_real_smul, normAmp_real_smul _ (hw 6)]
    exact mul_le_of_le_one_left hN ha₁
  let F := responseLargeKickCenterLabel A hL₀ u
  let P := responseLargeKickQuadratic A hL₀ u
  let v := P.action S b (-1 / c.hbar) S.vac
  have hv : ‖v‖ = 1 := by simp only [v, LinearIsometryEquiv.norm_map, S.vac_norm]
  obtain ⟨hFA, ζ, hζ, hFactor⟩ := response_large_first_kick_displaced_center w A S b hc hL₀ hu
  obtain ⟨hFW, hFN⟩ := hCentre hL₀ ha₁
  have hVac := relativeEntry_vacuum_joint_graph S c.hbar 1
  obtain ⟨r, hr, hrN⟩ := hQuadratic hL₀ hu hwu hNu (by simpa only [Nat.cast_one] using hVac)
  rw [Nat.cast_one] at hr
  change Graph ((S.jointEnergy c.hbar 1).power 1) v r at hr
  have hrN' : ‖r‖ ≤ Q * RegisteredQuiet.scaleCost L ^ 18 := by
    simpa only [S.vac_norm, mul_one] using hrN
  obtain ⟨y, hy, hyN⟩ := (JointOrders.marginals c.quantum zero_le_one hr).2
  obtain ⟨t, ht, htN⟩ := hDisplacement hL hFA hFW (mul_nonneg hH (abs_nonneg a)) hFN hv hy
  let U := S.scaling L (S.displacement (L • F) v)
  change Graph ((S.fock c.hbar).energy.power 1) U t at ht
  have hLaunch : launch w (a • z) L = x.J (ζ • U) := by
    have h := congrArg x.J (hFactor S.vac)
    rw [S.scaling_vac hL₀, hJ, LinearIsometryEquiv.apply_symm_apply] at h
    rw [launch, amplitude_smul_label]
    change w.W (L • dilate L u) x.o = _
    rw [show L • dilate L u = dilate L (L • u) from (dilate_smul_amp L L u).symm]
    exact h
  have hCut : Graph (x.F.energy.power 1) (ζ • U) (ζ • t) := by
    rw [hF]
    exact graphMem.mpr (((S.fock c.hbar).energy.power 1).graph.smul_mem ζ (graphMem.mp ht))
  have hCoeff : 1 + K * (H * |a|) ≤ 1 + K * H := by
    gcongr
    exact mul_le_of_le_one_right hH ha₁
  have hLinear : (1 + K * (H * |a|)) * ‖y‖ ≤ L * e := by
    calc
      _ ≤ (1 + K * H) * (Q * RegisteredQuiet.scaleCost L ^ 18) :=
        mul_le_mul hCoeff (hyN.trans hrN') (norm_nonneg _) (by positivity)
      _ = C * RegisteredQuiet.scaleCost L ^ 18 := by dsimp only [C]; ring
      _ ≤ C * (e / C * L) := mul_le_mul_of_nonneg_left hLog hC.le
      _ = L * e := by rw [← mul_assoc, mul_div_cancel₀ _ hC.ne', mul_comm]
  have htPrice : ‖t‖ ≤ D * L * a^2 := by
    calc
      _ ≤ 2 + (1 + K * (H * |a|)) * ‖y‖ + L * c.hbar * (H * |a|)^2 := htN
      _ ≤ L * e + L * e + L * c.hbar * (H * |a|)^2 :=
        add_le_add (add_le_add hTwo hLinear) le_rfl
      _ = _ := by dsimp only [D, e]; rw [mul_pow, sq_abs]; ring
  refine ⟨ζ • t, ?_, ?_⟩
  · rw [hLaunch, LinearIsometryEquiv.symm_apply_apply]
    exact hCut
  · rwa [norm_smul, hζ, one_mul]

/-- Forward order one transfers the free shifted-graph bound to the true energy. -/
theorem newton_direct_ray_firstGraph {f : Factors x} (hf : Assigned x f)
    (orders : RegisteredCutOrders x) (w : Field x) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hc : x.θ.boundary = A.boundary S b) (z : Label) :
    ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
      x.D.energy.graphBound 1 (launch w (a • z) L) (B * L * a^2) := by
  obtain ⟨B, hB, hGraph⟩ := newton_direct_ray_free_firstGraph hf w A S b hc z
  obtain ⟨M, hM, hForward⟩ := orders.forward 1 zero_le_one
  refine ⟨(1 + M) * B, by positivity, hGraph.mono fun a ha => ha.mono fun L hL => ?_⟩
  obtain ⟨t, ht, htN⟩ := hL
  obtain ⟨y, hy, hyN⟩ := hForward _ _ ht
  rw [LinearIsometryEquiv.apply_symm_apply] at hy
  refine ⟨y, hy, ?_⟩
  calc
    ‖y‖ ≤ M * ‖t‖ := hyN
    _ ≤ (1 + M) * ‖t‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    _ ≤ (1 + M) * (B * L * a^2) := mul_le_mul_of_nonneg_left htN (by positivity)
    _ = (1 + M) * B * L * a^2 := by ring

private theorem rawMean_le_of_firstGraph {H : Hilbert} {E : Spectrum H}
    {v : H.E} {R : ℝ} (hv : ‖v‖ = 1) (hGraph : E.graphBound 1 v R) :
    v ∈ E.operator.domain ∧ rawMean E v ≤ R := by
  obtain ⟨y, hy, hyN⟩ := hGraph
  have hOp : Graph E.operator v (y - v) :=
    (powerOne _ _ _).mp (by rwa [sub_add_cancel])
  refine ⟨hOp.choose, ?_⟩
  calc
    _ = (⟪v, y - v⟫_ℂ).re := (operatorPair hOp).symm
    _ ≤ (⟪v, y⟫_ℂ).re := by
      have hSelf : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (x := v)).symm
      rw [inner_sub_right, Complex.sub_re, hSelf]
      exact sub_le_self _ (sq_nonneg _)
    _ ≤ ‖y‖ := (Complex.re_le_norm _).trans (by simpa only [hv, one_mul] using norm_inner_le_norm v y)
    _ ≤ _ := hyN

private theorem launch_norm (w : Field x) (z : Label) (L : ℝ) : ‖launch w z L‖ = 1 := by
  rw [launch, LinearIsometryEquiv.norm_map]
  exact QG.Cutoffs.vacuumNorm x.D

/-- Every fixed small positive Newton ray has the true energy domain and
a raw mean at most `B * L * a^2`, including configuration directions. -/
theorem newton_direct_ray_bill {f : Factors x} (hf : Assigned x f)
    (orders : RegisteredCutOrders x) (w : Field x) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hc : x.θ.boundary = A.boundary S b) (z : Label) :
    ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
      launch w (a • z) L ∈ x.D.energy.operator.domain ∧
        rawMean x.D.energy (launch w (a • z) L) ≤ B * L * a^2 := by
  obtain ⟨B, hB, hGraph⟩ := newton_direct_ray_firstGraph hf orders w A S b hc z
  exact ⟨B, hB, hGraph.mono fun a ha => ha.mono fun L hL =>
    rawMean_le_of_firstGraph (launch_norm w (a • z) L) hL⟩

private theorem lintegral_eq_ofReal_rawMean {H : Hilbert} {E : Spectrum H}
    (hE : E.nonnegative) {v : H.E} (hv : v ∈ E.operator.domain) :
    (∫⁻ u, ENNReal.ofReal u ∂E.law v) = ENNReal.ofReal (rawMean E v) := by
  have hOp : Graph E.operator v (E.operator ⟨v, hv⟩) := ⟨hv, rfl⟩
  exact (ofReal_integral_eq_lintegral_ofReal (Spectral.firstMoment hOp) (positiveAE hE v)).symm

/-- A first-energy form comparison and the launch's operator domain give the
quadratic true-energy bill on every fixed small positive Newton ray. -/
theorem newton_direct_ray_bill_of_form {f : Factors x} (hf : Assigned x f)
    (w : Field x) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hc : x.θ.boundary = A.boundary S b) {C : ℝ} (hC : 0 ≤ C)
    (form : ∀ v : x.H.E,
      (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
        ENNReal.ofReal C * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v)) (z : Label) :
    ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
      launch w (a • z) L ∈ x.D.energy.operator.domain ∧
        rawMean x.D.energy (launch w (a • z) L) ≤ B * L * a^2 := by
  obtain ⟨B, hB, hGraph⟩ := newton_direct_ray_free_firstGraph hf w A S b hc z
  have hFree : x.F.energy.nonnegative := (freeOrbit x.F c.quantum).positive
  refine ⟨C * B + 1, by positivity, hGraph.mono fun a ha => ?_⟩
  filter_upwards [ha, eventually_gt_atTop (0 : ℝ)] with L hGraphL hL
  let v := launch w (a • z) L
  let u := x.J.symm v
  have hu : ‖u‖ = 1 := by
    change ‖x.J.symm v‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    exact launch_norm w (a • z) L
  obtain ⟨hDomF, hMeanF⟩ := rawMean_le_of_firstGraph hu hGraphL
  have hDomD : v ∈ x.D.energy.operator.domain :=
    newton_launch_operator_domain (w := w) hf A S b hc (a • z) hL
  have hForm := form u
  have hJu : x.J u = v := x.J.apply_symm_apply v
  rw [hJu, lintegral_eq_ofReal_rawMean x.D.positive hDomD,
    lintegral_eq_ofReal_rawMean hFree hDomF, ← ENNReal.ofReal_mul hC] at hForm
  have hMeanF₀ : 0 ≤ rawMean x.F.energy u :=
    integral_nonneg_of_ae (positiveAE hFree u)
  refine ⟨hDomD, ?_⟩
  calc
    rawMean x.D.energy v ≤ C * rawMean x.F.energy u :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hMeanF₀)).mp hForm
    _ ≤ C * (B * L * a^2) := mul_le_mul_of_nonneg_left hMeanF hC
    _ = (C * B) * L * a^2 := by ring
    _ ≤ (C * B + 1) * L * a^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hL.le) (sq_nonneg a)

end QG.Scalar.Laboratory
