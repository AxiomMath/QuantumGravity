import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

/-! Common envelope constants for the literal reciprocal-lattice
cosine and sine tensor components. -/

noncomputable section
open Set
open scoped ContDiff InnerProductSpace SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel
open private complexify from QG.Boson.Labels.Fourier
open private carrierPhase_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

set_option autoImplicit false
set_option maxHeartbeats 1500000

def grazingTensorEnvelope (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : 𝓢(Space3, ℂ)) {H : Set Space3} (hH : IsCompact H) (hb : ∀ x ∉ H, b x = 0)
    (p : GrazingEnvelopeParameters) : 𝓢(Space3, ℂ) :=
  grazingCompactEnvelope (grazingTensorEnvelopeValue_smooth χ i j b) hH
    (grazingTensorEnvelopeValue_zero_off χ i j b hH.isClosed hb) p

@[simp] theorem grazingTensorEnvelope_apply (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : 𝓢(Space3, ℂ)) {H : Set Space3} (hH : IsCompact H) (hb : ∀ x ∉ H, b x = 0)
    (p : GrazingEnvelopeParameters) (x : Space3) :
    grazingTensorEnvelope χ i j b hH hb p x = grazingTensorEnvelopeValue χ i j b (p, x) := rfl

theorem grazingTensorEnvelope_uniform (χ : ContDiffBump (0 : Space3))
    (b : 𝓢(Space3, ℂ)) {H : Set Space3} (hH : IsCompact H) (hb : ∀ x ∉ H, b x = 0)
    (Z V : ℝ) :
    ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧ ∀ (z ξ : Space3) {d K : ℝ},
      ‖z‖ ≤ Z → ‖ξ‖ ≤ V * K → 0 < d → d ≤ 1 → 0 < K → 1 ≤ K * d →
      ∀ i j q, schwartzSeminormFamily ℝ Space3 ℂ q
        (grazingTensorEnvelope χ i j b hH hb (grazingEnvelopeParameters z ξ d K)) ≤ S q := by
  let A : Set GrazingEnvelopeParameters :=
    Metric.closedBall (0 : Space3) Z ×ˢ
      (Icc 0 1 ×ˢ (Metric.closedBall (0 : Space3) V ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
  have hA : IsCompact A := (isCompact_closedBall _ _).prod
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)))
  obtain hEach :=
    fun i j : Axis => grazingCompactEnvelope_uniform
      (grazingTensorEnvelopeValue_smooth χ i j b) hA hH
      (grazingTensorEnvelopeValue_zero_off χ i j b hH.isClosed hb)
  choose S hS hBound using hEach
  let T (q : ℕ × ℕ) := ∑ i : Axis, ∑ j : Axis, S i j q
  refine ⟨T, fun q => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hS i j q)), ?_⟩
  intro z ξ d K hz hξ hd hd₁ hK hKd i j q
  have hK₁ : 1 ≤ K := hKd.trans (mul_le_of_le_one_right hK.le hd₁)
  have hV : ‖K⁻¹ • ξ‖ ≤ V := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le), inv_mul_eq_div]
    exact (div_le_iff₀ hK).mpr hξ
  have hp : grazingEnvelopeParameters z ξ d K ∈ A := by
    change (z, d, K⁻¹ • ξ, (K * d)⁻¹, K⁻¹) ∈ A
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hz,
      ⟨hd.le, hd₁⟩, by simpa only [Metric.mem_closedBall, dist_zero_right] using hV,
      ⟨by positivity, inv_le_one_of_one_le₀ hKd⟩, ⟨by positivity, inv_le_one_of_one_le₀ hK₁⟩⟩
  exact (hBound i j _ hp q).trans
    ((Finset.single_le_sum (fun j' _ => hS i j' q) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun j' _ => hS i' j' q)) (Finset.mem_univ i)))

private theorem seminorm_complex_smul (q : ℕ × ℕ) (a : ℂ) (f : 𝓢(Space3, ℂ)) :
    schwartzSeminormFamily ℝ Space3 ℂ q (a • f) ≤
      ‖a‖ * schwartzSeminormFamily ℝ Space3 ℂ q f := by
  apply SchwartzMap.seminorm_le_bound ℝ q.1 q.2 _ (by positivity)
  intro x
  change ‖x‖ ^ q.1 * ‖iteratedFDeriv ℝ q.2 (a • (f : Space3 → ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (f.smooth q.2).contDiffAt, norm_smul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ q.1 q.2 f x) (norm_nonneg _)

def grazingPhaseCoefficient (sine negative : Bool) : ℂ :=
  if sine then (if negative then Complex.I / 2 else -Complex.I / 2) else 1 / 2

private theorem grazingPhaseCoefficient_norm (sine negative : Bool) :
    ‖grazingPhaseCoefficient sine negative‖ ≤ 1 := by
  cases sine <;> cases negative <;>
    norm_num [grazingPhaseCoefficient, norm_div, Complex.norm_I]

private theorem grazingCarrierPhase_norm' (ξ x : Space3) : ‖grazingCarrierPhase ξ x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- The `d⁻¹` envelope loss required by the infrared bank, including
the actual real phase coefficient, the cube-centre phase and the
normalization by `w`. The carrier parameter may be either sign. -/
theorem grazingTensorPhaseEnvelopes_uniform (χ : ContDiffBump (0 : Space3))
    (b : 𝓢(Space3, ℂ)) {H : Set Space3} (hH : IsCompact H) (hb : ∀ x ∉ H, b x = 0)
    (Z V J : ℝ) (hJ : 0 ≤ J) :
    ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧ ∀ (z ξ : Space3) {d K w : ℝ},
      ‖z‖ ≤ Z → ‖ξ‖ ≤ V * K → 0 < d → d ≤ 1 → 0 < K → 1 ≤ K * d →
      0 < w → d ≤ J * w → ∀ sine negative i j q,
      schwartzSeminormFamily ℝ Space3 ℂ q
        ((((w⁻¹ : ℝ) : ℂ) * grazingPhaseCoefficient sine negative *
          grazingCarrierPhase ξ z) •
          grazingTensorEnvelope χ i j b hH hb (grazingEnvelopeParameters z ξ d K)) ≤ S q / d := by
  obtain ⟨T, hT, hUniform⟩ := grazingTensorEnvelope_uniform χ b hH hb Z V
  refine ⟨fun q => J * T q, fun q => mul_nonneg hJ (hT q), ?_⟩
  intro z ξ d K w hz hξ hd hd₁ hK hKd hw hdw sine negative i j q
  let a := (((w⁻¹ : ℝ) : ℂ) * grazingPhaseCoefficient sine negative * grazingCarrierPhase ξ z)
  have ha : ‖a‖ ≤ J / d := by
    dsimp only [a]
    rw [norm_mul, norm_mul, grazingCarrierPhase_norm', mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
    refine (mul_le_of_le_one_right (inv_nonneg.mpr hw.le) (grazingPhaseCoefficient_norm ..)).trans ?_
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ hw hd).mpr (by simpa using hdw)
  refine (seminorm_complex_smul q a _).trans ?_
  calc
    _ ≤ (J / d) * T q :=
      mul_le_mul ha (hUniform z ξ hz hξ hd hd₁ hK hKd i j q) (by positivity) (by positivity)
    _ = _ := by ring


private def modulatedBump (b : Test) (z ξ : Space3) (d : ℝ) (y : Space3) : ℂ :=
  grazingCarrierPhase ξ y * (b (d⁻¹ • (y - z)) : ℂ)

private theorem modulatedBump_smooth (b : Test) (z ξ : Space3) (d : ℝ) :
    ContDiff ℝ ∞ (modulatedBump b z ξ d) := by
  have h : ContDiff ℝ ∞ (grazingCarrierPhase ξ) := by
    simpa using carrierPhase_smooth 0 ξ 1
  have hChart : ContDiff ℝ ∞ (fun y : Space3 => d⁻¹ • (y - z)) := by fun_prop
  exact h.mul ((Complex.ofRealCLM.contDiff.comp (b.smooth ⊤)).comp hChart)

private theorem modulatedBump_profile (b : Test) (z ξ : Space3) {d : ℝ} (hd : 0 < d)
    (x : Space3) :
    modulatedBump b z ξ d (z + d • x) =
      grazingCarrierPhase ξ (z + d • x) * complexify b x := by
  change grazingCarrierPhase ξ (z + d • x) * (b (d⁻¹ • ((z + d • x) - z)) : ℂ) =
    grazingCarrierPhase ξ (z + d • x) * (b x : ℂ)
  rw [add_comm z, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hd.ne', one_smul, add_comm]

def grazingRealModulatedBump (b : Test) (z ξ : Space3) (d : ℝ) (sine : Bool)
    (y : Space3) : ℝ :=
  b (d⁻¹ • (y - z)) * (if sine then Real.sin ⟪ξ, y⟫_ℝ else Real.cos ⟪ξ, y⟫_ℝ)

private theorem grazingRealModulatedBump_complex (b : Test) (z ξ : Space3) (d : ℝ) (sine : Bool) :
    (fun y => (grazingRealModulatedBump b z ξ d sine y : ℂ)) =
    fun y => grazingPhaseCoefficient sine false * modulatedBump b z ξ d y +
      grazingPhaseCoefficient sine true * modulatedBump b z (-ξ) d y := by
  funext y
  simp only [grazingRealModulatedBump, modulatedBump, grazingCarrierPhase, inner_neg_left,
    Complex.ofReal_mul, Complex.ofReal_neg]
  rw [mul_comm Complex.I (⟪ξ, y⟫_ℝ : ℂ), mul_comm Complex.I (-(⟪ξ, y⟫_ℝ : ℂ)),
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  cases sine <;> simp only [grazingPhaseCoefficient, Bool.false_eq_true, ↓reduceIte,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · ring
  · ring_nf
    rw [Complex.I_sq]
    ring

private theorem carrierPhase_add (ξ x y : Space3) :
    grazingCarrierPhase ξ (x + y) = grazingCarrierPhase ξ x * grazingCarrierPhase ξ y := by
  simp [grazingCarrierPhase, inner_add_right, mul_add, Complex.exp_add]

def grazingRawRealTensorComponent (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : Test) (z ξ : Space3) (d K w : ℝ) (sine : Bool) (y : Space3) : ℂ :=
  (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) * ((w⁻¹ : ℝ) : ℂ) * (((K ^ 3)⁻¹ : ℝ) : ℂ) *
    grazingCartesianTensor χ i j (fun q => (grazingRealModulatedBump b z ξ d sine q : ℂ)) y

private theorem complexify_zero_off (b : Test) {H : Set Space3} (hb : ∀ y ∉ H, b y = 0) :
    ∀ y ∉ H, complexify b y = 0 := by
  intro y hy
  change (b y : ℂ) = 0
  rw [hb y hy, Complex.ofReal_zero]

/-- The exact two-sign centered modulation identity for each raw
cosine or sine tensor component and the book normalization. -/
theorem grazingRawRealTensorComponent_modulated (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ x ∉ H, b x = 0)
    (z ξ : Space3) {d K w : ℝ} (hd : 0 < d) (hK : 0 < K) (sine : Bool) (x : Space3) :
    let e := fun negative (k : Space3) =>
      ((((w⁻¹ : ℝ) : ℂ) * grazingPhaseCoefficient sine negative * grazingCarrierPhase k z) •
        grazingTensorEnvelope χ i j (complexify b) hH (complexify_zero_off b hb)
          (grazingEnvelopeParameters z k d K))
    grazingRawRealTensorComponent χ i j b z ξ d K w sine (z + d • x) =
      (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) * (grazingCarrierPhase ξ (d • x) * e false ξ x +
        grazingCarrierPhase (-ξ) (d • x) * e true (-ξ) x) := by
  dsimp only [grazingRawRealTensorComponent]
  rw [grazingRealModulatedBump_complex,
    grazingCartesianTensor_linear χ i j (modulatedBump_smooth b z ξ d) (modulatedBump_smooth b z (-ξ) d)]
  dsimp only
  rw [grazingCartesianTensor_modulated χ i j (complexify b) (modulatedBump_smooth b z ξ d)
      z ξ hd hK (modulatedBump_profile b z ξ hd),
    grazingCartesianTensor_modulated χ i j (complexify b) (modulatedBump_smooth b z (-ξ) d)
      z (-ξ) hd hK (modulatedBump_profile b z (-ξ) hd)]
  simp only [carrierPhase_add, smul_apply, smul_eq_mul,
    grazingTensorEnvelope_apply, Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hK.ne']


/-- The rescaled component-envelope hypotheses used by the reciprocal
bank infrared estimate, with a common Schwartz family before the site,
cube scale, resolution, signed carrier and real phase are selected. -/
theorem grazingRawRealTensorComponent_envelopes (χ : ContDiffBump (0 : Space3))
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ x ∉ H, b x = 0)
    (Z V J : ℝ) (hJ : 0 ≤ J) :
    ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧ ∀ (z ξ : Space3) {d K w : ℝ},
      ‖z‖ ≤ Z → ‖ξ‖ ≤ V * K → 0 < d → d ≤ 1 → 0 < K → 1 ≤ K * d →
      0 < w → d ≤ J * w → ∀ sine,
      ∃ ePlus eMinus : Axis → Axis → 𝓢(Space3, ℂ),
        (∀ i j q, schwartzSeminormFamily ℝ Space3 ℂ q (ePlus i j) ≤ S q / d) ∧
        (∀ i j q, schwartzSeminormFamily ℝ Space3 ℂ q (eMinus i j) ≤ S q / d) ∧
        ∀ i j x, grazingRawRealTensorComponent χ i j b z ξ d K w sine (z + d • x) =
          (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) * (grazingCarrierPhase ξ (d • x) * ePlus i j x +
            grazingCarrierPhase (-ξ) (d • x) * eMinus i j x) := by
  obtain ⟨S, hS, bound⟩ := grazingTensorPhaseEnvelopes_uniform
    χ (complexify b) hH (complexify_zero_off b hb) Z V J hJ
  refine ⟨S, hS, ?_⟩
  intro z ξ d K w hz hξ hd hd₁ hK hKd hw hdw sine
  let e (negative : Bool) (k : Space3) (i j : Axis) :=
    ((((w⁻¹ : ℝ) : ℂ) * grazingPhaseCoefficient sine negative * grazingCarrierPhase k z) •
      grazingTensorEnvelope χ i j (complexify b) hH (complexify_zero_off b hb)
        (grazingEnvelopeParameters z k d K))
  refine ⟨e false ξ, e true (-ξ), ?_, ?_, ?_⟩
  · exact bound z ξ hz hξ hd hd₁ hK hKd hw hdw sine false
  · exact bound z (-ξ) hz (by simpa using hξ) hd hd₁ hK hKd hw hdw sine true
  · exact fun i j x => grazingRawRealTensorComponent_modulated χ i j b hH hb z ξ hd hK sine x


end QG.Scalar.Laboratory.NativePilotAdmission
