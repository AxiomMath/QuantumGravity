import QG.Recognition.ScalarLaws

/-! The positive energy half-line and the square-root form domain. Lift the
form norm to the original Hilbert norm by multiplication by √(1+e). -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {X : Type} [MeasurableSpace X] {v w : H.E}

theorem multOnBounded (B : Spectral H X) {f g : X → ℂ} (hf : Measurable f)
    (hg : IsBoundedBorel g) (hfg : IsBoundedBorel (f * g)) (v : H.E) :
    Graph (B.mult f) (B.bounded g v) (B.bounded (f * g) v) := by
  rw [canonicalMult B hf, (fromSpectral B).limitIff]
  apply ((fromSpectral B).bandLimit hf _).congr
  intro n
  change B.P (band f n) _ = _
  rw [← boundedInd B (bandMeas hf n), boundedMul B (indBB (bandMeas hf n)) hfg,
    ← canonicalBounded B (cutBB hf n), boundedMul B (cutBB hf n) hg]
  have he : ind (band f n) * (f * g) = cut f n * g := by
    ext x
    by_cases hx : x ∈ band f n <;> simp [ind, cut, hx]
  rw [he]

theorem realSymmetric (B : Spectral H X) {f : X → ℝ} (hf : Measurable f) :
    (B.mult fun x => f x).IsFormalAdjoint (B.mult fun x => f x) := by
  have hs := B.real _ hf
  have he := LinearPMap.adjoint_isFormalAdjoint hs.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hs] at he

variable {B : Spectrum H} (hp : B.nonnegative)

theorem positiveAE (hp : B.nonnegative) (v : H.E) : ∀ᵐ e ∂B.law v, 0 ≤ e := by
  have he := (lawZero B measurableSet_Iio v).mpr
    (show B.P (Set.Iio 0) v = 0 by rw [hp, zero_apply])
  simp only [ae_iff, not_le]
  exact he

def rad (e : ℝ) : ℂ := Real.sqrt e

def scaleForm (e : ℝ) : ℝ := Real.sqrt (1 + max 0 e)

def liftForm (e : ℝ) : ℂ := scaleForm e

theorem radMeas : Measurable rad := by unfold rad; fun_prop

theorem liftMeas : Measurable liftForm := by unfold liftForm scaleForm; fun_prop

theorem radSq {e : ℝ} (h : 0 ≤ e) : ‖rad e‖ ^ 2 = e := by
  rw [rad, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h]

theorem liftSq {e : ℝ} (h : 0 ≤ e) : ‖liftForm e‖ ^ 2 = 1 + e := by
  rw [liftForm, scaleForm, max_eq_right h, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]

include hp in
theorem rootDom (v : H.E) : v ∈ B.root.domain ↔ Integrable (fun e => e) (B.law v) := by
  change v ∈ (B.mult rad).domain ↔ _
  rw [B.domain _ radMeas]
  exact integrable_congr ((positiveAE hp v).mono fun _ he => radSq he)

include hp in
theorem liftDom (v : H.E) :
    v ∈ (B.mult liftForm).domain ↔ Integrable (fun e => 1 + e) (B.law v) := by
  rw [B.domain _ liftMeas]
  exact integrable_congr ((positiveAE hp v).mono fun _ he => liftSq he)

include hp in
theorem rootIffLift (v : H.E) : v ∈ B.root.domain ↔ v ∈ (B.mult liftForm).domain := by
  let := B.finite v
  rw [rootDom hp, liftDom hp]
  refine ⟨(integrable_const 1).add, fun h => ?_⟩
  simpa [Pi.sub_def] using h.sub (integrable_const 1)

include hp in
theorem rootMoment (h : Graph B.root v w) : ‖w‖ ^ 2 = ∫ e, e ∂B.law v := by
  rw [graphNorm B radMeas h]
  exact integral_congr_ae ((positiveAE hp v).mono fun _ he => radSq he)

include hp in
theorem liftMoment (h : Graph (B.mult liftForm) v w) :
    ‖w‖ ^ 2 = ∫ e, 1 + e ∂B.law v := by
  rw [graphNorm B liftMeas h]
  exact integral_congr_ae ((positiveAE hp v).mono fun _ he => liftSq he)

include hp in
def formEmbedding : B.root.domain →ₗ[ℂ] H.E :=
  (B.mult liftForm).toFun.comp (Submodule.inclusion (fun v hv => (rootIffLift hp v).mp hv))

theorem formEmbeddingGraph (hp : B.nonnegative) (v : B.root.domain) :
    Graph (B.mult liftForm) v (formEmbedding hp v) :=
  ⟨(rootIffLift hp _).mp v.property, rfl⟩

include hp in
theorem formNorm (v : B.root.domain) :
    ‖formEmbedding hp v‖ ^ 2 = ‖(v : H.E)‖ ^ 2 + ‖B.root v‖ ^ 2 := by
  let := B.finite v
  have he : Graph B.root v (B.root v) := ⟨v.property, rfl⟩
  rw [liftMoment hp (formEmbeddingGraph hp v), rootMoment hp he,
    integral_add (integrable_const 1) ((rootDom hp _).mp v.property), integral_const,
    Measure.real, ← measureReal_def, lawMass B, smul_eq_mul, mul_one]

include hp in
theorem formDist (v w : B.root.domain) :
    dist (formEmbedding hp v) (formEmbedding hp w) ^ 2 =
      ‖(v : H.E) - w‖ ^ 2 + ‖B.root v - B.root w‖ ^ 2 := by
  rw [dist_eq_norm, ← map_sub, formNorm hp, LinearPMap.map_sub, Submodule.coe_sub]

end QG.Recognition
