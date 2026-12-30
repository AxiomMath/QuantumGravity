import QG.Scalar.BlackHoles.Records.Outgoing.RotorSpatialFourier
import QG.Recognition.Fourier

/-! Hilbert-valued spatial characteristic functions in the radian-normalized chart. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Records

open ScalarModel Recognition

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private def spatialPhase (s k : Space3) : ℂ := cis ⟪k,s⟫_ℝ

private theorem spatialPhase_norm (s k : Space3) : ‖spatialPhase s k‖ = 1 := by
  rw [spatialPhase, cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem spatialPhase_memLp (s : Space3) : MemLp (spatialPhase s) ∞ volume :=
  memLp_top_of_bound (by unfold spatialPhase cis; fun_prop) 1
    (ae_of_all _ fun a => (spatialPhase_norm s a).le)

private def spatialModulate (s : Space3) :
    Lp V 2 (volume : Measure Space3) →L[ℂ] Lp V 2 (volume : Measure Space3) :=
  (ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure Space3) ∞ 2 2
    ((spatialPhase_memLp s).toLp (spatialPhase s))

omit [CompleteSpace V] in
private theorem spatialModulate_ae (s : Space3) (f : Lp V 2 (volume : Measure Space3)) :
    ⇑(spatialModulate s f) =ᵐ[volume] fun k => spatialPhase s k • f k := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2)
    ((spatialPhase_memLp s).toLp (spatialPhase s)) f,
    (spatialPhase_memLp s).coeFn_toLp] with k hk hw
  change spatialModulate s f k = _ at hk
  rw [hk]
  change ((spatialPhase_memLp s).toLp (spatialPhase s) k) • f k = _
  rw [hw]

private def spatialTranslate (s : Space3) :
    Lp V 2 (volume : Measure Space3) →L[ℂ] Lp V 2 (volume : Measure Space3) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun q : Space3 => q + s)
    (measurePreserving_add_right volume s)).toContinuousLinearMap

omit [CompleteSpace V] in
private theorem spatialTranslate_ae (s : Space3) (f : Lp V 2 (volume : Measure Space3)) :
    ⇑(spatialTranslate s f) =ᵐ[volume] fun q => f (q + s) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume s)

private theorem spatialInverse_modulate (s : Space3) (f : Lp V 2 (volume : Measure Space3)) :
    rotorSpatialInverse V (spatialModulate s f) = spatialTranslate s (rotorSpatialInverse V f) := by
  let T := rotorSpatialInverse V
  let C := {g : Lp V 2 (volume : Measure Space3) | T (spatialModulate s g) = spatialTranslate s (T g)}
  have hc : IsClosed C :=
    isClosed_eq (T.continuous.comp (spatialModulate s).continuous)
      ((spatialTranslate s).continuous.comp T.continuous)
  apply hc.closure_subset_iff.mpr ?_ ((Lp.simpleFunc.dense (E := V) (μ := (volume : Measure Space3))
    (p := 2) (by norm_num)) f)
  intro g hg
  let g₀ : Lp.simpleFunc V 2 (volume : Measure Space3) := ⟨g, hg⟩
  have hi : Integrable g volume :=
    ((SimpleFunc.memLp_iff_integrable (p := 2) (by norm_num) (by norm_num)).mp
      (Lp.simpleFunc.memLp g₀)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun g₀)
  let h := spatialModulate s g
  have hih : Integrable h volume := by
    apply hi.norm.mono' (Lp.aestronglyMeasurable h)
    filter_upwards [spatialModulate_ae s g] with k hk
    change ‖h k‖ ≤ ‖g k‖
    rw [hk, norm_smul, spatialPhase_norm, one_mul]
  have hT (g : Lp V 2 (volume : Measure Space3)) (hi : Integrable g volume) :
      ⇑(T g) =ᵐ[volume] fun q =>
        (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ • ∫ k : Space3, cis ⟪k,q⟫_ℝ • g k := by
    simpa only [T, Lp.toLp_coeFn] using rotorSpatialInverse_ae hi (Lp.memLp g)
  change T h = spatialTranslate s (T g)
  apply Lp.ext
  filter_upwards [hT h hih, spatialTranslate_ae s (T g),
    (measurePreserving_add_right volume s).quasiMeasurePreserving.ae (hT g hi)] with q h₁ h₂ h₃
  change T h q = spatialTranslate s (T g) q
  rw [h₁, h₂, h₃]
  congr 1
  apply integral_congr_ae
  filter_upwards [spatialModulate_ae s g] with k hk
  rw [hk, smul_smul]
  simp only [spatialPhase, cis, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- The squared Hilbert norm density in a spatial momentum section. -/
def rotorSpatialLaw (f : Lp V 2 (volume : Measure Space3)) : Measure Space3 :=
  Recognition.weight volume (fun k => (‖f k‖ : ℂ))

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem rotorSpatialLaw_finite (f : Lp V 2 (volume : Measure Space3)) :
    IsFiniteMeasure (rotorSpatialLaw f) :=
  weightFinite ((Lp.memLp f).norm.ofReal)

theorem rotorSpatialLaw_autocorrelation (f : Lp V 2 (volume : Measure Space3)) (s : Space3) :
    charFun (rotorSpatialLaw f) s = ∫ q : Space3,
      ⟪rotorSpatialInverse V f q, rotorSpatialInverse V f (q + s)⟫_ℂ := by
  let T := rotorSpatialInverse V
  have h₁ : charFun (rotorSpatialLaw f) s = ⟪f, spatialModulate s f⟫_ℂ := by
    let g (k : Space3) : ℂ := ‖f k‖
    have hg : MemLp g 2 volume := (Lp.memLp f).norm.ofReal
    change charFun (Recognition.weight volume g) s = _
    rw [charFun_apply, L2.inner_def]
    refine (weightIntegral hg (fun k : Space3 => Complex.exp ((⟪k,s⟫_ℝ : ℂ) * Complex.I))).trans ?_
    apply integral_congr_ae
    filter_upwards [spatialModulate_ae s f] with k hk
    rw [hk, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [g, spatialPhase, cis, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Complex.ofReal_pow, Complex.real_smul,
      RCLike.ofReal_eq_complex_ofReal]
    rw [mul_comm Complex.I, mul_comm]
  rw [h₁, ← T.inner_map_map, spatialInverse_modulate, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spatialTranslate_ae s (T f)] with q hq
  rw [hq]

end QG.Scalar.Records
