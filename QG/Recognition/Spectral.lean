import QG.Recognition.Resolution

/-! Generation of a spectral resolution from a total family of test laws. The input vectors
may be dependent and the scalar laws may vanish. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {X A ι : Type} [MeasurableSpace X] {H : Hilbert}
    {v w : H.E} {f g : X → ℂ} {F : TestsL2 X A} {R : Action F H}

theorem finiteMeasureExt {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s, MeasurableSet s → μ.real s = ν.real s) : μ = ν := by
  ext s hs
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp (h _ hs)

theorem cyclicMatch (B : PVM H X) {μ : Measure X} (h : Represents R v μ)
    (hp : ∀ s, MeasurableSet s → B.P s v = h.vec (ind s)) :
    B.law v = μ ∧ ∀ g, B.eval g v = h.vec g := by
  let := B.finite v
  let := h.finite
  have he : B.law v = μ := by
    apply finiteMeasureExt
    intro s hs
    rw [B.mass v _ hs]
    apply Complex.ofReal_injective
    rw [← B.expect hs, hp _ hs, h.diagonal (bbLp _ (indBB hs)), indIntegral _ hs]
  subst μ
  have hu : (B.repr v).iso.toContinuousLinearMap = h.iso.toContinuousLinearMap := by
    apply onTotal (indTotal (B.law v))
    intro s
    exact (B.indicator s.property v).trans (hp _ s.property)
  exact ⟨rfl, fun g => DFunLike.congr_fun hu (sqRep _ g)⟩

theorem spectralOfLaws {x : ι → H.E} {μ : ι → Measure X} (hx : Total x)
    (h : ∀ i, Represents R (x i) (μ i)) :
    ∃ S : Spectral H X, (∀ i, S.law (x i) = μ i) ∧ ∀ a, S.bounded (F.val a) = R.U a := by
  obtain ⟨B, hp⟩ := existsPVM hx h
  have he (i : ι) := cyclicMatch B (h i) (fun s hs => hp s hs i)
  refine ⟨B.spectral, fun i => (he i).1, fun a => ?_⟩
  apply onTotal hx
  intro i
  change B.bdd (F.val a) (x i) = _
  rw [B.bddEval (F.bb a), (he i).2, (h i).test]

variable (S : Spectral H X)

theorem graphSpectral (hf : Measurable f) :
    Graph (S.mult f) v w ↔ MemLp f 2 (S.law v) ∧ (fromSpectral S).eval f v = w := by
  rw [canonicalMult S hf]
  exact (fromSpectral S).graphIff hf

theorem multMem (hf : Measurable f) (v : H.E) :
    v ∈ (S.mult f).domain ↔ MemLp f 2 (S.law v) :=
  (S.domain _ hf _).trans (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).symm

theorem graphNorm (hf : Measurable f) (h : Graph (S.mult f) v w) :
    ‖w‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂S.law v := by
  obtain ⟨hm, rfl⟩ := (graphSpectral S hf).mp h
  exact ((fromSpectral S).repr v).norm hm

theorem graphDiag (hf : Measurable f) (h : Graph (S.mult f) v w) :
    ⟪v, w⟫_ℂ = ∫ x, f x ∂S.law v := by
  obtain ⟨hm, rfl⟩ := (graphSpectral S hf).mp h
  exact ((fromSpectral S).repr v).diagonal hm

theorem boundedEval (hf : IsBoundedBorel f) (v : H.E) :
    S.bounded f v = (fromSpectral S).eval f v := by
  rw [canonicalBounded S hf, (fromSpectral S).bddEval hf]

theorem boundedDiag (hf : IsBoundedBorel f) (v : H.E) :
    ⟪v, S.bounded f v⟫_ℂ = ∫ x, f x ∂S.law v := by
  rw [canonicalBounded S hf]
  exact (fromSpectral S).bddDiag hf v

theorem boundedNorm (hf : IsBoundedBorel f) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) :
    ‖S.bounded f‖ ≤ C := by
  rw [canonicalBounded S hf]
  exact (fromSpectral S).bddNorm hf hc hb

theorem boundedMul (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (v : H.E) :
    S.bounded f (S.bounded g v) = S.bounded (f * g) v := by
  rw [canonicalBounded S hf, canonicalBounded S hg, canonicalBounded S (bbMul hf hg)]
  exact (fromSpectral S).bddMul hf hg v

theorem boundedAdj (hf : IsBoundedBorel f) : (S.bounded f).adjoint = S.bounded (star f) := by
  rw [canonicalBounded S hf, canonicalBounded S (bbStar hf)]
  exact (fromSpectral S).bddAdj hf

theorem boundedPair (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (v w : H.E) :
    ⟪S.bounded f v, S.bounded g w⟫_ℂ = ⟪v, S.bounded (star f * g) w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, boundedAdj S hf, boundedMul S (bbStar hf) hg]

theorem boundedInd {s : Set X} (hs : MeasurableSet s) : S.bounded (ind s) = S.P s := by
  rw [canonicalBounded S (indBB hs)]
  exact (fromSpectral S).bddInd hs

theorem boundedOne (v : H.E) : S.bounded 1 v = v := by
  rw [← indUniv, boundedInd S MeasurableSet.univ, S.unit, one_apply_eq_self]

theorem lawMass (v : H.E) : (S.law v).real Set.univ = ‖v‖ ^ 2 := by
  rw [S.mass _ _ MeasurableSet.univ, S.unit, one_apply_eq_self]

theorem lawZero {s : Set X} (hs : MeasurableSet s) (v : H.E) :
    S.law v s = 0 ↔ S.P s v = 0 := by
  let := S.finite v
  rw [← measureReal_eq_zero_iff, S.mass _ _ hs, sq_eq_zero_iff, norm_eq_zero]

theorem operatorDiag {T U : Op H} (h : ∀ v, ⟪v, T v⟫_ℂ = ⟪v, U v⟫_ℂ) : T = U := by
  ext w
  apply ext_inner_left ℂ
  intro v
  rw [polarPair v w (T v) (T w), polarPair v w (U v) (U w)]
  simp only [← map_smul, ← map_sub, ← map_add, h]

end QG.Recognition
