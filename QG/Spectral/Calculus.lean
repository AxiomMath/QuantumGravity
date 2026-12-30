import QG.Recognition.JointDomains

/-! Calculus on maximal graphs. The product criterion retains the first
domain even when the scalar product of the two symbols is bounded. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {X : Type} [MeasurableSpace X] {A : Spectral H X}
    {v w y : H.E} {f g : X → ℂ}

theorem graphUnique {T : PartialOp H} (h : Graph T v w) (k : Graph T v y) : w = y :=
  h.choose_spec.symm.trans k.choose_spec

theorem graphExists {T : PartialOp H} : v ∈ T.domain ↔ ∃ u, Graph T v u :=
  ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h⟩ => h.choose⟩

theorem graphBounded (A : Spectral H X) (hf : IsBoundedBorel f) (v : H.E) :
    Graph (A.mult f) v (A.bounded f v) := by
  rw [A.agrees f hf, everywhereGraph]

theorem graphCongr (A : Spectral H X) (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[A.law v] g) : Graph (A.mult f) v w ↔ Graph (A.mult g) v w := by
  rw [graphSpectral A hf, graphSpectral A hg]
  have hmm := memLp_congr_ae (p := 2) he
  rw [hmm]
  exact and_congr_right fun h => by rw [evalCongr A (hmm.mpr h) h he]

theorem graphOne (A : Spectral H X) (v : H.E) : Graph (A.mult 1) v v := by
  simpa only [boundedOne] using graphBounded A bbOne v

theorem graphSmul (hf : Measurable f) (h : Graph (A.mult f) v w) (c : ℂ) :
    Graph (A.mult (c • f)) v (c • w) := by
  obtain ⟨hm, rfl⟩ := (graphSpectral A hf).mp h
  exact (graphSpectral A (hf.const_smul c)).mpr
    ⟨hm.const_smul c, ((fromSpectral A).repr v).smul c hm⟩

theorem graphConst (A : Spectral H X) (v : H.E) (c : ℂ) :
    Graph (A.mult fun _ => c) v (c • v) := by
  have h := graphSmul bbOne.1 (graphOne A v) c
  rwa [show c • (1 : X → ℂ) = fun _ => c by ext; simp] at h

theorem graphAdd (hf : Measurable f) (hg : Measurable g) (h : Graph (A.mult f) v w)
    (k : Graph (A.mult g) v y) : Graph (A.mult (f + g)) v (w + y) := by
  obtain ⟨hm, rfl⟩ := (graphSpectral A hf).mp h
  obtain ⟨hn, rfl⟩ := (graphSpectral A hg).mp k
  exact (graphSpectral A (hf.add hg)).mpr
    ⟨hm.add hn, ((fromSpectral A).repr v).add hm hn⟩

theorem graphAddIff (hf : Measurable f) (hg : Measurable g) (k : Graph (A.mult g) v y) :
    Graph (A.mult (f + g)) v (w + y) ↔ Graph (A.mult f) v w := by
  refine ⟨fun h => ?_, fun h => graphAdd hf hg h k⟩
  simpa only [neg_one_smul, add_neg_cancel_right] using
    graphAdd (hf.add hg) (hg.const_smul (-1 : ℂ)) h (graphSmul hg k (-1))

theorem shiftGraph (B : Spectrum H) (c : ℝ) (v w : H.E) :
    Graph (B.mult fun e => (e + c : ℝ)) v (w + c • v) ↔ Graph B.operator v w := by
  have h := graphAddIff (w := w) freqMeas (bbConst (X := ℝ) (c : ℂ)).1
    (graphConst B v c)
  rw [show (fun e : ℝ => ((e + c : ℝ) : ℂ)) = freq + (fun _ => (c : ℂ)) by
    ext; simp [freq], ← Complex.coe_smul]
  exact h

theorem bandLimit (A : Spectral H X) (hf : Measurable f) (v : H.E) :
    Tendsto (fun n => A.P (band f n) v) atTop (𝓝 v) :=
  (fromSpectral A).bandLimit hf v

theorem cutGraph (A : Spectral H X) (hf : Measurable f) (v : H.E) (n : ℕ) :
    Graph (A.mult f) (A.P (band f n) v) (A.bounded (cut f n) v) := by
  rw [canonicalMult A hf, canonicalBounded A (cutBB hf n)]
  exact (fromSpectral A).bandGraph hf v n

/-- All band equations are equivalent to the strong cut limit. -/
theorem graphBandIff (A : Spectral H X) (hf : Measurable f) :
    Graph (A.mult f) v w ↔ ∀ n, A.bounded (cut f n) v = A.P (band f n) w := by
  rw [graphCuts A hf]
  constructor
  · intro hl n
    apply tendsto_nhds_unique (f := fun m => A.P (band f n) (A.bounded (cut f m) v))
      _ (((A.P _).continuous.tendsto _).comp hl)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [← boundedInd A (bandMeas hf n), boundedMul A (indBB (bandMeas hf n)) (cutBB hf m)]
    have he : ind (band f n) * cut f m = cut f n := by
      ext x
      by_cases h : x ∈ band f n
      · have h' : x ∈ band f m := (show ‖f x‖ ≤ (n : ℝ) from h).trans (Nat.cast_le.mpr hm)
        simp [ind, cut, h, h']
      simp [ind, cut, h]
    rw [he]
  · intro h
    simp_rw [h]
    exact bandLimit A hf w

theorem multClosed (A : Spectral H X) (hf : Measurable f) : (A.mult f).IsClosed := by
  change IsClosed ((A.mult f).graph : Set (H.E × H.E))
  have he : ((A.mult f).graph : Set (H.E × H.E)) =
      ⋂ n, {p | A.bounded (cut f n) p.1 = A.P (band f n) p.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact graphMem.symm.trans (graphBandIff A hf)
  rw [he]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

theorem boundedAfterGraph (hf : Measurable f) (hg : IsBoundedBorel g)
    (h : Graph (A.mult f) v w) : Graph (A.mult (g * f)) v (A.bounded g w) := by
  have hm := (multMem A hf v).mp h.choose
  have hp := bbTimes hg hm
  refine (graphSpectral A (hg.1.mul hf)).mpr ⟨hp, ?_⟩
  have ht := ((A.bounded g).continuous.tendsto _).comp ((graphCuts A hf v w).mp h)
  let rep : Represents (fromSpectral A).action v (A.law v) := (fromSpectral A).repr v
  apply tendsto_nhds_unique _ ht
  apply ((rep.iso.continuous.tendsto _).comp (sqCut hf hp)).congr
  intro n
  have he : (band f n).indicator (g * f) = g * cut f n := by
    ext x
    by_cases h : x ∈ band f n <;> simp [cut, h]
  simp only [Function.comp_apply, he, boundedMul A hg (cutBB hf n),
    boundedEval A (bbMul hg (cutBB hf n))]
  rfl

/-- The vector law after an unbounded multiplier has density |f|². -/
theorem graphLaw (hf : Measurable f) (h : Graph (A.mult f) v w) :
    A.law w = weight (A.law v) f := by
  let := A.finite w
  have hm := (multMem A hf v).mp h.choose
  let := weightFinite hm
  refine finiteMeasureExt fun s hs => ?_
  rw [A.mass _ _ hs, weightReal hm hs, ← integral_indicator hs, ← boundedInd A hs,
    graphNorm A ((indBB hs).1.mul hf) (boundedAfterGraph hf (indBB hs) h)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by by_cases hx : x ∈ s <;> simp [ind, hx]

theorem productMem (hf : Measurable f) (hg : Measurable g) (h : Graph (A.mult f) v w) :
    w ∈ (A.mult g).domain ↔ v ∈ (A.mult (g * f)).domain := by
  rw [A.domain g hg, A.domain _ (hg.mul hf), graphLaw hf h, weight,
    integrable_withDensity_iff_integrable_smul' (hf.norm.pow_const 2).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, Pi.mul_apply, norm_mul,
    mul_pow, mul_comm (‖g _‖ ^ 2)]

theorem graphProduct (hf : Measurable f) (hg : Measurable g) (h : Graph (A.mult f) v w) :
    Graph (A.mult g) w y ↔ Graph (A.mult (g * f)) v y := by
  have step {z : H.E} (hz : Graph (A.mult (g * f)) v z) : Graph (A.mult g) w z := by
    obtain ⟨hm, rfl⟩ := (graphSpectral A (hg.mul hf)).mp hz
    let rep : Represents (fromSpectral A).action v (A.law v) := (fromSpectral A).repr v
    apply (graphCuts A hg w _).mpr
    apply ((rep.iso.continuous.tendsto _).comp (sqCut hg hm)).congr
    intro n
    have he : (band g n).indicator (g * f) = cut g n * f := by
      ext x
      by_cases h : x ∈ band g n <;> simp [cut, h]
    simp only [Function.comp_apply, he]
    exact ((graphSpectral A ((cutBB hg n).1.mul hf)).mp
      (boundedAfterGraph hf (cutBB hg n) h)).2
  refine ⟨fun k => ?_, step⟩
  obtain ⟨z, hz⟩ := graphExists.mp ((productMem hf hg h).mp k.choose)
  rwa [graphUnique k (step hz)]

theorem boundedPreserves (hf : Measurable f) (hg : IsBoundedBorel g)
    (h : Graph (A.mult f) v w) :
    Graph (A.mult f) (A.bounded g v) (A.bounded g w) := by
  rw [graphProduct hg.1 hf (graphBounded A hg v), mul_comm f]
  exact boundedAfterGraph hf hg h

end QG.Spectral
