import QG.Recognition.Heat

/-! The polarized scalar error equals the square of the lifted distance.
The unsmoothed word needs no energy moment. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {B : Spectrum H} {hbar : ℝ}

theorem heatLiftKernel (v : H.E) (hv : B.bounded heatLift v = 0) : v = 0 := by
  have h : Graph (B.mult heatLift) v 0 := by
    rw [B.agrees _ heatLiftBB, everywhereGraph]
    exact hv
  have he := (graphZero B heatLiftBB.1).mp h
  have hz : B.law v Set.univ = 0 := by
    change ∀ᵐ x ∂B.law v, heatLift x = 0 at he
    rw [ae_iff] at he
    exact measure_mono_null (fun e _ => heatPos e) he
  simpa only [B.unit, one_apply_eq_self] using (lawZero B MeasurableSet.univ v).mp hz

theorem heatLiftTotal {ι : Type} (B : Spectrum H) {x : ι → H.E} (ht : Total x) :
    Total (fun i => B.bounded heatLift (x i)) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  apply heatLiftKernel (B := B)
  apply eqByTotal ht
  intro i
  rw [← heatStar, ← boundedAdj B heatLiftBB, ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span (Set.mem_range_self i))

theorem heatCross (hp : B.nonnegative) (v : H.E) (w : B.root.domain) :
    ((∫ e, (1 + e) * Real.exp (-e) ∂B.law (v + w)) -
      (∫ e, (1 + e) * Real.exp (-e) ∂B.law (v - w))) / 2 =
      2 * (⟪B.bounded heatLift v, formEmbedding hp w⟫_ℂ).re := by
  have he : ⟪(w : H.E), B.bounded heatForm v⟫_ℂ =
      conj ⟪v, B.bounded heatForm w⟫_ℂ := by
    have hstar : star heatForm = heatForm := by rw [heatForm, star_mul, heatStar, liftStar, mul_comm]
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, boundedAdj B heatFormBB, hstar]
  rw [heatDiagonal hp, heatDiagonal hp, heatLiftPair hp]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, he,
    Complex.add_re, Complex.sub_re, Complex.conj_re]
  ring

variable (D : Dynamics H hbar)

theorem smoothErrorEq (w : Words) (c : Coeff) (v : D.energy.root.domain)
    (he : combo D c = v) :
    smoothError (wordLaws D) (oneWord w) c =
      dist (D.energy.bounded heatLift (D.S.column w)) (formEmbedding D.positive v) ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, heatLiftNorm D.positive,
    ← heatCross D.positive, liftMoment D.positive (formEmbeddingGraph D.positive v)]
  simp only [smoothError, wordLaws, map_add, map_sub, comboSingle, he]

theorem smoothOfCore (hc : FormCore D) : SmoothCore (wordLaws D) := by
  refine ⟨(coherentDom D).mpr hc.1, ?_⟩
  intro w ε hε
  obtain ⟨v, _, hv⟩ := smoothImage D.positive (D.S.column w)
  obtain ⟨u, hu, hd⟩ := hc.2 v (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨c, hcc, he⟩ := (displacedSpan D _).mp hu
  refine ⟨c, hcc, ?_⟩
  rw [smoothErrorEq D w c u he, abs_of_nonneg (sq_nonneg _), ← hv, formDist]
  rwa [Real.sq_sqrt hε.le] at hd

def coherentImage : Submodule ℂ H.E :=
  ((Submodule.span ℂ (Set.range D.displaced)).comap D.energy.root.domain.subtype).map
    (formEmbedding D.positive)

theorem smoothClosure (hc : SmoothCore (wordLaws D)) (w : Words) :
    D.energy.bounded heatLift (D.S.column w) ∈ (coherentImage D).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨c, hcc, he⟩ := hc.2 w (ε ^ 2) (by positivity)
  let u : D.energy.root.domain := ⟨combo D c, comboForm D ((coherentDom D).mp hc.1) hcc⟩
  have hu : (u : H.E) ∈ Submodule.span ℂ (Set.range D.displaced) :=
    (displacedSpan D _).mpr ⟨_, hcc, rfl⟩
  refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
  rw [smoothErrorEq D w c u rfl, abs_of_nonneg (sq_nonneg _)] at he
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp he

theorem coreOfSmooth (ht : Total D.S.column) (hc : SmoothCore (wordLaws D)) : FormCore D := by
  have hd : Dense (coherentImage D : Set H.E) := by
    apply Dense.of_closure
    apply ((totalSpan _).mp (heatLiftTotal D.energy ht)).mono
    rw [← Submodule.topologicalClosure_coe]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact smoothClosure D hc w
  refine ⟨(coherentDom D).mp hc.1, ?_⟩
  intro v ε hε
  obtain ⟨y, ⟨w, hw, rfl⟩, he⟩ := Metric.mem_closure_iff.mp (hd (formEmbedding D.positive v)) ε hε
  exact ⟨w, hw, (formDist D.positive v w) ▸ pow_lt_pow_left₀ he dist_nonneg (by decide : 2 ≠ 0)⟩

theorem coreIffLaws (ht : Total D.S.column) :
    FormCore D ↔ ∃ μ, FourierLaws hbar (Matrix.gram ℂ D.S.column) μ ∧ SmoothCore μ := by
  refine ⟨fun hc => ⟨_, canonicalLaws D, smoothOfCore D hc⟩, ?_⟩
  rintro ⟨μ, hm, hc⟩
  rw [lawsUnique D hm] at hc
  exact coreOfSmooth D ht hc

end QG.Recognition
