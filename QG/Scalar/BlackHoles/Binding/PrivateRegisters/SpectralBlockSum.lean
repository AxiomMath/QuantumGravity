import QG.Spectral.Calculus
import QG.Spectral.SumGraph

/-! Spectral direct sums of arbitrary block resolutions. The graph test uses the
coordinates of both vectors in the given Hilbert sum. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Binding.SpectralBlockSum

open QG.ScalarModel QG.Recognition QG.Spectral

private abbrev BorelTest (X : Type) [MeasurableSpace X] :=
  {f : X → ℂ // IsBoundedBorel f}

private def borelTests (X : Type) [MeasurableSpace X] : TestsL2 X (BorelTest X) where
  val := Subtype.val
  bb := Subtype.property
  total μ _ := by
    rw [totalSpan]
    apply ((totalSpan _).mp (indTotal μ)).mono
    apply Submodule.span_mono
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨ind s.val, indBB s.property⟩, rfl⟩
  unit := ⟨1, bbOne⟩
  one := rfl
  prod f g := ⟨f.val * g.val, bbMul f.property g.property⟩
  mul _ _ := rfl
  adj f := ⟨star f.val, bbStar f.property⟩
  star_eq _ := rfl

variable {H : Hilbert} {ι X : Type} [MeasurableSpace X] {K : ι → Hilbert}
  (U : H.E ≃ₗᵢ[ℂ] lp (fun i => (K i).E) 2) (B : ∀ i, Spectral (K i) X)

private theorem block_le (f : BorelTest X) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, ‖f.val x‖ ≤ c) (v : H.E) (i : ι) :
    ‖(B i).bounded f.val (U v i)‖ ≤ c * ‖U v i‖ :=
  ((B i).bounded f.val).le_of_opNorm_le (boundedNorm _ f.property hc hf) _

private def blockImage (f : BorelTest X) (v : H.E) : lp (fun i => (K i).E) 2 :=
  ⟨fun i => (B i).bounded f.val (U v i), by
    obtain ⟨c, hc, hf⟩ := bbBound f.property
    exact (show Memℓp (fun i => c * ‖U v i‖) 2 from
      (lp.memℓp (U v)).norm.const_smul c).mono (block_le U B f hc hf v)⟩

private theorem blockImage_apply (f : BorelTest X) (v : H.E) (i : ι) :
    blockImage U B f v i = (B i).bounded f.val (U v i) := rfl

private def blockMap (f : BorelTest X) : H.E →ₗ[ℂ] H.E where
  toFun v := U.symm (blockImage U B f v)
  map_add' v w := by
    rw [← map_add]
    congr 1
    apply lp.ext
    funext i
    simp only [lp.coeFn_add, Pi.add_apply, blockImage_apply, map_add]
  map_smul' c v := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    apply lp.ext
    funext i
    simp only [lp.coeFn_smul, Pi.smul_apply, blockImage_apply, map_smul]

private def blockOp (f : BorelTest X) : Op H := by
  let c := (bbBound f.property).choose
  refine (blockMap U B f).mkContinuous c (fun v => ?_)
  have hc : 0 ≤ c := (bbBound f.property).choose_spec.1
  have hf (x : X) : ‖f.val x‖ ≤ c := (bbBound f.property).choose_spec.2 x
  change ‖U.symm (blockImage U B f v)‖ ≤ c * ‖v‖
  rw [LinearIsometryEquiv.norm_map, ← U.norm_map v,
    ← Real.norm_of_nonneg hc, ← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro i
  rw [blockImage_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
  exact block_le U B f hc hf v i

private theorem blockOp_apply (f : BorelTest X) (v : H.E) (i : ι) :
    U (blockOp U B f v) i = (B i).bounded f.val (U v i) := by
  change U (U.symm (blockImage U B f v)) i = _
  rw [U.apply_symm_apply, blockImage_apply]

private theorem equiv_ext {v w : H.E} (he : ∀ i, U v i = U w i) : v = w :=
  U.injective (lp.ext (funext he))

private def blockAction : Action (borelTests X) H where
  U := blockOp U B
  unit := by
    ext v
    apply equiv_ext U
    intro i
    rw [blockOp_apply, one_apply_eq_self]
    exact boundedOne _ _
  mul f g := by
    ext v
    apply equiv_ext U
    intro i
    change U (blockOp U B ((borelTests X).prod f g) v) i =
      U (blockOp U B f (blockOp U B g v)) i
    simp only [blockOp_apply]
    exact (boundedMul _ f.property g.property _).symm
  adj f := by
    ext v
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right, ← U.inner_map_map w,
      ← U.inner_map_map (blockOp U B f w), lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    change ⟪U w i, U (blockOp U B ((borelTests X).adj f) v) i⟫_ℂ =
      ⟪U (blockOp U B f w) i, U v i⟫_ℂ
    rw [blockOp_apply, blockOp_apply]
    change ⟪U w i, (B i).bounded (star f.val) (U v i)⟫_ℂ = _
    rw [← boundedAdj _ f.property, ContinuousLinearMap.adjoint_inner_right]

private theorem blockLaw (j : Sigma fun i => (K i).E) :
    Represents (blockAction U B) (directSumVector U j) ((B j.1).law j.2) := by
  refine ⟨(B j.1).finite j.2, fun f => ?_⟩
  change ⟪directSumVector U j, blockOp U B f (directSumVector U j)⟫_ℂ =
    ∫ x, f.val x ∂(B j.1).law j.2
  rw [directSumInner, blockOp_apply, directSumVector, U.apply_symm_apply,
    lp.single_apply_self, boundedDiag _ f.property]

private theorem blockSpectrum_exists : ∃ S : Spectral H X,
    ∀ f : BorelTest X, S.bounded f.val = blockOp U B f := by
  obtain ⟨S, _, hS⟩ := spectralOfLaws (directSumTotal U) (blockLaw U B)
  exact ⟨S, hS⟩

/-- The resolution on the original carrier, with each block acting diagonally
in the specified Hilbert sum. -/
def blockSpectrum : Spectral H X := (blockSpectrum_exists U B).choose

/-- The bounded Borel calculus acts by the given block calculus in every coordinate. -/
theorem blockSpectrum_bounded {f : X → ℂ} (hf : IsBoundedBorel f) (v : H.E) (i : ι) :
    U ((blockSpectrum U B).bounded f v) i = (B i).bounded f (U v i) := by
  have he := (blockSpectrum_exists U B).choose_spec ⟨f, hf⟩
  change (blockSpectrum U B).bounded f = blockOp U B ⟨f, hf⟩ at he
  rw [he]
  exact blockOp_apply U B ⟨f, hf⟩ v i

/-- Each measurable cut is exactly the sum of the cuts of the block resolutions. -/
theorem blockSpectrum_cut {s : Set X} (hs : MeasurableSet s) (v : H.E) (i : ι) :
    U ((blockSpectrum U B).P s v) i = (B i).P s (U v i) := by
  simpa only [boundedInd _ hs] using blockSpectrum_bounded U B (indBB hs) v i

private theorem normSquares (v : H.E) : HasSum (fun i => ‖U v i‖ ^ 2) (‖v‖ ^ 2) := by
  have hs := (lp.memℓp (U v)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have ht := lp.norm_rpow_eq_tsum (by norm_num) (U v)
  norm_num [LinearIsometryEquiv.norm_map] at hs ht
  exact ht.symm ▸ hs.hasSum

/-- The scalar law on any vector is the sum of the scalar laws on its coordinates. -/
theorem blockSpectrum_law (v : H.E) :
    (blockSpectrum U B).law v = Measure.sum (fun i => (B i).law (U v i)) := by
  let S := blockSpectrum U B
  let := S.finite v
  ext s hs
  have hn := normSquares U (S.P s v)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ s), ← measureReal_def, S.mass _ _ hs,
    ← hn.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hn.summable,
    Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  let := (B i).finite (U v i)
  rw [blockSpectrum_cut U B hs,
    ← (B i).mass _ _ hs, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ s)]

/-- The maximal multiplication graph is the coordinatewise block graph on the
full carrier, so the output vector is square summable across the blocks. -/
theorem blockSpectrum_graph {f : X → ℂ} (hf : Measurable f) (v w : H.E) :
    Graph ((blockSpectrum U B).mult f) v w ↔
      ∀ i, Graph ((B i).mult f) (U v i) (U w i) := by
  simp only [graphBandIff _ hf]
  constructor
  · intro h i n
    rw [← blockSpectrum_bounded U B (cutBB hf n), h n,
      blockSpectrum_cut U B (bandMeas hf n)]
  · intro h n
    apply equiv_ext U
    intro i
    rw [blockSpectrum_bounded U B (cutBB hf n), blockSpectrum_cut U B (bandMeas hf n)]
    exact h i n

end QG.Scalar.Binding.SpectralBlockSum
