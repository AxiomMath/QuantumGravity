import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedLattice
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Fourier completeness on the original tagged cube measure. -/

noncomputable section

open Filter MeasureTheory Set WithLp
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Torus3 := UnitAddTorus (Fin 3)

private theorem measurable_box (a : Fin 3 → ℝ) (l : ℝ) :
    MeasurableSet (oneDateCoordinateBox a l) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

private theorem scale_preserving {l : ℝ} (hl : 0 < l) :
    MeasurePreserving (fun x : Fin 3 → ℝ => l • x)
      (ENNReal.ofReal l ^ 3 • volume) volume := by
  have hdet : Matrix.det (Matrix.diagonal (fun _ : Fin 3 => l)) = l ^ 3 := by
    simp [Matrix.det_diagonal, Finset.prod_const]
  have hnonzero : Matrix.det (Matrix.diagonal (fun _ : Fin 3 => l)) ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero _ hl.ne'
  have h := Real.smul_map_diagonal_volume_pi hnonzero
  have hlin : ⇑(Matrix.toLin' (Matrix.diagonal (fun _ : Fin 3 => l))) =
      fun x : Fin 3 → ℝ => l • x := by
    funext x i
    simp [Matrix.diagonal_toLin', LinearMap.pi_apply]
  rw [hlin, hdet, abs_of_pos (pow_pos hl _), ENNReal.ofReal_pow hl.le] at h
  have hm : Measurable (fun x : Fin 3 → ℝ => l • x) := by fun_prop
  exact ⟨hm, (Measure.map_smul _ hm.aemeasurable).trans h⟩

private theorem scale_preimage_box (a : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) :
    (fun x : Fin 3 → ℝ => l • x) ⁻¹' oneDateCoordinateBox a l =
      oneDateCoordinateBox (fun i => a i / l) 1 := by
  ext x
  simp only [mem_preimage, oneDateCoordinateBox, mem_univ_pi, mem_Ioc, Pi.smul_apply, smul_eq_mul]
  have he (i : Fin 3) : a i / l + 1 = (a i + l) / l := by field_simp
  simp_rw [he, div_lt_iff₀ hl, le_div_iff₀ hl, mul_comm l]

private def torusUnitBox (a : Fin 3 → ℝ) (x : Torus3) : Fin 3 → ℝ :=
  (UnitAddTorus.measurableEquivPiIoc a x).1

private theorem torusUnitBox_preserving (a : Fin 3 → ℝ) :
    MeasurePreserving (torusUnitBox a) volume
      (volume.restrict (oneDateCoordinateBox a 1)) := by
  have h : (oneDateCoordinateBox a 1) = {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)} := by
    ext x
    simp [oneDateCoordinateBox]
  rw [h]
  exact (measurePreserving_subtype_coe (μa := volume)
    (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))).comp
      (UnitAddTorus.measurePreserving_equivPiIoc a)

/-- Read a torus angle as an ordinary momentum in its enlarged cube, using
the cube's lower corner to choose its representative. -/
def oneDateCubeTorusRead {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
    (B : OneDateCubeGeometry C side) (Q : ι) (x : Torus3) : Space3 :=
  toLp 2 (side Q • torusUnitBox (fun i => B.lower Q i / side Q) x)

/-- Normalized torus Haar measure times the actual cube volume pushes
forward to the original restricted Lebesgue measure. -/
theorem oneDateCubeTorusRead_preserving {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
    (B : OneDateCubeGeometry C side) (Q : ι) :
    MeasurePreserving (oneDateCubeTorusRead B Q)
      (ENNReal.ofReal (side Q) ^ 3 • (volume : Measure Torus3))
      ((volume : Measure Space3).restrict (C.cube Q)) := by
  let l := side Q
  let a := B.lower Q
  have hScale := (scale_preserving (B.positive Q)).restrict_preimage (measurable_box a l)
  rw [scale_preimage_box a (B.positive Q), Measure.restrict_smul] at hScale
  exact (B.coordinates_preserving Q).symm.comp
    (hScale.comp ((torusUnitBox_preserving (fun i => a i / l)).smul_measure (ENNReal.ofReal l ^ 3)))

/-- The same literal cube wave, after reading torus coordinates, is the
negative-index torus monomial with the original cube normalization. -/
theorem oneDateCubeTorusRead_wave {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
    (B : OneDateCubeGeometry C side) (p : ι × Fin 3) (n : Fin 3 → ℤ) (x : Torus3) :
    oneDateFourierWave side (oneDateLatticeSite side p n) (oneDateCubeTorusRead B p.1 x) =
      ((side p.1 ^ (-3/2 : ℝ) : ℝ) : ℂ) * UnitAddTorus.mFourier (-n) x := by
  let l := side p.1
  let a := fun i => B.lower p.1 i / l
  let y := torusUnitBox a x
  have hy (i : Fin 3) : (y i : UnitAddCircle) = x i := by
    exact congrFun ((UnitAddTorus.measurableEquivPiIoc a).symm_apply_apply x) i
  have harg :
      -Complex.I * (⟪toLp 2 (l • y), (oneDateLatticeSite side p n).position⟫_ℝ : ℝ) =
        ∑ i, 2 * (Real.pi : ℂ) * Complex.I * ((-n i : ℤ) : ℂ) * (y i : ℂ) := by
    rw [PiLp.inner_apply]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change -Complex.I * ((⟪l * y i, (2 * Real.pi / l) * (n i : ℝ)⟫_ℝ : ℝ) : ℂ) = _
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    have hne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (B.positive p.1).ne'
    field_simp [hne]
  unfold oneDateFourierWave
  change _ * Complex.exp (-Complex.I *
    (⟪toLp 2 (l • y), (oneDateLatticeSite side p n).position⟫_ℝ : ℝ)) = _
  rw [harg, Complex.exp_sum]
  congr 1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← hy i, fourier_coe_apply]
  simp

private theorem torus_ae_zero_of_coeff {f : Torus3 → ℂ} (hf : MemLp f 2 volume)
    (h : ∀ n, UnitAddTorus.mFourierCoeff f n = 0) : f =ᵐ[volume] 0 := by
  let g := hf.toLp f
  let b := UnitAddTorus.mFourierBasis (d := Fin 3)
  have hz : g = 0 := by
    apply b.repr.injective
    apply lp.ext
    funext n
    change b.repr g n = b.repr (0 : Lp ℂ 2 (volume : Measure Torus3)) n
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, UnitAddTorus.mFourierBasis_repr]
    have he : UnitAddTorus.mFourierCoeff g n = UnitAddTorus.mFourierCoeff f n := by
      unfold UnitAddTorus.mFourierCoeff
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      change UnitAddTorus.mFourier (-n) x • g x = UnitAddTorus.mFourier (-n) x • f x
      rw [show g x = f x from hx]
    exact he.trans (h n)
  have hzero := Lp.coeFn_zero ℂ (2 : ℝ≥0∞) (volume : Measure Torus3)
  rw [← hz] at hzero
  exact hf.coeFn_toLp.symm.trans hzero

/-- Vanishing of every literal reciprocal lattice coefficient forces a
square-integrable amplitude to vanish on the original restricted cube. -/
theorem oneDateCubeFourier_ae_zero {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
    (B : OneDateCubeGeometry C side) (p : ι × Fin 3) {g : Space3 → ℂ}
    (hg : MemLp g 2 ((volume : Measure Space3).restrict (C.cube p.1)))
    (h : ∀ n : Fin 3 → ℤ,
      (∫ k in C.cube p.1, conj (oneDateFourierWave side (oneDateLatticeSite side p n) k) * g k) = 0) :
    g =ᵐ[(volume : Measure Space3).restrict (C.cube p.1)] 0 := by
  let μ := (volume : Measure Space3).restrict (C.cube p.1)
  let l := side p.1
  let read := oneDateCubeTorusRead B p.1
  let j := ENNReal.ofReal l ^ 3
  let c : ℂ := (l ^ (-3/2 : ℝ) : ℝ)
  let f := g ∘ read
  have hl : 0 < l := B.positive p.1
  have hj : j ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hl)
  have hjfin : j ≠ ∞ := (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hl _).ne'
  have hm : MeasurePreserving read (j • (volume : Measure Torus3)) μ :=
    oneDateCubeTorusRead_preserving B p.1
  have hf_scaled : MemLp f 2 (j • (volume : Measure Torus3)) := hg.comp_measurePreserving hm
  have hf := hf_scaled.smul_measure (c := j⁻¹) (ENNReal.inv_ne_top.mpr hj)
  rw [smul_smul, ENNReal.inv_mul_cancel hj hjfin, one_smul] at hf
  have hcoeff (n : Fin 3 → ℤ) : UnitAddTorus.mFourierCoeff f n = 0 := by
    let d (k : Space3) := conj (oneDateFourierWave side (oneDateLatticeSite side p (-n)) k) * g k
    have hd : AEStronglyMeasurable d μ :=
      (oneDateFourierWave_memLp C side _ (B.finite_cube p.1)).star.aestronglyMeasurable.mul
        hg.aestronglyMeasurable
    have hi := integral_map hm.aemeasurable (hm.map_eq.symm ▸ hd)
    rw [hm.map_eq] at hi
    change (∫ k, d k ∂μ) = ∫ x, d (read x) ∂(j • (volume : Measure Torus3)) at hi
    have he (x : Torus3) : d (read x) = c * (UnitAddTorus.mFourier (-n) x • f x) := by
      dsimp only [d, read, c, f, Function.comp_apply]
      rw [oneDateCubeTorusRead_wave, map_mul, Complex.conj_ofReal, neg_neg,
        ← UnitAddTorus.mFourier_neg, smul_eq_mul, mul_assoc]
    rw [show (∫ k, d k ∂μ) = 0 from h (-n)] at hi
    simp_rw [he] at hi
    rw [integral_smul_measure, integral_const_mul, Complex.real_smul] at hi
    have hjc : ((j.toReal : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hj, hjfin⟩)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hjc)).resolve_left hc
  have hzero := torus_ae_zero_of_coeff hf hcoeff
  have hscaled : f =ᵐ[j • (volume : Measure Torus3)] 0 := by
    rw [Filter.EventuallyEq, ae_iff, Measure.smul_apply, smul_eq_mul]
    exact mul_eq_zero.mpr (Or.inr (ae_iff.mp hzero))
  have hz : NullMeasurableSet {k : Space3 | g k = 0} μ :=
    hg.aestronglyMeasurable.aemeasurable.nullMeasurable (measurableSet_singleton (0 : ℂ))
  have he := hm.measure_preimage hz.compl
  rw [Filter.EventuallyEq, ae_iff] at hscaled ⊢
  exact he.symm.trans hscaled

section Tagged

variable {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private def sliceMeasure (C : TaggedCubes ι) (p : ι × Fin 3) :
    Measure (TaggedCubes.Point ι) :=
  ((volume : Measure Space3).restrict (C.cube p.1)).map (Prod.mk p)

omit [Countable ι] in
private theorem sliceEmbedding (p : ι × Fin 3) :
    MeasurableEmbedding (Prod.mk p : Space3 → TaggedCubes.Point ι) := by
  refine ⟨fun _ _ h => congrArg Prod.snd h, measurable_prodMk_left, fun s hs => ?_⟩
  have he : (Prod.mk p : Space3 → TaggedCubes.Point ι) '' s = {p} ×ˢ s := by
    ext x
    simp [Prod.ext_iff, eq_comm, and_comm]
  rw [he]
  exact (measurableSet_singleton p).prod hs

private theorem momentumMeasure_eq_sum (C : TaggedCubes ι) :
    C.momentumMeasure = Measure.sum (sliceMeasure C) := by
  rw [TaggedCubes.momentumMeasure, Measure.count, Measure.prod_sum_left,
    Measure.restrict_sum _ C.measurable_onCube]
  congr 1
  funext p
  rw [Measure.dirac_prod, Measure.restrict_map measurable_prodMk_left C.measurable_onCube]
  rfl

/-- A square-integrable tagged amplitude whose coefficients all vanish is
zero almost everywhere for the original tagged momentum measure. -/
theorem oneDateTaggedLattice_ae_zero (B : OneDateCubeGeometry C side)
    {g : TaggedCubes.Point ι → ℂ} (hg : MemLp g 2 C.momentumMeasure)
    (h : ∀ label : (ι × Fin 3) × (Fin 3 → ℤ),
      (∫ x, conj (oneDateTaggedLatticeWave side label x) * g x ∂C.momentumMeasure) = 0) :
    g =ᵐ[C.momentumMeasure] 0 := by
  rw [momentumMeasure_eq_sum C]
  apply Measure.ae_sum_iff.mpr
  intro p
  change ∀ᵐ x ∂sliceMeasure C p, g x = 0
  rw [sliceMeasure, (sliceEmbedding p).ae_map_iff]
  have hle : sliceMeasure C p ≤ C.momentumMeasure := by
    rw [momentumMeasure_eq_sum C]
    exact Measure.le_sum _ p
  have hgp : MemLp (fun k => g (p, k)) 2 (volume.restrict (C.cube p.1)) :=
    (hg.mono_measure hle).comp_of_map measurable_prodMk_left.aemeasurable
  apply oneDateCubeFourier_ae_zero B p hgp
  intro n
  let d (x : TaggedCubes.Point ι) := conj (oneDateTaggedLatticeWave side (p, n) x) * g x
  have hi : Integrable d C.momentumMeasure :=
    (oneDateTaggedLatticeWave_memLp B (p, n)).star.integrable_mul hg
  have hz : (∫ x, d x ∂C.momentumMeasure) = 0 := h (p, n)
  rw [momentumMeasure_eq_sum C] at hi hz
  rw [integral_sum_measure hi, tsum_eq_single p] at hz
  · rw [sliceMeasure, (sliceEmbedding p).integral_map] at hz
    simpa [d, oneDateTaggedLatticeWave, TaggedCubes.taggedMode] using hz
  · intro q hq
    rw [sliceMeasure, (sliceEmbedding q).integral_map]
    simp [d, oneDateTaggedLatticeWave, TaggedCubes.taggedMode, hq]

private theorem taggedLattice_orthogonal_eq_bot (B : OneDateCubeGeometry C side) :
    (Submodule.span ℂ (range (fun label =>
      (oneDateTaggedLatticeWave_memLp B label).toLp (oneDateTaggedLatticeWave side label))))ᗮ =
      ⊥ := by
  apply le_antisymm ?_ bot_le
  intro g hg
  rw [Submodule.mem_bot]
  apply Lp.ext
  refine (oneDateTaggedLattice_ae_zero B (Lp.memLp g) fun label => ?_).trans
    (Lp.coeFn_zero _ _ _).symm
  have hz := (Submodule.mem_orthogonal _ _).mp hg _
    (Submodule.subset_span (mem_range_self label))
  rw [L2.inner_def] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [(oneDateTaggedLatticeWave_memLp B label).coeFn_toLp] with x hx
  rw [RCLike.inner_apply, hx, mul_comm]

/-- The literal reciprocal lattices, indexed by cube tag, polarization,
and integer frequency, form a Hilbert basis in the tagged momentum space. -/
def oneDateTaggedLatticeBasis (B : OneDateCubeGeometry C side) :
    HilbertBasis ((ι × Fin 3) × (Fin 3 → ℤ)) ℂ (Lp ℂ 2 C.momentumMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot (oneDateTaggedLattice_orthonormal B)
    (taggedLattice_orthogonal_eq_bot B)

@[simp]
theorem oneDateTaggedLatticeBasis_apply (B : OneDateCubeGeometry C side)
    (label : (ι × Fin 3) × (Fin 3 → ℤ)) :
    oneDateTaggedLatticeBasis B label =
      (oneDateTaggedLatticeWave_memLp B label).toLp (oneDateTaggedLatticeWave side label) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) label

end Tagged
end QG.Scalar.Laboratory
