import QG.Scalar.Laboratory.Resets.CubicPhaseNumber
import QG.Scalar.Geometry.Normalization.PriorGaussianVacuumTotal
import QG.Boson.Cylinder

/-! The ordinary coordinate vacuum cyclic space embeds isometrically into the
physical Fock space, matching every bounded cylinder applied to vacuum. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace NNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Recognition Boson Approximation
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private vacuumSchwartz vacuumSchwartz_apply vacuumSchwartz_toLp vacuumDensity
  vacuumDensity_measurable vacuumMeasure stdRead stdRead_measurePreserving
  characterMomentum characterMomentum_inner from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian

variable {n : ℕ} {H : Hilbert}

private abbrev CylinderTests (n : ℕ) := {f : (Fin n → ℝ) → ℂ // IsBoundedBorel f}

private def coordinateTest (f : CylinderTests n) : Osc n :=
  sqRep volume ((f.val ∘ stdRead n) * vacuumSchwartz n)

private theorem coordinateTest_mem (f : CylinderTests n) :
    MemLp ((f.val ∘ stdRead n) * (vacuumSchwartz n : Coord n → ℂ)) 2 volume :=
  bbTimes (bb_comp f.property (stdRead n).continuous.measurable) ((vacuumSchwartz n).memLp 2 volume)

private theorem coordinateTest_ae (f : CylinderTests n) :
    ⇑(coordinateTest f) =ᵐ[volume] fun x => f.val (stdRead n x) * vacuumSchwartz n x :=
  sqCoe (coordinateTest_mem f)

private def fockTest (S : Sectors H) (b : WhiteBasis) (f : CylinderTests n) : H.E :=
  (S.joint b n).bounded f.val S.vac

private theorem coordinateTest_char (a : Fin n → ℝ) :
    coordinateTest ⟨gaussChar a, gaussBB a⟩ =
      weylCoord 1 0 (characterMomentum a) (show Osc n from coordinateVacuum n) := by
  let g : Osc n := coordinateVacuum n
  have hg := (vacuumSchwartz n).coeFn_toLp 2 volume
  change ⇑(coordL2 (vacuumSchwartz n)) =ᵐ[volume] vacuumSchwartz n at hg
  rw [vacuumSchwartz_toLp] at hg
  change ⇑g =ᵐ[volume] vacuumSchwartz n at hg
  change _ = weylCoord 1 0 (characterMomentum a) g
  apply Lp.ext
  filter_upwards [coordinateTest_ae ⟨gaussChar a, gaussBB a⟩,
    weylCoord_apply 1 0 (characterMomentum a) g, hg] with x hf hw hx
  rw [hf, hw]
  simp only [smul_zero, sub_zero, div_one, characterMomentum_inner, hx, gaussChar, Complex.ofReal_neg]
  rw [mul_neg, neg_mul]

private theorem coordinateVacuum_momentum_total (n : ℕ) :
    Total (fun p : Coord n => weylCoord 1 0 p (show Osc n from coordinateVacuum n)) := by
  let g : Osc n := coordinateVacuum n
  have hg := (vacuumSchwartz n).coeFn_toLp 2 volume
  change ⇑(coordL2 (vacuumSchwartz n)) =ᵐ[volume] vacuumSchwartz n at hg
  rw [vacuumSchwartz_toLp] at hg
  change ⇑g =ᵐ[volume] vacuumSchwartz n at hg
  apply Geometry.PriorGaussian.momentum_total_of_bounded_nonzero (by norm_num) g
  · exact ⟨_, hg.mono fun x hx => hx ▸ (vacuumSchwartz n).norm_le_seminorm ℝ x⟩
  · filter_upwards [hg] with x hx
    rw [hx, vacuumSchwartz_apply, gaussian]
    exact mul_ne_zero
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (packet_norm_pos one_pos _ 0).ne'))
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

private theorem characterMomentum_surj (n : ℕ) : Function.Surjective (characterMomentum (n := n)) := by
  intro p
  let r := -Real.sqrt 2
  have hr : r ≠ 0 := neg_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  refine ⟨(r⁻¹ • p).ofLp, ?_⟩
  change r • (r⁻¹ • p) = p
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

private theorem coordinateChar_total (n : ℕ) :
    Total (fun a : Fin n → ℝ => coordinateTest ⟨gaussChar a, gaussBB a⟩) := by
  rw [totalSpan]
  apply ((totalSpan _).mp (coordinateVacuum_momentum_total n)).mono
  apply Submodule.span_mono
  rintro _ ⟨p, rfl⟩
  obtain ⟨a, ha⟩ := characterMomentum_surj n p
  exact ⟨a, (coordinateTest_char a).trans (congrArg (fun q =>
    weylCoord 1 0 q (show Osc n from coordinateVacuum n)) ha)⟩

private theorem coordinateTest_total (n : ℕ) : Total (coordinateTest (n := n)) := by
  rw [totalSpan]
  apply ((totalSpan _).mp (coordinateChar_total n)).mono
  apply Submodule.span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨gaussChar a, gaussBB a⟩, rfl⟩

private theorem coordinateTest_pair (S : Sectors H) (b : WhiteBasis) (f g : CylinderTests n) :
    ⟪coordinateTest f, coordinateTest g⟫_ℂ = ⟪fockTest S b f, fockTest S b g⟫_ℂ := by
  have hf := bbMul (bbStar f.property) g.property
  rw [coordinateTest, coordinateTest, sqInner (coordinateTest_mem f) (coordinateTest_mem g),
    fockTest, fockTest, boundedPair _ f.property g.property, boundedDiag _ hf, S.joint_vac]
  have hg := integral_map (μ := vacuumMeasure n) (stdRead n).continuous.measurable.aemeasurable
    hf.1.aestronglyMeasurable
  rw [(stdRead_measurePreserving n).map_eq, vacuumMeasure,
    integral_withDensity_eq_integral_smul (vacuumDensity_measurable n)] at hg
  rw [hg]
  congr 1
  funext x
  simp only [Pi.mul_apply, Function.comp_apply, Pi.star_apply, map_mul, vacuumDensity, NNReal.smul_def,
    NNReal.coe_pow, coe_nnnorm, Complex.star_def, Complex.real_smul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

private theorem cylinderVacuumEmbedding_exists (S : Sectors H) (b : WhiteBasis) (n : ℕ) :
    ∃ V : Osc n →ₗᵢ[ℂ] H.E, ∀ f : CylinderTests n, V (coordinateTest f) = fockTest S b f := by
  let K := (Submodule.span ℂ (Set.range (fockTest S b (n := n)))).topologicalClosure
  let fK (f : CylinderTests n) : K := ⟨fockTest S b f, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self f))⟩
  have htotal : Total fK := by
    rw [totalSpan, dense_iff_closure_eq,
      Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    apply Set.eq_univ_of_forall
    intro y
    change (y : H.E) ∈ closure (K.subtype '' (Submodule.span ℂ (Set.range fK) : Set K))
    rw [← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
    exact y.property
  have hg : Matrix.gram ℂ (coordinateTest (n := n)) = Matrix.gram ℂ fK :=
    Matrix.ext fun f g => coordinateTest_pair S b f g
  have hclosed : IsClosed (K : Set H.E) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace K := hclosed.completeSpace_coe
  obtain ⟨U, hU⟩ := totalEquiv (coordinateTest_total n) htotal hg
  exact ⟨K.subtypeₗᵢ.comp U.toLinearIsometry, fun f => congrArg Subtype.val (hU f)⟩

private def cylinderVacuumEmbedding (S : Sectors H) (b : WhiteBasis) (n : ℕ) :
    Osc n →ₗᵢ[ℂ] H.E :=
  (cylinderVacuumEmbedding_exists S b n).choose

private theorem cylinderVacuumEmbedding_test (S : Sectors H) (b : WhiteBasis) (f : CylinderTests n) :
    cylinderVacuumEmbedding S b n (coordinateTest f) = fockTest S b f :=
  (cylinderVacuumEmbedding_exists S b n).choose_spec f

private theorem cylinderVacuumEmbedding_phase (S : Sectors H) (b : WhiteBasis)
    (B : Fin n → Fin n → Fin n → ℝ) (t : ℝ) :
    cylinderVacuumEmbedding S b n (coordinateCubicPhase B t) =
      S.cylinder b (wickCubic_measurable B) t S.vac := by
  let f : CylinderTests n := ⟨wave t ∘ wickCubic B, bb_comp (waveBB t) (wickCubic_measurable B)⟩
  have h : coordinateCubicPhase B t = coordinateTest f := by
    apply Lp.ext
    have hg := (vacuumSchwartz n).coeFn_toLp 2 volume
    change ⇑(coordL2 (vacuumSchwartz n)) =ᵐ[volume] vacuumSchwartz n at hg
    rw [vacuumSchwartz_toLp] at hg
    filter_upwards [coordinateCubicPhase_ae B t, coordinateTest_ae f, hg] with x hx hf hg
    simp only [hx, hf, hg, f, Function.comp_apply]
    rfl
  rw [h, cylinderVacuumEmbedding_test]
  rfl

end QG.Scalar.Laboratory
