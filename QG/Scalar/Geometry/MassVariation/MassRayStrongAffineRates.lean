import QG.Scalar.Geometry.MassVariation.MassRayStrongCanonicalLoad
import QG.Scalar.Geometry.MassVariation.MassRayStrongInputJets

/-! The affine rate suppliers on the full strong parameter space, with
physical comparison on Schwartz auxiliary perturbations. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048

open private spatialJetMemLp_three_of_two spatialDifferentialWord_add
  spatialDifferentialWord_const_smul from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private HasSmoothLpRepresentative.word_linComb HasSmoothLpRepresentative.add
  HasSmoothLpRepresentative.word_sum from QG.Scalar.Geometry.MassVariation.MassRayStrongCanonicalLoad

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev StrongRayParameter := ℝ × (AuxiliarySlot → ScalarCompletion 6)

/-- The dense physical comparison parameters have Schwartz auxiliary
increments, represented in the original order-six completion. -/
def SchwartzAuxiliaryParameters : Set StrongRayParameter :=
  {z | ∃ b : AuxiliarySlot → Test, ∀ q, z.2 q = includeScalar 6 (b q)}

/-- The exact auxiliary fields associated with an order-six increment. -/
def nativeAuxiliaryIncrement (u : AuxiliarySlot → ScalarCompletion 6) : Aux :=
  ((dirichletValue 4 (u (false, none)), fun i => dirichletValue 4 (u (false, some i))),
    dirichletValue 4 (u (true, none)), fun i => dirichletValue 4 (u (true, some i)))

theorem nativeAuxiliaryIncrement_slot (u : AuxiliarySlot → ScalarCompletion 6) (q : AuxiliarySlot) :
    auxiliarySlot (nativeAuxiliaryIncrement u) q = ⇑(dirichletValue 4 (u q)) := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

theorem nativeAuxiliaryIncrement_schwartz {z : StrongRayParameter}
    (hz : z ∈ SchwartzAuxiliaryParameters) (q : AuxiliarySlot) :
    ∀ m : ℕ, ContDiff ℝ m (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) := by
  obtain ⟨b,hb⟩ := hz
  rw [nativeAuxiliaryIncrement_slot, hb q, dirichletValue_test]
  exact fun m => (b q).smooth m

variable {n : ℕ∞ω} {U : Set StrongRayParameter}

private theorem rayAffine_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : Function3}
    (hf : SpatialJetMemLp p f) (hg : SpatialJetMemLp p g) (l : List Axis) :
    HasSmoothLpRepresentative n U SchwartzAuxiliaryParameters p
      (fun z => spatialDerivative (f + z.1 • g) l) := by
  let L := (hf.memLp l).toLp (spatialDerivative f l)
  let M := (hg.memLp l).toLp (spatialDerivative g l)
  refine ⟨fun z => L + z.1 • M, contDiffOn_const.add (contDiffOn_fst.smul contDiffOn_const), fun z _ => ?_⟩
  have hs (m : ℕ) : ContDiff ℝ m (z.1 • g) := (hg.smooth m).const_smul z.1
  have he := spatialDifferentialWord_add hf.smooth hs l
  rw [spatialDifferentialWord_const_smul] at he
  filter_upwards [Lp.coeFn_add L (z.1 • M), Lp.coeFn_smul z.1 M,
    (hf.memLp l).coeFn_toLp, (hg.memLp l).coeFn_toLp] with x hx hs h₁ h₂
  change (L + z.1 • M) x = spatialDifferentialWord (f + z.1 • g) l x
  change L x = spatialDifferentialWord f l x at h₁
  change M x = spatialDifferentialWord g l x at h₂
  simp only [he, hx, hs, Pi.add_apply, Pi.smul_apply, h₁, h₂]

/-- Fixed physical rate profiles and their free-ray increments supply
affine smooth maps for both rate norms on the whole parameter space. -/
theorem strongRate_rayAffine {f g : Function3} (hf : SpatialJetMemLp 2 f) (hg : SpatialJetMemLp 2 g) :
    StrongRate n U SchwartzAuxiliaryParameters (fun z => f + z.1 • g) :=
  ⟨fun l _ => rayAffine_lp hf hg l,
    fun l _ => rayAffine_lp (spatialJetMemLp_three_of_two hf) (spatialJetMemLp_three_of_two hg) l⟩

/-- One spatial derivative of any independent strong auxiliary slot
supplies both rate norms on the whole parameter space. -/
theorem strongRate_auxiliaryIncrement (q : AuxiliarySlot) (i : Axis) :
    StrongRate n U SchwartzAuxiliaryParameters
      (fun z => partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) i) := by
  let π : StrongRayParameter →L[ℝ] ScalarCompletion 6 := ContinuousLinearMap.proj q ∘L
    ContinuousLinearMap.snd ℝ ℝ (AuxiliarySlot → ScalarCompletion 6)
  have hr {p : ℝ≥0∞} [Fact (1 ≤ p)] (l : List Axis) (T : ScalarCompletion 6 →L[ℝ] SpatialLp p)
      (hT : ∀ b : Test, ⇑(T (includeScalar 6 b)) =ᵐ[volume] spatialDerivative b (l ++ [i])) :
      HasSmoothLpRepresentative n U SchwartzAuxiliaryParameters p
        (fun z => spatialDerivative (partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) i) l) := by
    have hp : ContDiff ℝ n (fun z : StrongRayParameter => z.2) := contDiff_snd
    have hπ : ContDiff ℝ n (fun z : StrongRayParameter => π z) := (contDiff_pi.mp hp) q
    have hT' : ContDiff ℝ n (fun z : ScalarCompletion 6 => T z) :=
      ContinuousLinearMap.contDiff (E := ScalarCompletion 6) (F := SpatialLp p) T
    refine ⟨T ∘ π, (hT'.comp hπ).contDiffOn, fun z hz => ?_⟩
    obtain ⟨b,hb⟩ := hz
    change ⇑(T (z.2 q)) =ᵐ[volume] spatialDerivative (partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) i) l
    rw [nativeAuxiliaryIncrement_slot, hb q, dirichletValue_test]
    simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using hT (b q)
  constructor
  · intro l hl
    exact hr l (strongScalarDerivativeTwo (l ++ [i]) (by simp)
      (by simp; omega))
      (strongScalarDerivativeTwo_test _ _ _)
  · intro l hl
    exact hr l (strongScalarDerivativeThree (l ++ [i]) (by simp)
      (by simp; omega))
      (strongScalarDerivativeThree_test _ _ _)

end QG.Scalar.Geometry.Dirichlet
