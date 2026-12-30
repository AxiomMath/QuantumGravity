import QG.Scalar.Scattering.UpperClock.TrialRows.InactiveSpectrum
import QG.Scalar.Scattering.UpperClock.Operators.UpperFitSpectral
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-! The joint Borel calculus of the bounded commuting coordinates used
for the upper trial energy and its spatial momentum. -/

noncomputable section
open Set MeasureTheory Topology WeakDual QG.ScalarModel QG.Recognition QG.Spectral
open scoped IsMulCommutative

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)

variable {H : Hilbert} {ι : Type} [Fintype ι]

private theorem real_character_of_selfAdjoint {A : Type*} [CommCStarAlgebra A]
    (χ : characterSpace ℂ A) {t : A} (ht : IsSelfAdjoint t) :
    ((χ t).re : ℂ) = χ t := by
  have hχ : star (χ t) = χ t := by rw [← map_star, ht.star_eq]
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im]
    have h := congrArg Complex.im hχ
    change (starRingEnd ℂ (χ t)).im = (χ t).im at h
    rw [Complex.conj_im] at h
    linarith

set_option maxHeartbeats 600000 in
/-- A finite commuting tuple of bounded self-adjoint operators has a
joint Borel resolution whose every coordinate is the given operator.
The character space is used through its compact image in the real
coordinate space, which carries the required Borel structure. -/
theorem exists_jointBoundedSpectrum (T : ι → Op H)
    (hT : ∀ i, IsSelfAdjoint (T i)) (hComm : ∀ i j, Commute (T i) (T j)) :
    ∃ S : Spectral H (ι → ℝ),
      ∀ i, (marginal S (measurable_pi_apply i)).spectral.mult freq = everywhere (T i) := by
  let A₀ := StarAlgebra.adjoin ℂ (range T)
  have hPair : (range T).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hComm i j
  have hStar : (range T).Pairwise (fun x y => Commute x (star y)) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    rw [(hT j).star_eq]
    exact hComm i j
  let : IsMulCommutative A₀ := StarAlgebra.isMulCommutative_adjoin ℂ
    (by rintro _ ⟨i, rfl⟩; exact (hT i).isStarNormal) hPair hStar
  let A := A₀.topologicalClosure
  let : IsClosed (A : Set (Op H)) := StarSubalgebra.isClosed_topologicalClosure A₀
  let : CStarAlgebra A := StarSubalgebra.cstarAlgebra A
  let : IsMulCommutative A := StarSubalgebra.isMulCommutative_topologicalClosure A₀
  let : CommCStarAlgebra A := inferInstance
  let t (i : ι) : A := ⟨T i, A₀.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩
  let q (χ : characterSpace ℂ A) (i : ι) : ℝ := (χ (t i)).re
  have hq : Continuous q := by
    apply continuous_pi
    intro i
    exact Complex.continuous_re.comp (gelfandTransform ℂ A (t i)).continuous
  let K := range q
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_range hq)
  let k : C(characterSpace ℂ A, K) := ⟨fun χ => ⟨q χ, ⟨χ, rfl⟩⟩, hq.subtype_mk _⟩
  let C : C(K, ℂ) →⋆ₐ[ℂ] Op H :=
    A.subtype.comp ((gelfandStarTransform A).symm.toStarAlgHom.comp
      (ContinuousMap.compStarAlgHom' ℂ ℂ k))
  obtain ⟨S, hS⟩ := exists_spectral_of_continuousFit C
  let J := (marginal S (measurable_subtype_coe : Measurable (Subtype.val : K → ι → ℝ))).spectral
  refine ⟨J, fun i => graphExt fun v w => ?_⟩
  let f : C(K, ℂ) := ⟨fun z => (z.val i : ℂ),
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)⟩
  have hc : C f = T i := by
    have he : f.comp k = gelfandStarTransform A (t i) := by
      apply ContinuousMap.ext
      intro χ
      change ((χ (t i)).re : ℂ) = χ (t i)
      exact real_character_of_selfAdjoint χ (show star (t i) = t i from Subtype.ext (hT i).star_eq)
    change ((gelfandStarTransform A).symm (f.comp k) : Op H) = T i
    rw [he, StarAlgEquiv.symm_apply_apply]
  have hf : IsBoundedBorel (⇑f) := ⟨f.continuous.measurable, ‖f‖, f.norm_coe_le_norm⟩
  change Graph (((marginal J (measurable_pi_apply i)).spectral).mult freq) v w ↔
    Graph (everywhere (T i)) v w
  rw [marginalGraph _ (measurable_pi_apply i) freqMeas,
    marginalGraph S measurable_subtype_coe (freqMeas.comp (measurable_pi_apply i))]
  change Graph (S.mult f) v w ↔ Graph (everywhere (T i)) v w
  rw [S.agrees _ hf, hS, hc]

/-- An everywhere-defined self-adjoint coordinate determines every
Borel event of its real spectral resolution. -/
theorem boundedCoordinate_cut_eq {S T : Spectrum H} {U : Op H}
    (hS : S.operator = everywhere U) (hT : T.operator = everywhere U)
    {D : Set ℝ} (hD : MeasurableSet D) : S.P D = T.P D := by
  have h := spectralCut_eq_on_reducingProjection S T U U 1 hS hT (show IsStarProjection (1 : Op H) from ⟨show (1 : Op H) * 1 = 1 from one_mul _, star_one _⟩)
    (fun _ _ => Commute.one_left _) (fun _ _ => Commute.one_left _) rfl hD
  simpa only [mul_one] using h

end QG.Scalar.Scattering
