import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenChart
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! If the original complementary label map fills its labelled space,
so does the spectator-preserving chart on the full recoil product. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.BH.OldSource
open QG.Scalar.Records.RotorFubini (productFubini)
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalFrozenChart

open private atRecoil from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenChart

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {s : IdleLaw.Setting} {hr : 0 < r s.1}
  {n m : ℕ} {frames : QG.Canonical.BH.IdleLaw.Frames s n m} {S : Sections x frames}
  (L : Labelled a (r s.1) hr S) (D : Split x.H x.H x.H)

private abbrev labelsMeasure := (a.released.placement (r s.1)).labelMeasure

variable [IsSeparable (labelsMeasure (a := a) (s := s))]

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

/-- The original labelled first factor and the full optical spectator
span the entire labelled field whenever the first-factor read is onto. -/
theorem read_surjective (hL : Function.Surjective L.labels) :
    Function.Surjective (read L D) := by
  let μ := labelsMeasure (a := a) (s := s)
  let V := (read L D).toLinearMap.range
  have hclosed : IsClosed (V : Set (Lp x.H.E 2 μ)) :=
    (read L D).isometry.isUniformInducing.isComplete_range.isClosed
  intro u
  change u ∈ V
  apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (fun z => z ∈ V) _ _ hclosed
  · intro v E hE hμ
    let I (z : x.H.E) := indicatorConstLp (μ := μ) 2 hE hμ.ne z
    let T : x.H.E →ₗ[ℂ] Lp x.H.E 2 μ :=
      { toFun := I
        map_add' := fun _ _ => indicatorConstLp_add.symm
        map_smul' := by
          intro t z
          apply Lp.ext
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hμ.ne) (c := t • z),
            indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hμ.ne) (c := z), Lp.coeFn_smul t (I z)]
            with q hq hz ht
          change I (t • z) q = (t • I z) q
          rw [hq, ht, Pi.smul_apply, hz]
          by_cases hq : q ∈ E <;> simp [hq] }
    let K := μ.real E ^ ((2 : ℝ)⁻¹)
    have hK : 0 ≤ K := by unfold K; positivity
    have hbound (z : x.H.E) : ‖T z‖ ≤ K * ‖z‖ := by
      change ‖indicatorConstLp (μ := μ) 2 hE hμ.ne z‖ ≤ _
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
      simp [K, mul_comm, one_div]
    let F := T.mkContinuous K hbound
    have hm : ∀ z w, I (L.split.pair z w) ∈ V := by
      intro z w
      obtain ⟨v, hv⟩ := hL (I z)
      refine ⟨D.pair v w, ?_⟩
      apply Lp.ext
      filter_upwards [read_onPair L D v w,
        indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hμ.ne) (c := z),
        indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hμ.ne) (c := L.split.pair z w)]
        with q hq hz hw
      change read L D (D.pair v w) q = I (L.split.pair z w) q
      rw [hq, hv, hz, hw]
      have hzero : L.split.pair 0 w = 0 := (QG.Witness.pairWith L.split w).map_zero
      by_cases hq : q ∈ E <;> simp [hq, hzero]
    have hsub : ∀ z : x.H.E, z ∈ closure (Submodule.span ℂ
        {v | ∃ d w, v = L.split.pair d w} : Set x.H.E) → F z ∈ V := by
      intro z hz
      apply closure_minimal _ (hclosed.preimage F.continuous) hz
      change Submodule.span ℂ _ ≤ V.comap F.toLinearMap
      apply Submodule.span_le.mpr
      rintro _ ⟨d, w, rfl⟩
      exact hm d w
    exact hsub v (L.split.full v)
  · intro f g hf hg _ h₁ h₂
    exact V.add_mem h₁ h₂

/-- Surjectivity passes through the original product Fubini isometry and
factor swap, preserving the entire age and centre variable. -/
theorem lift_surjective [SFinite (labelsMeasure (a := a) (s := s))]
    (hL : Function.Surjective L.labels) : Function.Surjective (lift L D) := by
  let μ := labelsMeasure (a := a) (s := s)
  let ν := (volume : Measure Four)
  let W := LinearIsometryEquiv.ofSurjective (read L D) (read_surjective L D hL)
  have hs : Function.Surjective (atRecoil L D) := by
    intro u
    let J := W.symm.toLinearIsometry.toContinuousLinearMap
    refine ⟨J.compLp u, ?_⟩
    apply Lp.ext
    filter_upwards [(read L D).toContinuousLinearMap.coeFn_compLp' (J.compLp u), J.coeFn_compLp' u]
      with q hq hj
    change (read L D).toContinuousLinearMap.compLp (J.compLp u) q = u q
    rw [hq, hj]
    exact W.apply_symm_apply (u q)
  have hswap : Function.Surjective
      (Lp.compMeasurePreservingₗᵢ (E := x.H.E) ℂ Prod.swap (p := 2)
        (Measure.measurePreserving_swap (μ := μ) (ν := ν))) := by
    intro v
    let u := Lp.compMeasurePreservingₗᵢ ℂ Prod.swap (p := 2)
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)) v
    refine ⟨u, ?_⟩
    apply Lp.ext
    have h₁ := Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_swap (μ := μ) (ν := ν))
    have h₂ := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving v (Measure.measurePreserving_swap (μ := ν) (ν := μ)))
    filter_upwards [h₁, h₂] with q h₁ h₂
    exact h₁.trans h₂
  exact hswap.comp ((productFubini (V := x.H.E) ν μ).symm.surjective.comp hs)

end QG.Scalar.Microscopic.PhysicalFrozenChart
