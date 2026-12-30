import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadGeometry
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHaarLift
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Restriction of the physical source bundle to the recoil ball. The source
stays isometric because the ball's actual momentum projection fixes it. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ENNReal
open QG.Scalar.Binding.BindingSourceCoefficients QG.Scalar.Binding.BindingSourceFubini
open QG.Scalar.Binding.BindingSourceBundle

namespace QG.Scalar.Binding.BindingSourceBall

section Restriction

variable {A K E : Type*} [MeasurableSpace A] {μ : Measure A} {S : Set A}
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Restrict a Bochner L² class to the original measure on a set. -/
def restrict : Lp K 2 μ →ₗ[ℂ] Lp K 2 (μ.restrict S) where
  toFun f := ((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_measure Measure.restrict_le_self),
      (Lp.coeFn_add f g).filter_mono (ae_mono Measure.restrict_le_self),
      Lp.coeFn_add (((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp f)
        (((Lp.memLp g).mono_measure Measure.restrict_le_self).toLp g),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_measure Measure.restrict_le_self),
      MemLp.coeFn_toLp ((Lp.memLp g).mono_measure Measure.restrict_le_self)] with z h₁ h₂ h₃ h₄ h₅
    exact h₁.trans (h₂.trans ((h₃.trans (congrArg₂ (· + ·) h₄ h₅)).symm))
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (a • f)).mono_measure Measure.restrict_le_self),
      (Lp.coeFn_smul a f).filter_mono (ae_mono Measure.restrict_le_self),
      Lp.coeFn_smul a (((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp f),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_measure Measure.restrict_le_self)] with z h₁ h₂ h₃ h₄
    exact h₁.trans (h₂.trans ((h₃.trans (congrArg (a • ·) h₄)).symm))

theorem restrict_ae (f : Lp K 2 μ) :
    restrict (S := S) f =ᵐ[μ.restrict S] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure Measure.restrict_le_self)

/-- Restriction is isometric on a source already supported in the set. -/
def restrictIsometry (hS : MeasurableSet S) (L : E →ₗᵢ[ℂ] Lp K 2 μ)
    (hL : ∀ v, S.indicator (L v) =ᵐ[μ] L v) : E →ₗᵢ[ℂ] Lp K 2 (μ.restrict S) where
  toLinearMap := restrict.comp L.toLinearMap
  norm_map' v := by
    change ‖restrict (S := S) (L v)‖ = ‖v‖
    rw [← L.norm_map v, Lp.norm_def, Lp.norm_def]
    congr 1
    calc
      eLpNorm (restrict (S := S) (L v)) 2 (μ.restrict S) =
          eLpNorm (L v) 2 (μ.restrict S) := eLpNorm_congr_ae (restrict_ae (L v))
      _ = eLpNorm (S.indicator (L v)) 2 μ :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet).symm
      _ = _ := eLpNorm_congr_ae (hL v)

theorem restrictIsometry_ae (hS : MeasurableSet S) (L : E →ₗᵢ[ℂ] Lp K 2 μ)
    (hL : ∀ v, S.indicator (L v) =ᵐ[μ] L v) (v : E) :
    restrictIsometry hS L hL v =ᵐ[μ.restrict S] L v :=
  restrict_ae (L v)

end Restriction

variable {c : Constants} (x : Realized c)

/-- The physical momentum projection is exactly the measurable bundle
indicator, across all restored occupations at once. -/
theorem sourceBundle_cut {S : Set Space3} (hS : MeasurableSet S)
    (v : BindingFixedSource.source x) :
    BindingSourceRotation.sourceBundle (x := x)
      ⟨RowMomentum.cut x S v.val, BindingFixedSource.momentum_mem x hS v⟩ =
        indicatorL2 hS (BindingSourceRotation.sourceBundle (x := x) v) := by
  change bundle (BindingFixedSource.coefficients (x := x) _) =
    indicatorL2 hS (bundle (BindingFixedSource.coefficients (x := x) v))
  rw [← bundle_momentumCut]
  apply congrArg bundle
  apply lp.ext
  funext n
  exact BindingFixedSource.coefficients_momentumCut hS v n

/-- A source vector fixed by the recoil event has the same norm when its
bundle is regarded over the restricted Lebesgue momentum measure. -/
def sourceOnBall (r : ℝ) (Q : Submodule ℂ x.H.E)
    (hQ : Q ≤ BindingFixedSource.source x)
    (hball : ∀ v : Q, RowMomentum.cut x (Metric.ball 0 r) v.val = v.val) :
    Q →ₗᵢ[ℂ] BindingHaarMomentumL2 InternalFibre r := by
  let incl : Q →ₗᵢ[ℂ] BindingFixedSource.source x :=
    { toLinearMap := Submodule.inclusion hQ
      norm_map' := fun _ => rfl }
  let L := (BindingSourceRotation.sourceBundle (x := x)).comp incl
  let hS := (Metric.isOpen_ball (x := (0 : Space3)) (ε := r)).measurableSet
  exact restrictIsometry hS L fun v => by
    have hv := sourceBundle_cut x hS (Submodule.inclusion hQ v)
    have hh : (⟨RowMomentum.cut x (Metric.ball 0 r) (Submodule.inclusion hQ v).val,
          BindingFixedSource.momentum_mem x hS (Submodule.inclusion hQ v)⟩ :
          BindingFixedSource.source x) = Submodule.inclusion hQ v :=
        Subtype.ext (hball v)
    rw [hh] at hv
    change (Metric.ball 0 r).indicator (L v) =ᵐ[volume] L v
    exact (indicatorL2_ae hS (L v)).symm.trans (EventuallyEq.of_eq (congrArg (fun f : MomentumBundle => (f : Space3 → InternalFibre)) hv.symm))

theorem sourceOnBall_ae (r : ℝ) (Q : Submodule ℂ x.H.E)
    (hQ : Q ≤ BindingFixedSource.source x)
    (hball : ∀ v : Q, RowMomentum.cut x (Metric.ball 0 r) v.val = v.val) (v : Q) :
    sourceOnBall x r Q hQ hball v =ᵐ[bindingHaarMomentumMeasure r]
      BindingSourceRotation.sourceBundle (x := x) (Submodule.inclusion hQ v) :=
  restrict_ae _


/-- The recoil restriction preserves every measurable momentum cut on the
physical source range containing the two vectors. -/
theorem sourceOnBall_cut (r : ℝ) (Q : Submodule ℂ x.H.E)
    (hQ : Q ≤ BindingFixedSource.source x)
    (hball : ∀ v : Q, RowMomentum.cut x (Metric.ball 0 r) v.val = v.val)
    {U : Set Space3} (hU : MeasurableSet U) (v w : Q)
    (hw : w.val = RowMomentum.cut x U v.val) :
    sourceOnBall x r Q hQ hball w =
      bindingHaarIndicator hU (sourceOnBall x r Q hQ hball v) := by
  have hcut := sourceBundle_cut x hU (Submodule.inclusion hQ v)
  have hsub : (⟨RowMomentum.cut x U (Submodule.inclusion hQ v).val,
      BindingFixedSource.momentum_mem x hU (Submodule.inclusion hQ v)⟩ :
      BindingFixedSource.source x) = Submodule.inclusion hQ w := Subtype.ext hw.symm
  rw [hsub] at hcut
  let u := sourceOnBall x r Q hQ hball v
  apply Lp.ext
  filter_upwards [sourceOnBall_ae x r Q hQ hball w, sourceOnBall_ae x r Q hQ hball v,
    bindingHaarIndicator_ae hU u,
    (indicatorL2_ae hU (BindingSourceRotation.sourceBundle (x := x) (Submodule.inclusion hQ v))).filter_mono
      (ae_mono Measure.restrict_le_self)] with t h₁ h₂ h₃ h₄
  rw [h₁, hcut, h₄, h₃]
  change U.indicator _ t = U.indicator (fun t => u t) t
  by_cases ht : t ∈ U
  · simpa only [indicator_of_mem ht] using h₂.symm
  · simp only [indicator_of_notMem ht]

variable {x} {b : Radius} {p : Body.Calibration b} {j : ℕ}
  (G : FixedCompression.Inputs p x j)

/-- The actual refined source, with no loss of any momentum or spin
multiplicity, already lives on the recoil ball. -/
def componentOnBall (a : BindingHeadBins.Index) (hm : 1024 ≤ a.1) :
    BindingHeadBins.component G a →ₗᵢ[ℂ]
      BindingHaarMomentumL2 InternalFibre (BindingHeadGeometry.radius a.1) :=
  sourceOnBall x _ _ (fun v hv => BindingFixedSource.component_mem G a ⟨v, hv⟩)
    (by
      rintro ⟨v, w, rfl⟩
      exact congrArg (fun T : Op x.H => T w) (BindingHeadGeometry.component_ball G hm))


/-- The full first-chain source row uses the same physical momentum base.
Its larger destination strip retains all coefficients of the row. -/
def firstRowOnBall (m : ℕ) (hm : 1024 ≤ m) :
    (G.fixedRow m).toLinearMap.range →ₗᵢ[ℂ]
      BindingHaarMomentumL2 InternalFibre (BindingHeadGeometry.radius m) :=
  sourceOnBall x _ _ (by
      rintro _ ⟨w, rfl⟩
      exact BindingFixedSource.fixedRow_mem G m w)
    (by
      rintro ⟨v, w, rfl⟩
      exact congrArg (fun T : Op x.H => T w) (BindingHeadGeometry.fixedRow_ball G hm))

end QG.Scalar.Binding.BindingSourceBall
