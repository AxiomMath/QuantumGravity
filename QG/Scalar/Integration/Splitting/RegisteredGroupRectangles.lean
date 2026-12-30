import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave

/-! Separated scalar waves span the labelled shell after a relabelled concatenation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel
open QG.Scalar.Binding.BindingSourceFubini (productFubini ae_productFubini_coe)
open private fieldJoinAppend fieldJoinAppend_preserving from QG.Scalar.Scattering.DatedPackets.FieldJoinWave

set_option autoImplicit false

/-- Concatenate the two groups, then relabel their slots by `e`. -/
def groupAppend {a b k : ℕ} (e : Fin (a + b) ≃ Fin k) :
    Shell a × Shell b ≃ᵐ Shell k :=
  (fieldJoinAppend a b).trans (MeasurableEquiv.piCongrLeft (fun _ : Fin k => Space3) e)

theorem groupAppend_apply {a b k : ℕ} (e : Fin (a + b) ≃ Fin k)
    (z : Shell a × Shell b) : groupAppend e z = Fin.append z.1 z.2 ∘ e.symm := by
  funext i
  change MeasurableEquiv.piCongrLeft (fun _ : Fin k => Space3) e
    (Fin.append z.1 z.2) i = Fin.append z.1 z.2 (e.symm i)
  simpa only [Equiv.apply_symm_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => Space3)
      (Fin.append z.1 z.2) (e.symm i))

theorem groupAppend_preserving {a b k : ℕ} (e : Fin (a + b) ≃ Fin k) :
    MeasurePreserving (groupAppend e) ((volume : Measure (Shell a)).prod volume) volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin k => Space3) e).comp
    (fieldJoinAppend_preserving a b)

private def groupAppendPull {a b k : ℕ} (e : Fin (a + b) ≃ Fin k) :
    Fields.SpinWave k ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure (Shell a)).prod (volume : Measure (Shell b))) := by
  let E := groupAppend e
  let he := groupAppend_preserving e
  let hi := he.symm E
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ E he) fun u => ?_
  let v := Lp.compMeasurePreserving E.symm hi u
  refine ⟨v, Lp.ext ?_⟩
  change Lp.compMeasurePreserving E he v =ᵐ[_] u
  filter_upwards [Lp.coeFn_compMeasurePreserving v he,
    he.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u hi)] with z hz hv
  exact hz.trans (hv.trans (congrArg u (E.symm_apply_apply z)))

/-- A closed complex submodule containing all separated waves is the whole shell L² space. -/
theorem groupAppend_dense {a b k : ℕ} (e : Fin (a + b) ≃ Fin k)
    (M : Submodule ℂ (Fields.SpinWave k))
    (hc : IsClosed (M : Set (Fields.SpinWave k)))
    (h : ∀ f : Fields.SpinWave k, ∀ u : Fields.SpinWave a, ∀ v : Fields.SpinWave b,
      (∀ᵐ z ∂(volume : Measure (Shell a)).prod (volume : Measure (Shell b)),
        f (groupAppend e z) = u z.1 * v z.2) → f ∈ M) : M = ⊤ := by
  let μ := (volume : Measure (Shell a))
  let ν := (volume : Measure (Shell b))
  let : IsSeparable ν := isSeparable_of_sigmaFinite _
  let P := groupAppendPull e
  let F := productFubini μ ν
  let T := F.symm.trans P.symm
  apply Submodule.eq_top_iff'.mpr
  intro f
  have hAll : ∀ w : Lp (Fields.SpinWave b) 2 μ, T w ∈ M := by
    intro w
    refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (fun u => T u ∈ M) ?_ ?_
      (hc.preimage T.continuous) w
    · intro v s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst]
      let u := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
      let g := indicatorConstLp 2 hs hμs.ne v
      let w := F.symm g
      have hw : F w = g := F.apply_symm_apply g
      have hProduct : w =ᵐ[μ.prod ν] fun z => u z.1 * v z.2 := by
        apply (Measure.ae_prod_iff_ae_ae ?_).2
        · have hFibre := ae_productFubini_coe w
          change (∀ᵐ x ∂μ, ⇑(F w x) =ᵐ[ν] fun y => w (x, y)) at hFibre
          rw [hw] at hFibre
          filter_upwards [hFibre,
            indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := v),
            indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))]
            with x hx hg hu
          change g x = s.indicator (fun _ => v) x at hg
          change u x = s.indicator (fun _ => (1 : ℂ)) x at hu
          by_cases hxs : x ∈ s
          · rw [indicator_of_mem hxs] at hg hu
            rw [hg] at hx
            filter_upwards [hx] with y hy
            simpa only [hu, one_mul] using hy.symm
          · rw [indicator_of_notMem hxs] at hg hu
            rw [hg] at hx
            filter_upwards [hx, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := ν)] with y hy hzero
            simpa only [hu, zero_mul, Pi.zero_apply] using hy.symm.trans hzero
        · exact measurableSet_eq_fun (Lp.stronglyMeasurable w).measurable
            (((Lp.stronglyMeasurable u).measurable.comp measurable_fst).mul
              ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))
      change P.symm w ∈ M
      apply h (P.symm w) u v
      have hPull : P (P.symm w) =ᵐ[μ.prod ν] fun z => P.symm w (groupAppend e z) :=
        Lp.coeFn_compMeasurePreserving (P.symm w) (groupAppend_preserving e)
      rw [P.apply_symm_apply] at hPull
      exact hPull.symm.trans hProduct
    · intro u v _ _ _ hu hv
      rw [map_add]
      exact M.add_mem hu hv
  simpa only [T, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] using
    hAll (F (P f))

end QG.Scalar.Integration.RegisteredSplitting
