import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftLegs

/-! Both orientations of the scalar conversion vanish below the physical frequency floor. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Boson.Removal Fields.ScalarConversion
open private stageIntoLowSpace from QG.Scalar.Fields.Occupation.ScalarConversionStage

set_option autoImplicit false

private theorem scalar_modes_soft (c : Constants) (B : ℝ) {n : ℕ}
    {u : Lp ℂ 2 (dm n)} (hu : NewtonSoftModes c B u) :
    ∀ᵐ k : Shell n ∂volume, modeScalar n u k ≠ 0 →
      ∀ i, frequency c (k i) < B^(-(1/8) : ℝ) := by
  change ∀ᵐ p ∂((volume : Measure (Shell n)).prod (count : Measure (Spins n))),
    u p ≠ 0 → ∀ i, frequency c (p.1 i) < B^(-(1/8) : ℝ) at hu
  filter_upwards [Measure.ae_ae_of_ae_prod hu, modeScalar_read n u] with k hk hRead hn
  rw [hRead] at hn
  exact ae_count_iff.mp hk (scalarSpin n) hn

/-- Below the incident frequency floor the source cut vanishes. The daughter
support is above the same floor, so the adjoint also vanishes on soft modes. -/
theorem newton_scalar_soft (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    NewtonSoftTransfer c B (Fields.ScalarConversion.stageModeTransfer c ha B) := by
  constructor
  · intro u hu
    let e := MeasurableEquiv.funUnique (Fin 1) Space3
    let he := volume_preserving_funUnique (Fin 1) Space3
    let η := shellOne (modeScalar 1 u)
    have hRead : ∀ᵐ p : Space3 ∂volume, η p = modeScalar 1 u (e.symm p) :=
      Lp.coeFn_compMeasurePreserving (modeScalar 1 u) (he.symm e)
    have hSoft : ∀ᵐ p : Space3 ∂volume, η p ≠ 0 → frequency c p < B^(-(1/8) : ℝ) := by
      filter_upwards [hRead, (he.symm e).quasiMeasurePreserving.ae (scalar_modes_soft c B hu)]
        with p hp hs hn
      rw [hp] at hn
      exact hs hn 0
    have hSource (j : ℕ) : stageSource c a B j η = 0 := by
      apply Lp.ext
      filter_upwards [stageSource_ae c a B j η, hSoft, Lp.coeFn_zero ℂ 2 (volume : Measure Space3)]
        with p hp hs hz
      rw [hp, hz]
      by_cases hBand : p ∈ stageBand c a B j
      · rw [indicator_of_mem hBand]
        by_contra hn
        exact (hs hn).not_ge hBand.2
      · exact indicator_of_notMem hBand _
    have hDyad (j : ℕ) : stageDyad c ha B j η = 0 := by
      have hLow : stageIntoLowSpace c a B j η = 0 := Subtype.ext (hSource j)
      simp [stageDyad, hLow]
    have hTransfer : stageTransfer c ha B η = 0 := by
      simp only [stageTransfer, _root_.sum_apply, _root_.smul_apply, hDyad, smul_zero,
        Finset.sum_const_zero]
    change (modeScalar 3).adjoint (stageTransfer c ha B η) = 0
    rw [hTransfer, map_zero]
  · intro v hv
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, stageModeTransfer_pair]
    let η := shellOne (modeScalar 1 u)
    have hPair (j : ℕ) : ⟪stageDyad c ha B j η, modeScalar 3 v⟫_ℂ = 0 := by
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [stageDyad_support c ha B j η, scalar_modes_soft c B hv] with k hSupport hSoft
      change ⟪stageDyad c ha B j η k, modeScalar 3 v k⟫_ℂ = 0
      by_cases hDyad : stageDyad c ha B j η k = 0
      · rw [hDyad, inner_zero_left]
      · have hScalar : modeScalar 3 v k = 0 := by
          by_contra hn
          exact (hSoft hn 0).not_ge ((hSupport hDyad).2 0).2
        rw [hScalar, inner_zero_right]
    change ⟪stageTransfer c ha B η, modeScalar 3 v⟫_ℂ = 0
    simp only [stageTransfer, _root_.sum_apply, _root_.smul_apply, sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    change ⟪(stageWeight B j : ℂ) • stageDyad c ha B j η, modeScalar 3 v⟫_ℂ = 0
    rw [inner_smul_left, hPair j, mul_zero]

end QG.Scalar.Laboratory
