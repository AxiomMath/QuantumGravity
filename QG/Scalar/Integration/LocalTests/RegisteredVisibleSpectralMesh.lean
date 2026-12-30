import QG.Boson.Completion
import QG.Boson.Diagonal
import QG.Scalar.Integration.LocalTests.RegisteredVisibleMesh

/-! Uniform spectral cut estimates on the positive part of a shell observable. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A shell observable with null positive level sets has a mesh of positive
spectral bins and a terminal tail, each with small projection on the given
vector. The zero level stays outside these cuts. -/
theorem visible_spectral_mesh (A : ShellObservable ℝ)
    (hA : ∀ n (b : ℝ), 0 < b → (volume : Measure (Shell n)) {k | A.value n k = b} = 0)
    (v : completedHilbert.E) {ε : ℝ} (hε : 0 < ε) :
    let E := A.spectral completedSectors
    ∃ δ > (0 : ℝ), ∃ N : ℕ,
      ‖E.P (Ioi ((N : ℝ) * δ)) v‖ ≤ ε ∧
        ∀ k : ℕ, ‖E.P (Ioc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)) v‖ ≤ ε := by
  intro E
  let : IsFiniteMeasure (E.law v) := E.finite v
  let μ := (E.law v).restrict (Ioi (0 : ℝ))
  have hPositive (b : ℝ) (hb : 0 < b) : E.law v {b} = 0 := by
    change (A.spectral completedSectors).law v {b} = 0
    rw [A.spectral_law, Measure.sum_apply_eq_zero' (measurableSet_singleton b)]
    intro i
    rw [Measure.map_apply (A.label_measurable i) (measurableSet_singleton b)]
    exact withDensity_absolutelyContinuous _ _ (hA i.1 b hb)
  have hAtom (b : ℝ) : μ {b} = 0 := by
    change (E.law v).restrict (Ioi (0 : ℝ)) {b} = 0
    rw [Measure.restrict_apply (measurableSet_singleton b)]
    by_cases hb : 0 < b
    · rw [singleton_inter_of_mem (show b ∈ Ioi (0 : ℝ) from hb)]
      exact hPositive b hb
    · rw [singleton_inter_of_notMem (show b ∉ Ioi (0 : ℝ) from hb), measure_empty]
  obtain ⟨δ, hδ, R, hR, hTail, hMesh⟩ :=
    visible_interval_mesh μ hAtom (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))
  have hNorm (I : Set ℝ) (hI : MeasurableSet I) (hSub : I ⊆ Ioi 0)
      (hSmall : μ I < ENNReal.ofReal (ε ^ 2)) : ‖E.P I v‖ ≤ ε := by
    change (E.law v).restrict (Ioi 0) I < _ at hSmall
    rw [Measure.restrict_apply hI, inter_eq_left.mpr hSub] at hSmall
    have hSq := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hSmall.le
    rw [← measureReal_def, E.mass v I hI, ENNReal.toReal_ofReal (sq_nonneg _)] at hSq
    exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp hSq
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have hN' : R < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  refine ⟨δ, hδ, N, ?_, fun k => ?_⟩
  · refine hNorm _ measurableSet_Ioi (Ioi_subset_Ioi_iff.mpr (hR.trans hN').le) ?_
    refine (measure_mono ?_).trans_lt hTail
    intro x hx hxR
    exact (hN'.trans hx).not_ge hxR.2
  · refine hNorm _ measurableSet_Ioc ?_ ?_
    · intro x hx
      exact (mul_nonneg (Nat.cast_nonneg k) hδ.le).trans_lt hx.1
    · refine (measure_mono ?_).trans_lt (hMesh ((k : ℝ) * δ))
      intro x hx
      exact ⟨hx.1.le, hx.2.trans (by nlinarith only [hδ])⟩

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
