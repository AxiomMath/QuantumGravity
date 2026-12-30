import QG.Scalar.Integration.SlowRows.RegisteredSlowActiveTwo
import QG.Scalar.Fields.Occupation.OccupiedMixedColumns
import QG.Scalar.Scattering.RadialRegistration

/-! Exact active-leg counts on the completed Fock columns of the mixed row. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields Fields.OccupiedSandwich
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-- On the sharp annular count, the squared removal factor times the
cut sector mass is the falling factorial of the count times the full
sector mass. -/
theorem slow_active_counts_exact (c : Constants) {ann : Set Space3}
    (ha : MeasurableSet ann) (M d m : ℕ) (u : (base c).H.E)
    (hu : ((relativeEntry_countBandNumber ann ha).spectral completedSectors).P {(M : ℝ)} u = u) :
    let v := hardFockColumn (base c).F (d+m) u
    (mixedRemovalFactor d m)^2 *
        ‖hardModeCut (slowActiveEvent_measurable ha (Fin.castAddEmb (n := d) m)) v‖^2 =
      (M.descFactorial d : ℝ) * ‖v‖^2 := by
  dsimp only
  let F := (base c).F
  rw [mixedRemovalFactor, Real.sq_sqrt (by positivity),
    slow_active_cut_integral F ha (Fin.castAddEmb (n := d) m) u,
    slow_active_factorial_integral ha (F.valid (d+m) u), hardFockColumn_norm_sq,
    ← sector_integral_sq (F.valid (d+m) u), ← integral_const_mul]
  apply integral_congr_ae
  let N := relativeEntry_countBandNumber ann ha
  have h := N.spectral_event completedSectors {(M : ℝ)} (measurableSet_singleton _) (d+m) u
  change (N.spectral completedSectors).P {(M : ℝ)} u = u at hu
  rw [hu] at h
  have hp := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (d+m))))
    (ν := (Measure.count : Measure (Spins (d+m))))
  filter_upwards [hp.ae h] with p hp
  change F.wave (d+m) u p.1 =
    (if N.value (d+m) p.1 ∈ ({(M : ℝ)} : Set ℝ) then F.wave (d+m) u p.1 else 0) at hp
  by_cases hM : N.value (d+m) p.1 ∈ ({(M : ℝ)} : Set ℝ)
  · have he : slowActiveCount ann p.1 = M := by
      exact_mod_cast (slowActiveCount_eq ha p.1).trans (mem_singleton_iff.mp hM)
    rw [he]
  · have hz : F.wave (d+m) u p.1 p.2 = 0 := congrFun (hp.trans (ite_eq_right hM)) p.2
    simp [hz]

/-- In particular the one- and two-leg removals used by the mixed row
cost at most the corresponding power of the annular count. -/
theorem slow_active_counts (c : Constants) {ann : Set Space3}
    (ha : MeasurableSet ann) (M d m : ℕ) (u : (base c).H.E)
    (hu : ((relativeEntry_countBandNumber ann ha).spectral completedSectors).P {(M : ℝ)} u = u) :
    let v := hardFockColumn (base c).F (d+m) u
    (mixedRemovalFactor d m)^2 *
        ‖hardModeCut (slowActiveEvent_measurable ha (Fin.castAddEmb (n := d) m)) v‖^2 ≤
      (M : ℝ)^d * ‖v‖^2 := by
  dsimp only
  rw [slow_active_counts_exact c ha M d m u hu]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast Nat.descFactorial_le_pow M d

end QG.Scalar.Integration.RegisteredSplitting
