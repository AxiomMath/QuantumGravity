import QG.Scalar.Scattering.Transport.FieldRadialGrowth
import QG.Scalar.Scattering.Transport.FieldRadialDenseCore
import QG.Scalar.Scattering.Transport.FieldOrbitAbsolutelyContinuous

/-! Absolute continuity of the selected field phase on almost every radial fibre. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private fieldPhase_ae_preimage_null from QG.Scalar.Scattering.Transport.FieldOrbitAbsolutelyContinuous

private theorem fieldReserveRadial_append_empty {α : Type*} {n : ℕ}
    (q : Fin n → α) (k : Fin 0 → α) : Fin.append q k = q := by
  rw [Fin.append_right_nil q k rfl]
  funext i
  exact congrArg q (Fin.ext rfl)

private theorem fieldReserveRadial_analytic (c : Constants) (ϑ : Cutoff) {n : ℕ}
    (π : SignedPhasePartition (2+n)) :
    ∀ᵐ z ∂(volume : Measure Space3).prod (occupationRestMeasure n),
      AnalyticOnNhd ℝ (fun y => signedPhaseEnergy c π
        (c.hbar⁻¹ • occupationLogMassShell ϑ (z,y))) univ := by
  let : IsFiniteMeasure (occupationRestMeasure n) := finite_occupationRestMeasure n
  let : SFinite ((volume : Measure Space3).prod (occupationRestMeasure n)) :=
    Measure.prod.instSFinite
  have h := Measure.ae_ae_of_ae_prod (fieldRadialAnalytic (n := 0) c ϑ π)
  obtain ⟨_, hk⟩ := h.exists
  simpa only [fieldReserveRadial_append_empty, occupationLogMassShell] using hk

/-- A measurable pointwise selection of positive group energies with at least two
groups has an absolutely continuous energy distribution on almost every log-mass fibre. -/
theorem fieldReserveRadial_phase_ac (c : Constants) (ϑ : Cutoff) {n g : ℕ}
    {E : Shell (2+n) → ℝ} (hm : Measurable E)
    (hs : ∀ q, ∃ π : SignedPhasePartition (2+n), FieldBlocks g π ∧ E q = signedPhaseEnergy c π q)
    (hg : 2 ≤ g) :
    ∀ᵐ z ∂(volume : Measure Space3).prod (occupationRestMeasure n),
      (volume : Measure ℝ).map (fun y => E (c.hbar⁻¹ • occupationLogMassShell ϑ (z,y))) ≪
        (volume : Measure ℝ) := by
  classical
  let F (π : SignedPhasePartition (2+n)) (z : Space3 × Shell (2+n)) (y : ℝ) :=
    signedPhaseEnergy c π (c.hbar⁻¹ • occupationLogMassShell ϑ (z,y))
  have hbranches : ∀ᵐ z ∂(volume : Measure Space3).prod (occupationRestMeasure n),
      ∀ π, FieldBlocks g π →
        ∀ᵐ y : ℝ ∂volume, ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt (F π z) d y := by
    refine ae_all_iff.mpr fun π => ?_
    by_cases hp : FieldBlocks g π
    · filter_upwards [fieldReserveRadial_analytic c ϑ π, fieldRadialGrowth c ϑ hp hg]
        with z ha hGrow _
      have ht : Tendsto (F π z) atTop atTop := hGrow
      have hn : ∃ y, F π z y ≠ F π z 0 := by
        by_contra! h
        exact not_tendsto_const_atTop (F π z 0) atTop ((funext h) ▸ ht)
      exact (fieldAnalytic_deriv_ae_ne_zero ha hn).mono fun y hy =>
        ⟨deriv (F π z) y, hy, (ha y (mem_univ y)).hasStrictDerivAt⟩
    · exact ae_of_all _ fun _ h => (hp h).elim
  filter_upwards [hbranches] with z hz
  let e (y : ℝ) := E (c.hbar⁻¹ • occupationLogMassShell ϑ (z,y))
  have hchart : Measurable (fun y : ℝ => occupationLogMassShell ϑ (z,y)) :=
    (measurable_occupationLogMassShell ϑ n).comp (measurable_const.prodMk measurable_id)
  have he : Measurable e := hm.comp (hchart.const_smul c.hbar⁻¹)
  apply Measure.AbsolutelyContinuous.mk
  intro N hNm hN
  rw [Measure.map_apply he hNm]
  have hae : ∀ᵐ y : ℝ ∂volume, ∀ π, FieldBlocks g π → F π z y ∉ N := by
    refine ae_all_iff.mpr fun π => ?_
    by_cases hp : FieldBlocks g π
    · exact (fieldPhase_ae_preimage_null (hz π hp) hN).mono fun _ hy _ => hy
    · exact ae_of_all _ fun _ h => (hp h).elim
  have havoid : ∀ᵐ y : ℝ ∂volume, e y ∉ N := hae.mono fun y hy => by
    obtain ⟨π, hp, hE⟩ := hs (c.hbar⁻¹ • occupationLogMassShell ϑ (z,y))
    change E (c.hbar⁻¹ • occupationLogMassShell ϑ (z,y)) ∉ N
    rw [hE]
    exact hy π hp
  change (volume : Measure ℝ) {y | e y ∈ N} = 0
  simpa only [ae_iff, not_not] using havoid

end QG.Scalar.Scattering
