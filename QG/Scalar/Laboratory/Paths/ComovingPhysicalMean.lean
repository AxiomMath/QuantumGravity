import QG.Scalar.Fields.Returns.Laws.ChargeGraph
import QG.Witness.Frames

/-! Exact conversion of the actual field mean into the comoving spectral chart. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Witness Spectral Fields

variable {c : Constants} {x : Realized c}

private theorem freeEnergyLaw_eq (F : Fock x.H c.hbar) (v : x.H.E) :
    F.energy.law v = (F.charge.law v).map Prod.fst := by
  have h := transportMarginal (A := F.charge) (D := F.energy)
    (U := LinearIsometryEquiv.refl ℂ x.H.E) measurable_fst
    (fun s hs u => congrArg (fun T : Op x.H => T u) (F.totalEnergy s hs).symm)
  exact transportLaw h v

private theorem trueEnergyLaw_eq (v : x.H.E) :
    x.F.energy.law (x.energyMap v) = x.D.energy.law v := by
  rw [freeEnergyLaw_eq, transportLaw x.Q.charges]
  have h := transportMarginal (A := x.C.charge) (D := x.D.energy)
    (U := LinearIsometryEquiv.refl ℂ x.H.E) measurable_fst
    (fun s hs u => congrArg (fun T : Op x.H => T u) (x.C.energy s hs).symm)
  exact (transportLaw h v).symm

private theorem freeComovingEnergyLaw (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (v : x.H.E) :
    x.F.energy.law ((x.F.scaling L).symm v) =
      (x.F.energy.law v).map (fun e : ℝ => L * e) := by
  rw [freeEnergyLaw_eq, hF]
  change ((S.fock c.hbar).charge.law ((S.scaling L).symm v)).map Prod.fst =
    ((S.fock c.hbar).energy.law v).map (fun e : ℝ => L * e)
  rw [← scaled_charge_law c S hL, freeEnergyLaw_eq,
    Measure.map_map measurable_fst (by fun_prop), Measure.map_map (by fun_prop) measurable_fst]
  rfl

private theorem freeComovingMean (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (ρ : State x.H) :
    (inFrame (x.F.scaling L).symm ρ).mean x.F.energy =
      ENNReal.ofReal L * ρ.mean x.F.energy := by
  have hmeas : Measurable (fun e : ℝ => L * e) := by fun_prop
  rw [trueMean, trueMean, stateLaw, stateLaw, lintegral_sum_measure, lintegral_sum_measure,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  change (∫⁻ e, ENNReal.ofReal e ∂x.F.energy.law ((x.F.scaling L).symm (ρ.vec n))) = _
  rw [freeComovingEnergyLaw S hF hL, lintegral_map ENNReal.measurable_ofReal hmeas,
    ← lintegral_const_mul _ ENNReal.measurable_ofReal]
  exact lintegral_congr fun e => ENNReal.ofReal_mul hL.le

/-- On every density, the degree-one energy scale law is exact, also for
infinite means. The chart first uses the actual spectral identification. -/
theorem comovingPhysicalMean (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (ρ : State x.H) :
    (inFrame (x.energyMap.trans (x.F.scaling L).symm) ρ).mean x.F.energy =
      ENNReal.ofReal L * ρ.mean x.D.energy := by
  change (inFrame (x.F.scaling L).symm (inFrame x.energyMap ρ)).mean x.F.energy = _
  rw [freeComovingMean S hF hL, trueMean, trueMean, stateLaw, stateLaw]
  congr 2
  exact congrArg Measure.sum (funext fun n => trueEnergyLaw_eq (ρ.vec n))

private theorem mean_le_div_of_scaled {E : ℝ≥0∞} {B L : ℝ} (hL : 0 < L)
    (h : ENNReal.ofReal L * E ≤ ENNReal.ofReal B) : E ≤ ENNReal.ofReal (B/L) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top).mp
  rwa [← ENNReal.ofReal_mul hL.le, mul_comm L, div_mul_cancel₀ _ hL.ne']

/-- A uniform comoving bound yields the physical inverse-scale charge for the
same field marginal. -/
theorem physicalMeanBound_of_comoving (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (ρ : State x.H)
    (h : (inFrame (x.energyMap.trans (x.F.scaling L).symm) ρ).mean x.F.energy ≤
      ENNReal.ofReal B) :
    MeanBound ρ x.D.energy (B / L) := by
  rw [comovingPhysicalMean S hF hL] at h
  exact ⟨mean_le_div_of_scaled hL h, div_nonneg hB hL.le⟩

/-- The stationary physical form comparison and a comoving cut-chart price
bound the actual physical field marginal. The form comparison is imposed on
the field identification, and the dilation acts on its cut inverse. -/
theorem physicalMeanBound_of_cut (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L B C : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (form : ∀ v : x.H.E, (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C * (∫⁻ e, ENNReal.ofReal e ∂x.F.energy.law v))
    (ρ : State x.H)
    (budget : (inFrame (x.J.symm.trans (x.F.scaling L).symm) ρ).mean x.F.energy ≤
      ENNReal.ofReal B) :
    MeanBound ρ x.D.energy (C*B/L) := by
  let cut := inFrame x.J.symm ρ
  change (inFrame (x.F.scaling L).symm cut).mean x.F.energy ≤ _ at budget
  rw [freeComovingMean S hF hL] at budget
  have hb := mean_le_div_of_scaled hL budget
  have hc : ρ.mean x.D.energy ≤ ENNReal.ofReal C * cut.mean x.F.energy := by
    rw [trueMean, trueMean, stateLaw, stateLaw, lintegral_sum_measure, lintegral_sum_measure,
      ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    have h := form (x.J.symm (ρ.vec n))
    rw [x.J.apply_symm_apply] at h
    exact h
  refine ⟨hc.trans ?_, div_nonneg (mul_nonneg hC hB) hL.le⟩
  rw [mul_div_assoc, ENNReal.ofReal_mul hC]
  gcongr

end QG.Scalar.Laboratory
