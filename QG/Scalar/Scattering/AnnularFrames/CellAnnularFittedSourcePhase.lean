import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceFinite
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPhase

/-! Weak dispersion on each fixed spatial-momentum Cartesian fibre. -/

noncomputable section

open Set Filter MeasureTheory QG.Scalar.Binding
open scoped Classical InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass
open BindingSourceBundle (InternalFibre MomentumBundle OccupationFibre)
open private lpCongr from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private toPhysicalMomentum from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceFinite
open private withoutVacuum withoutVacuum_wave from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalActiveFrame
open private trialNormalization trialSpatialChart_quasi from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private def sourceFibreEnergy (c : Constants) (P : Space3) {n : ℕ}
    (q : Shell n) : ℝ := ∑ i, ‖atSpatial c P q i‖

private theorem sourceFibreEnergy_measurable (c : Constants) (P : Space3) (n : ℕ) :
    Measurable (sourceFibreEnergy c P (n := n)) :=
  Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp
      ((measurable_atSpatial c n).comp (measurable_const.prodMk measurable_id))).norm

private theorem sourceFibreEnergy_cons (c : Constants) (P : Space3) (n : ℕ)
    (r : Shell n) (q : Space3) :
    sourceFibreEnergy c P (Fin.cons q r) =
      (∑ i, ‖r i‖) + (‖q‖ + ‖(c.hbar⁻¹ • P - ∑ i, r i) - q‖) := by
  let q' : Shell (n+1) := Fin.cons q r
  change sourceFibreEnergy c P q' = _
  unfold sourceFibreEnergy
  rw [Fin.sum_univ_castSucc]
  simp only [atSpatial, Fin.lastCases_castSucc, Fin.lastCases_last]
  have hnorm : (∑ i, ‖q' i‖) = ‖q‖ + ∑ i, ‖r i‖ := by
    simpa only [q', Fin.cons_zero, Fin.cons_succ] using
      (Fin.sum_univ_succ fun i => ‖q' i‖)
  have hsum : (∑ i, q' i) = q + ∑ i, r i := by
    simpa only [q', Fin.cons_zero, Fin.cons_succ] using (Fin.sum_univ_succ q')
  rw [hnorm, hsum]
  rw [show c.hbar⁻¹ • P - (q + ∑ i, r i) = c.hbar⁻¹ • P - ∑ i, r i - q by abel]
  ring

private theorem sourceFibreEnergy_oscillation {c : Constants} (ϑ : Cutoff)
    (P : Space3) (n : ℕ) {f : Shell (n+1) → ℂ} (hf : Measurable f) (hI : Integrable f) :
    Tendsto (fun t : ℝ => ∫ q, cis (-(t * sourceFibreEnergy c P q)) * f q)
      (cocompact ℝ) (𝓝 0) := by
  let e : Shell n × Space3 ≃ᵐ Shell (n+1) := MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space3) 0).symm
  have he : MeasurePreserving e
      ((volume : Measure (Shell n)).prod (volume : Measure Space3)) volume :=
    ((volume_preserving_piFinSuccAbove (fun _ => Space3) (0 : Fin (n+1))).symm _).comp
      Measure.measurePreserving_swap
  let g := f ∘ e
  have hg := hf.comp e.measurable
  have hIg := he.integrable_comp_of_integrable (g := f) hI
  have hP : Measurable (fun r : Shell n => c.hbar⁻¹ • P - ∑ i, r i) := by fun_prop
  have hE : Measurable (fun r : Shell n => ∑ i, ‖r i‖) := by fun_prop
  have hcons (q : Shell n × Space3) : e q = Fin.cons q.2 q.1 := by
    simp only [e, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero, cast_eq]
    rfl
  refine (tendsto_spatialFibre_oscillation ϑ volume hP hE (f := g) hg hIg).congr fun t => ?_
  rw [← he.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    change _ = cis (-(t * sourceFibreEnergy c P (e q))) * g q
    rw [hcons, sourceFibreEnergy_cons]

private def sectorSourcePhase (c : Constants) (P : Space3) (t : ℝ) (n : ℕ) :
    BindingSourceFubini.Fibre n ≃ₗᵢ[ℂ] BindingSourceFubini.Fibre n :=
  trialPhaseIsometry volume ((sourceFibreEnergy_measurable c P n).const_mul t).neg

private def sourceFibrePhase (c : Constants) (P : Space3) (t : ℝ) : InternalFibre ≃ₗᵢ[ℂ] InternalFibre :=
  lpCongr (fun n => lpCongr (fun _ : Spins (n+1) => sectorSourcePhase c P t n))

private theorem sectorSourcePhase_weak {c : Constants} (ϑ : Cutoff) (P : Space3) (n : ℕ)
    (u w : BindingSourceFubini.Fibre (n+1)) :
    Tendsto (fun t => ⟪w, sectorSourcePhase c P t (n+1) u⟫_ℂ) (cocompact ℝ) (𝓝 0) := by
  let f (q : Shell (n+1)) : ℂ := conj (w q) * u q
  have hI : Integrable f := (Lp.memLp w).star.integrable_mul (Lp.memLp u)
  have hf : Measurable f :=
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable w).measurable).mul
      (Lp.stronglyMeasurable u).measurable
  refine (sourceFibreEnergy_oscillation (c := c) ϑ P n hf hI).congr fun t => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [trialPhaseIsometry_ae volume
    ((sourceFibreEnergy_measurable c P (n+1)).const_mul t).neg u] with q hq
  change _ = ⟪w q, sectorSourcePhase c P t (n+1) u q⟫_ℂ
  rw [RCLike.inner_apply', show sectorSourcePhase c P t (n+1) u q = _ from hq]
  simp only [Pi.neg_apply, f]
  ring

/-- Fourier decay against every internal vector with zero one-particle
component. Each positive higher occupation uses the exact free phase. -/
theorem sourceFibrePhase_weak {c : Constants} (ϑ : Cutoff) (P : Space3) (u w : InternalFibre)
    (hw : w 0 = 0) :
    Tendsto (fun t => ⟪w, sourceFibrePhase c P t u⟫_ℂ) (cocompact ℝ) (𝓝 0) := by
  have h (n : ℕ) :
      Tendsto (fun t => ⟪w n, (sourceFibrePhase c P t u) n⟫_ℂ) (cocompact ℝ) (𝓝 0) := by
    cases n with
    | zero => simpa only [hw, inner_zero_left] using tendsto_const_nhds
    | succ n =>
      simp only [lp.inner_eq_tsum, tsum_fintype]
      conv_rhs => rw [← Finset.sum_const_zero (s := Finset.univ (α := Spins ((n+1)+1)))]
      exact tendsto_finsetSum _ fun s _ => sectorSourcePhase_weak ϑ P n (u (n+1) s) (w (n+1) s)
  have hs (z : InternalFibre) : Summable fun n => ‖z n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using
      (lp.memℓp z).summable (by norm_num)
  have hsum := ((hs w).add (hs u)).div_const 2
  have ht := tendsto_tsum_of_dominated_convergence hsum h
    (Eventually.of_forall fun t n => ?_)
  · simpa only [← lp.inner_eq_tsum, tsum_zero] using ht
  · have hnorm : ‖(sourceFibrePhase c P t u) n‖ = ‖u n‖ :=
      (lpCongr (fun _ : Spins (n+1) => sectorSourcePhase c P t n)).norm_map (u n)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hnorm]
    change ‖w n‖ * ‖u n‖ ≤ (‖w n‖ ^ 2 + ‖u n‖ ^ 2) / 2
    nlinarith [sq_nonneg (‖w n‖ - ‖u n‖)]

end QG.Scalar.Scattering.AnnularFrame
