import QG.Scalar.Integration.Splitting.RegisteredGroupRead
import QG.Scalar.Integration.Splitting.RegisteredGroupFibre
import QG.Scalar.Integration.Splitting.RegisteredGroupWeak
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

/-! Disintegration of the active physical conversion in the spatial chart. A phase common
to all the replaced momenta in a fibre passes through the row itself, before Bose
compression. `sp:I:qu:matching`. -/

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Scattering
open QG.Scalar.Binding.BindingSourceFubini (indicatorL2)
open Canonical.CellFrame (atSpatial)
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {k l n : ℕ}

private theorem groupBase_sigma (c : Constants) : SigmaFinite (trialSpatialMeasure c) := by
  change SigmaFinite ((Real.toNNReal ((c.hbar ^ 3)⁻¹)) • (volume : Measure Space3))
  infer_instance

/-- Use every spatial cut on the very same active row in the section
coordinates. The input and output relative spaces can differ. -/
private def groupRow (c : Constants)
    (A : Lp ℂ 2 (dm (k+1)) →L[ℂ] Lp ℂ 2 (dm (l+1))) :
    Lp (Lp ℂ 2 (groupMeasure k)) 2 (trialSpatialMeasure c) →L[ℂ]
      Lp (Lp ℂ 2 (groupMeasure l)) 2 (trialSpatialMeasure c) :=
  (groupChart c l).toLinearIsometry.toContinuousLinearMap.comp
    (A.comp (groupChart c k).symm.toLinearIsometry.toContinuousLinearMap)

private theorem groupRow_read (c : Constants)
    (A : Lp ℂ 2 (dm (k+1)) →L[ℂ] Lp ℂ 2 (dm (l+1))) (u : Lp ℂ 2 (dm (k+1))) :
    groupRow c A (groupChart c k u) = groupChart c l (A u) := by
  change groupChart c l (A ((groupChart c k).symm (groupChart c k u))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem groupRow_local (c : Constants)
    (A : Lp ℂ 2 (dm (k+1)) →L[ℂ] Lp ℂ 2 (dm (l+1)))
    (hA : ∀ (B : Set Space3) (hB : MeasurableSet B) u,
      A (groupSpatialCut c (k+1) hB u) = groupSpatialCut c (l+1) hB (A u))
    (B : Set Space3) (hB : MeasurableSet B) (v) :
    groupRow c A (indicatorL2 hB v) = indicatorL2 hB (groupRow c A v) := by
  obtain ⟨u, rfl⟩ := (groupChart c k).surjective v
  rw [← groupChart_cut, groupRow_read, groupRow_read, hA, groupChart_cut]

private theorem groupChart_scalar (c : Constants) (w : Shell n)
    (π : SignedPhasePartition (k+1+n)) (t : ℝ) (u : Lp ℂ 2 (dm (k+1)))
    (f : Space3 → ℂ) (hf : ∀ P (q : Shell k),
      signedPhaseFactor c π t (Fin.append (atSpatial c P q) w) = f P) :
    ∀ᵐ P ∂trialSpatialMeasure c,
      groupChart c k (groupActivePhase c w π t u) P = f P • groupChart c k u P := by
  filter_upwards [groupChart_phase c w π t u] with P h
  apply Lp.ext
  filter_upwards [h, Lp.coeFn_smul (f P) (groupChart c k u P)] with z hz hsm
  rw [hsm, hz, hf]
  rfl

/-- When all affected legs are in one group, the signed partition is
transported exactly. Both sides use the same spectator coordinates. -/
theorem groupActive_transport (c : Constants)
    (A : Lp ℂ 2 (dm (k+1)) →L[ℂ] Lp ℂ 2 (dm (l+1)))
    (hA : ∀ (B : Set Space3) (hB : MeasurableSet B) u,
      A (groupSpatialCut c (k+1) hB u) = groupSpatialCut c (l+1) hB (A u))
    (π : SignedPhasePartition (k+1+n)) (ρ : SignedPhasePartition (l+1+n))
    (he : ∀ (u : Shell (k+1)) (v : Shell (l+1)) (w : Shell n), (total u).2 = (total v).2 →
      signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w) =
        signedPhaseEnergy c ρ (Fin.append (c.hbar⁻¹ • v) w))
    (w : Shell n) (t : ℝ) (u : Lp ℂ 2 (dm (k+1))) :
    A (groupActivePhase c w π t u) = groupActivePhase c w ρ t (A u) := by
  let : SigmaFinite (trialSpatialMeasure c) := groupBase_sigma c
  let : IsSeparable (groupMeasure k) := isSeparable_of_sigmaFinite _
  let : IsSeparable (groupMeasure l) := isSeparable_of_sigmaFinite _
  obtain ⟨D, _, hD⟩ := group_disintegrate (groupRow c A) (groupRow_local c A hA)
  have hRead (v : Lp ℂ 2 (dm (k+1))) :
      ∀ᵐ P ∂trialSpatialMeasure c, groupChart c l (A v) P = D P (groupChart c k v P) := by
    rw [← groupRow_read]
    exact hD _
  have hPhase (P : Space3) (q : Shell k) (z : Shell l) :
      signedPhaseFactor c π t (Fin.append (atSpatial c P q) w) =
        signedPhaseFactor c ρ t (Fin.append (atSpatial c P z) w) := by
    have h := he (c.hbar • atSpatial c P q) (c.hbar • atSpatial c P z) w
      ((total_atSpatial c P q).trans (total_atSpatial c P z).symm)
    rw [inv_smul_smul₀ c.quantum.ne', inv_smul_smul₀ c.quantum.ne'] at h
    rw [signedPhaseFactor, signedPhaseFactor, h]
  let f (P : Space3) := signedPhaseFactor c π t (Fin.append (atSpatial c P (0 : Shell k)) w)
  have hi := groupChart_scalar c w π t u f fun P q =>
    (hPhase P q 0).trans (hPhase P 0 0).symm
  have ho := groupChart_scalar c w ρ t (A u) f fun P z => (hPhase P 0 z).symm
  apply (groupChart c l).injective
  apply Lp.ext
  filter_upwards [hRead u, hRead (groupActivePhase c w π t u), hi, ho] with P hu hv h₁ h₂
  rw [hv, h₁, h₂, hu, map_smul]

/-- If two groups participate in a merge, its one-leg output tends
strongly to zero at each end. Only finitely many spin states remain at
fixed total momentum, even for a nonregular incoming amplitude. -/
theorem groupActive_decay (c : Constants)
    (A : Lp ℂ 2 (dm (k+1)) →L[ℂ] Lp ℂ 2 (dm 1))
    (hA : ∀ (B : Set Space3) (hB : MeasurableSet B) u,
      A (groupSpatialCut c (k+1) hB u) = groupSpatialCut c 1 hB (A u))
    (π : SignedPhasePartition (k+1+n)) (w : Shell n)
    (hac : (volume : Measure (Shell (k+1))).map (fun u =>
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))) ≪
        (volume : Measure Space3).prod (volume : Measure ℝ))
    (out : Bool) (u : Lp ℂ 2 (dm (k+1))) :
    Tendsto (fun t => A (groupActivePhase c w π t u)) (times out) (𝓝 0) := by
  let : SigmaFinite (trialSpatialMeasure c) := groupBase_sigma c
  let : IsSeparable (groupMeasure k) := isSeparable_of_sigmaFinite _
  let : IsSeparable (groupMeasure 0) := isSeparable_of_sigmaFinite _
  let : FiniteDimensional ℂ (Lp ℂ 2 (groupMeasure 0)) := groupMeasure_zero_finiteDimensional
  let : (times out).IsCountablyGenerated := by unfold times; split <;> infer_instance
  apply tendsto_iff_seq_tendsto.mpr
  intro t ht
  let v (i : ℕ) := groupChart c k (groupActivePhase c w π (t i) u)
  have h := groupPhase_weak c w π hac (ht.mono_right (times_le_cocompact out))
  have hLimit : Tendsto (fun i => groupRow c A (v i)) atTop (𝓝 0) := by
    apply group_finite_decay _ (groupRow_local c A hA) v (groupChart c k u)
    filter_upwards [h, ae_all_iff.mpr fun i => groupChart_phase c w π (t i) u] with P hP hφ
    exact hP _ _ hφ
  have hPull := ((groupChart c 0).symm.continuous.tendsto 0).comp hLimit
  simpa only [map_zero, Function.comp_def, v, groupRow_read,
    LinearIsometryEquiv.symm_apply_apply] using hPull

end QG.Scalar.Integration.RegisteredSplitting
