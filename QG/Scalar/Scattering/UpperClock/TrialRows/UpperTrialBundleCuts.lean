import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
import QG.Scalar.Scattering.Reserves.FourReserveTrialClosure
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFineReserve

/-! The physical momentum, energy, and occupation decisions in the same
bundle used by the fixed-momentum reserve. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open CellFrame (atSpatial)
open BindingSourceBundle (InternalFibre MomentumBundle)
open BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private trialSpatialChart_quasi trialNormalization from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private fibreMask fibreMask_ae fibreMask_isStarProjection from
  QG.Scalar.Scattering.Reserves.PhysicalAxialCuts

variable {c : Constants} (x : Realized c)

private theorem charge_count_commutes {D : Set Four} {U : Set ℝ}
    (hD : MeasurableSet D) (hU : MeasurableSet U) :
    Commute (x.F.charge.P D) (x.F.number.P U) := by
  apply ContinuousLinearMap.ext
  intro v
  change x.F.charge.P D (x.F.number.P U v) = x.F.number.P U (x.F.charge.P D v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.particles D hD n (x.F.number.P U v), x.F.particles D hD n v,
    x.F.count U hU n (x.F.charge.P D v), x.F.count U hU n v] with k h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₂, h₄]
  by_cases hp : freeTotal c.hbar k ∈ D <;> by_cases hn : (n : ℝ) ∈ U <;> simp [hp, hn]

/-- The restriction to positive occupation of an operator commuting
with the vacuum number projection. -/
def trialPositiveRestrict (T : Op x.H) (hT : Commute T (x.F.number.P {(0 : ℝ)})) :
    trialPositive x →L[ℂ] trialPositive x :=
  T.restrict fun v hv => by
    have hv' : x.F.number.P {(0 : ℝ)} v = 0 := hv
    change x.F.number.P {(0 : ℝ)} (T v) = 0
    rw [show x.F.number.P {(0 : ℝ)} (T v) = T (x.F.number.P {(0 : ℝ)} v) from
      DFunLike.congr_fun hT.symm.eq v, hv', map_zero]

/-- Compression to the physical positive Fock range, extended by zero on
its orthogonal complement inside the labelled Cartesian bundle. -/
def trialBundleLift (T : trialPositive x →L[ℂ] trialPositive x) :
    MomentumBundle →L[ℂ] MomentumBundle :=
  let J := (trialPositiveBundle x).toContinuousLinearMap
  J ∘L T ∘L J.adjoint

theorem trialBundleLift_apply (T : trialPositive x →L[ℂ] trialPositive x) (v : trialPositive x) :
    trialBundleLift x T (trialPositiveBundle x v) = trialPositiveBundle x (T v) := by
  unfold trialBundleLift
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact congrArg (fun z => trialPositiveBundle x (T z))
    (DFunLike.congr_fun (LinearIsometry.adjoint_comp_self (trialPositiveBundle x)) v)

theorem trialBundleLift_mul (T U : trialPositive x →L[ℂ] trialPositive x) :
    trialBundleLift x (T * U) = trialBundleLift x T * trialBundleLift x U := by
  apply ContinuousLinearMap.ext
  intro w
  change trialPositiveBundle x (T (U ((trialPositiveBundle x).toContinuousLinearMap.adjoint w))) = _
  rw [show (trialBundleLift x T * trialBundleLift x U) w =
    trialBundleLift x T (trialPositiveBundle x (U ((trialPositiveBundle x).toContinuousLinearMap.adjoint w))) from rfl]
  rw [trialBundleLift_apply]

private theorem trialBundleLift_adjoint (T : trialPositive x →L[ℂ] trialPositive x) :
    (trialBundleLift x T).adjoint = trialBundleLift x T.adjoint := by
  unfold trialBundleLift
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

private theorem trialPositiveBundle_mask (u v : trialPositive x)
    (D : ∀ n, Set (Shell (n+1))) (hD : ∀ n, MeasurableSet (D n))
    (hWave : ∀ n, ∀ᵐ q ∂volume, x.F.wave (n+1) u q =
      if q ∈ D n then x.F.wave (n+1) v q else 0) :
    ∀ᵐ P : Space3 ∂volume,
      trialPositiveBundle x u P =
      fibreMask (fun n => atSpatial c P ⁻¹' D n)
        (fun n => (hD n).preimage ((measurable_atSpatial c n).comp
          (measurable_const.prodMk measurable_id))) (trialPositiveBundle x v P) := by
  have h (n : ℕ) (σ : Spins (n+1)) :
      ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x u P n σ =
        fibreMask (fun n => atSpatial c P ⁻¹' D n)
          (fun n => (hD n).preimage ((measurable_atSpatial c n).comp
            (measurable_const.prodMk measurable_id))) (trialPositiveBundle x v P) n σ := by
    filter_upwards [trialPositiveBundle_ae x u n σ, trialPositiveBundle_ae x v n σ,
      Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae (hWave n))] with P hu hv hw
    apply Lp.ext
    filter_upwards [hu, hv, hw, fibreMask_ae (fun n => atSpatial c P ⁻¹' D n) _
      (trialPositiveBundle x v P) n σ] with q h₁ h₂ h₃ h₄
    change x.F.wave (n+1) u (atSpatial c P q) =
      (if atSpatial c P q ∈ D n then x.F.wave (n+1) v (atSpatial c P q) else 0) at h₃
    rw [h₁, h₃, h₄]
    by_cases hq : atSpatial c P q ∈ D n
    · rw [ite_eq_left hq, indicator_of_mem (show q ∈ atSpatial c P ⁻¹' D n from hq), h₂]
    · rw [ite_eq_right hq, indicator_of_notMem (show q ∉ atSpatial c P ⁻¹' D n from hq),
        Pi.zero_apply, mul_zero]
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (h n)] with P hp
  exact lp.ext (funext fun n => lp.ext (funext (hp n)))

private theorem freeTotal_atSpatial (P : Space3) {n : ℕ} (q : Shell n) :
    (freeTotal c.hbar (atSpatial c P q)).2 = P := by
  have h := total_atSpatial c P q
  change (total (c.hbar • atSpatial c P q)).2 = P at h
  rw [QG.Boson.freeTotal_space]
  simpa only [total, Prod.snd_sum, nullVec, Pi.smul_apply] using h

/-- The physical spatial event, restricted to positive occupation. -/
def trialMomentumCut (B : Set Space3) (hB : MeasurableSet B) :
    trialPositive x →L[ℂ] trialPositive x :=
  trialPositiveRestrict x (x.F.charge.P (Prod.snd ⁻¹' B))
    (charge_count_commutes x (measurable_snd hB) (measurableSet_singleton _))

/-- The physical momentum event is the same ordinary indicator on the
bundle as on the momentum coordinate of the joint spectrum. -/
theorem trialPositiveBundle_momentumCut (B : Set Space3) (hB : MeasurableSet B)
    (v : trialPositive x) :
    trialPositiveBundle x (trialMomentumCut x B hB v) = indicatorL2 hB (trialPositiveBundle x v) := by
  let D (n : ℕ) := fun q : Shell (n+1) => (freeTotal c.hbar q).2 ∈ B
  have hD (n : ℕ) : MeasurableSet {q : Shell (n+1) | D n q} :=
    (QG.Boson.ShellObservable.charge c.hbar).measurable (n+1) (measurable_snd hB)
  have h := trialPositiveBundle_mask x (trialMomentumCut x B hB v) v
    (fun n => {q | D n q}) hD
    (fun n => x.F.particles _ (measurable_snd hB) (n+1) v)
  apply Lp.ext
  filter_upwards [h, indicatorL2_ae hB (trialPositiveBundle x v)] with P hP hI
  rw [hP, hI]
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  filter_upwards [fibreMask_ae (fun n => atSpatial c P ⁻¹' {q | D n q}) _
    (trialPositiveBundle x v P) n σ, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with q hq h0
  have hm : q ∈ atSpatial c P ⁻¹' {z | D n z} ↔ P ∈ B := by
    change (freeTotal c.hbar (atSpatial c P q)).2 ∈ B ↔ P ∈ B
    rw [freeTotal_atSpatial]
  rw [hq]
  by_cases hp : P ∈ B
  · rw [indicator_of_mem hp, indicator_of_mem (hm.mpr hp)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp (hm.mp h))]
    exact h0.symm

/-- The physical four-occupation decision, restricted to positive occupation. -/
def trialOccupationFour : trialPositive x →L[ℂ] trialPositive x :=
  trialPositiveRestrict x (x.F.number.P {(4 : ℝ)})
    (projectionsCommute x.F.number (measurableSet_singleton _) (measurableSet_singleton _))

/-- The four-particle projection acts by its original internal occupation tag. -/
theorem trialPositiveBundle_four (v : trialPositive x) :
    trialPositiveBundle x (trialOccupationFour x v) =ᵐ[volume]
      fun P => fourOccupationInternalCut (trialPositiveBundle x v P) := by
  let D (n : ℕ) := {q : Shell (n+1) | n = 3}
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.const _
  have hw (n : ℕ) := x.F.count {(4 : ℝ)} (measurableSet_singleton _) (n+1) (v : x.H.E)
  have h (n : ℕ) : ((n+1 : ℕ) : ℝ) ∈ ({4} : Set ℝ) ↔ n = 3 := by
    rw [mem_singleton_iff]
    norm_cast
    omega
  apply (trialPositiveBundle_mask x (trialOccupationFour x v) v D hD (fun n => by
    filter_upwards [hw n] with q hq
    refine hq.trans ?_
    by_cases hn : n = 3
    · have hq' : q ∈ D n := hn
      simp only [ite_eq_left ((h n).mpr hn), ite_eq_left hq']
    · have hq' : q ∉ D n := hn
      simp only [ite_eq_right (fun he => hn ((h n).mp he)), ite_eq_right hq'])).mono
  intro P hp
  exact hp

/-- The canonical free energy cell, restricted to positive occupation. -/
def trialFreeCell (M : RadialDelay.UpperMesh) (j : ℕ) :
    trialPositive x →L[ℂ] trialPositive x :=
  trialPositiveRestrict x (RadialDelay.cellProjection x M j) (by
    change Commute (x.F.energy.P (UpperClock.cellEvent c M j)) (x.F.number.P {(0 : ℝ)})
    rw [x.F.totalEnergy _ (UpperClock.cellEvent_measurable c M j)]
    exact charge_count_commutes x (measurable_fst (UpperClock.cellEvent_measurable c M j))
      (measurableSet_singleton _))

/-- The physical free cell has the original raw Cartesian energy mask. -/
theorem trialPositiveBundle_freeCell (M : RadialDelay.UpperMesh) (j : ℕ) (v : trialPositive x) :
    trialPositiveBundle x (trialFreeCell x M j v) =ᵐ[volume]
      fun P => freeCellInternalCut c M j P (trialPositiveBundle x v P) := by
  let D (n : ℕ) := {q : Shell (n+1) | RadialDelay.energy c q ∈ M.cell j}
  have hD (n : ℕ) : MeasurableSet (D n) := (CellRegion.energy_measurable c _ ) measurableSet_Ico
  have h := trialPositiveBundle_mask x (trialFreeCell x M j v) v D hD (fun n => by
    let U := UpperClock.cellEvent c M j
    have hU := UpperClock.cellEvent_measurable c M j
    change ∀ᵐ q ∂volume, x.F.wave (n+1) (x.F.energy.P U v) q = _
    rw [x.F.totalEnergy U hU]
    exact x.F.particles _ (measurable_fst hU) (n+1) v)
  exact h

end QG.Scalar.Scattering
