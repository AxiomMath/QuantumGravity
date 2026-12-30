import QG.Scalar.Geometry.Radial.Evolution.RadialGeneratorLoss
import QG.Scalar.Geometry.Radial.Regularity.RadialStrongProfileAtOrder
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Recover completed phase slopes and linear readings from physical ADM rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical.BH.RegularFlow
open private generatorCoreCoordinates dense_generatorCoreCoordinates from
  QG.Scalar.Geometry.Radial.Evolution.RadialGeneratorLoss

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private abbrev PhysicalRows (m : ℕ) := RadialEnergySlot m → RadialLinearL2

private def physicalProfile (m : ℕ) : freeSpace →L[ℝ] PhysicalRows m :=
  ContinuousLinearMap.pi fun i => radialRawProfileCLM i ∘L freeSpace.subtypeL

private theorem physicalProfile_antilipschitz (m : ℕ) :
    ∃ K, AntilipschitzWith K (physicalProfile m) := by
  let d := (Fintype.card (RadialEnergySlot m) : ℝ)
  let B := Real.sqrt (((2 : ℝ)^m / 2) * d)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨⟨B,hB⟩, (physicalProfile m).antilipschitz_of_bound fun u => ?_⟩
  change ‖u‖ ≤ B * ‖physicalProfile m u‖
  refine (dense_generatorCoreCoordinates m).induction_on u
    (isClosed_le continuous_norm (continuous_const.mul (physicalProfile m).continuous.norm)) ?_
  intro y
  let z := generatorCoreCoordinates m y
  have hRow (i : RadialEnergySlot m) :
      lpNorm (rawRadialProfile y i) 2 volume = ‖physicalProfile m z i‖ := by
    change lpNorm (rawRadialProfile y i) 2 volume = ‖radialRawProfileCLM i (coordinates m y)‖
    rw [← toReal_eLpNorm, Lp.norm_def, eLpNorm_congr_ae (radial_raw_profile_clm_ae y.property i)]
  have hSum : (∑ i : RadialEnergySlot m, lpNorm (rawRadialProfile y i) 2 volume ^ 2) ≤
      d * ‖physicalProfile m z‖ ^ 2 := by
    calc
      _ ≤ ∑ _ : RadialEnergySlot m, ‖physicalProfile m z‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [hRow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSquare := mul_le_mul_of_nonneg_left
    ((radial_raw_energy_comparison m y.property).1.trans hSum)
    (show 0 ≤ (2 : ℝ)^m / 2 by positivity)
  have hCancel : ((2 : ℝ)^m / 2) * (2 / (2 : ℝ)^m) = 1 := by field_simp
  have hEnergy : xNorm m y ≤ B * ‖physicalProfile m z‖ := by
    apply (sq_le_sq₀ (xNorm_nonneg _ _) (mul_nonneg hB (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ ((2 : ℝ)^m / 2) * d by positivity)]
    simpa only [← mul_assoc, hCancel, one_mul] using hSquare
  exact (coordinates_norm_le_xNorm (y.property m)).trans hEnergy

/-- On the screened space the physical rows at the same order determine
the completed phase. Strong convergence of those rows suffices. -/
theorem radial_forward_phase_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (m : ℕ) (p : ι → Phase) (hp : ∀ᶠ s in l, p s ∈ freeSpace)
    (V : PhysicalRows m)
    (hV : ∀ i, Tendsto (fun s => radialRawProfileCLM i (p s)) l (𝓝 (V i))) :
    ∃ F : Phase, F ∈ freeSpace ∧ Tendsto p l (𝓝 F) ∧
      ∀ i, radialRawProfileCLM i F = V i := by
  let q (s : ι) := projectToFree (p s)
  have hq : (fun s => (q s : Phase)) =ᶠ[l] p :=
    hp.mono fun s hs => freeProjection_eq_of_mem hs
  have hRows : Tendsto (fun s => physicalProfile m (q s)) l (𝓝 V) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (hV i).congr' (hq.mono fun _ hs => congrArg (radialRawProfileCLM i) hs.symm)
  let _ : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe
  obtain ⟨C,hC⟩ := physicalProfile_antilipschitz m
  obtain ⟨F,hF⟩ := (hC.isClosed_range (physicalProfile m).uniformContinuous).mem_of_tendsto hRows
    (.of_forall fun s => Set.mem_range_self (q s))
  rw [← hF] at hRows
  have hqF : Tendsto q l (𝓝 F) :=
    (hC.isUniformEmbedding (physicalProfile m).uniformContinuous).isEmbedding.tendsto_nhds_iff.mpr hRows
  exact ⟨F,F.property,(continuous_subtype_val.continuousAt.tendsto.comp hqF).congr' hq,
    fun i => congrFun hF i⟩

/-- Local differentiation in each physical row supplies the completed
time derivative of the same trajectory. -/
theorem radial_forward_phase_deriv {f : ℝ → Amp} {t : ℝ}
    (m : ℕ) (ht : X m (f t)) (hf : ∀ᶠ s in 𝓝 t, X m (f s))
    (V : PhysicalRows m)
    (hV : ∀ i, HasDerivAt (fun s => radialRawProfileCLM i (coordinates m (f s))) (V i) t) :
    ∃ F : Phase, F ∈ freeSpace ∧ HasDerivAt (fun s => coordinates m (f s)) F t ∧
      ∀ i, radialRawProfileCLM i F = V i := by
  let p := fun s => slope (fun r => coordinates m (f r)) t s
  have hp : ∀ᶠ s in 𝓝[≠] t, p s ∈ freeSpace := by
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with s hs
    dsimp only [p]
    rw [slope_def_module]
    exact freeSpace.smul_mem _ (freeSpace.sub_mem (coordinates_mem_freeSpace_of_order hs)
      (coordinates_mem_freeSpace_of_order ht))
  obtain ⟨F,hF,hD,hRows⟩ := radial_forward_phase_limit m p hp V fun i => by
    apply ((hasDerivAt_iff_tendsto_slope.mp (hV i))).congr'
    exact .of_forall fun _ => by simp only [p,slope_def_module,map_smul,map_sub]
  exact ⟨F,hF,hasDerivAt_iff_tendsto_slope.mpr hD,hRows⟩

/-- For weak phase differentiation, each specified linear reading can be
written as a finite sum of continuous linear tests on the physical rows. -/
theorem radial_forward_phase_reading (m : ℕ) (L : Phase →L[ℝ] ℝ) :
    ∃ W : RadialEnergySlot m → RadialLinearL2 →L[ℝ] ℝ,
      ∀ p : Phase, p ∈ freeSpace → L p = ∑ i, W i (radialRawProfileCLM i p) := by
  let P := physicalProfile m
  let _ : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe
  obtain ⟨C,hC⟩ := physicalProfile_antilipschitz m
  have hP : AntilipschitzWith C P := hC
  let E := P.equivRange hP.injective (hP.isClosed_range P.uniformContinuous)
  let g : P.range →L[ℝ] ℝ := L ∘L freeSpace.subtypeL ∘L E.symm.toContinuousLinearMap
  obtain ⟨G,hG,_⟩ := exists_extension_norm_eq P.range g
  refine ⟨fun i => G ∘L ContinuousLinearMap.single ℝ (fun _ : RadialEnergySlot m => RadialLinearL2) i,
    fun p hp => ?_⟩
  let u : freeSpace := ⟨p,hp⟩
  have h := hG (E u)
  change G (P u) = L ((E.symm (E u) : freeSpace) : Phase) at h
  rw [E.symm_apply_apply] at h
  change L (u : Phase) = ∑ i, G (Pi.single i (P u i))
  rw [← h, ← map_sum]
  exact congrArg G ((Finset.univ_sum_single (P u)).symm)

/-- When the time derivative is known under L² tests, each phase reading
has the derivative obtained from those same tests. -/
theorem radial_forward_phase_test_deriv {f : ℝ → Amp} {t : ℝ}
    (m : ℕ) (hf : ∀ᶠ s in 𝓝 t, X m (f s)) (V : PhysicalRows m)
    (hV : ∀ (i : RadialEnergySlot m) (W : RadialLinearL2 →L[ℝ] ℝ),
      HasDerivAt (fun s => W (radialRawProfileCLM i (coordinates m (f s)))) (W (V i)) t)
    (L : Phase →L[ℝ] ℝ) :
    ∃ W : RadialEnergySlot m → RadialLinearL2 →L[ℝ] ℝ,
      (∀ p : Phase, p ∈ freeSpace → L p = ∑ i, W i (radialRawProfileCLM i p)) ∧
      HasDerivAt (fun s => L (coordinates m (f s))) (∑ i, W i (V i)) t := by
  obtain ⟨W,hW⟩ := radial_forward_phase_reading m L
  have hD : HasDerivAt (fun s => ∑ i, W i (radialRawProfileCLM i (coordinates m (f s))))
      (∑ i, W i (V i)) t :=
    HasDerivAt.fun_sum fun i _ => hV i (W i)
  exact ⟨W,hW,hD.congr_of_eventuallyEq (hf.mono fun s hs =>
    hW _ (coordinates_mem_freeSpace_of_order hs))⟩

end QG.Scalar.Geometry.Dirichlet
