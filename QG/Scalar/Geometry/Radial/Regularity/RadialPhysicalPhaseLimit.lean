import QG.Scalar.Geometry.Radial.Evolution.RadialGeneratorLoss

/-! Recover the same completed phase limit from strongly convergent physical rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical NNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical.BH.RegularFlow

open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
open private generatorCoreCoordinates dense_generatorCoreCoordinates from QG.Scalar.Geometry.Radial.Evolution.RadialGeneratorLoss

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private abbrev PhysicalRows := RadialEnergySlotSix → RadialLinearL2

private def physicalRows : freeSpace →L[ℝ] PhysicalRows :=
  ContinuousLinearMap.pi fun i => radialRawProfileSixCLM i ∘L freeSpace.subtypeL

private theorem physicalRows_lower (u : freeSpace) :
    ‖u‖ ≤ Real.sqrt (10 * (Fintype.card RadialEnergySlotSix : ℝ)) * ‖physicalRows u‖ := by
  let d := (Fintype.card RadialEnergySlotSix : ℝ)
  let B := Real.sqrt (10*d)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  change ‖u‖ ≤ B * ‖physicalRows u‖
  refine (dense_generatorCoreCoordinates 6).induction_on u
    (isClosed_le continuous_norm (continuous_const.mul physicalRows.continuous.norm)) ?_
  intro y
  let z := generatorCoreCoordinates 6 y
  have readout (i : RadialEnergySlotSix) :
      lpNorm (rawRadialProfileSix y i) 2 volume = ‖physicalRows z i‖ := by
    change lpNorm (rawRadialProfileSix y i) 2 volume = ‖radialRawProfileSixCLM i (coordinates 6 y)‖
    rw [← toReal_eLpNorm, Lp.norm_def, eLpNorm_congr_ae (radial_raw_profile_six_clm_ae y.property i)]
  have hSum : (∑ i : RadialEnergySlotSix, lpNorm (rawRadialProfileSix y i) 2 volume ^ 2) ≤
      d * ‖physicalRows z‖^2 := by
    calc
      _ ≤ ∑ _ : RadialEnergySlotSix, ‖physicalRows z‖^2 :=
        Finset.sum_le_sum fun i _ => by
          rw [readout]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h₀ := (radial_raw_energy_six_comparison y.property).1.trans hSum
  have hNorm : xNorm 6 y ≤ B * ‖physicalRows z‖ := by
    apply (sq_le_sq₀ (xNorm_nonneg _ _) (mul_nonneg hB (norm_nonneg _))).mp
    rw [mul_pow, show B ^ 2 = 10*d from Real.sq_sqrt (mul_nonneg (by norm_num) (Nat.cast_nonneg _))]
    linarith only [h₀]
  exact (coordinates_norm_le_xNorm (y.property 6)).trans hNorm

private theorem physicalRows_antilipschitz :
    AntilipschitzWith ⟨Real.sqrt (10 * (Fintype.card RadialEnergySlotSix : ℝ)), Real.sqrt_nonneg _⟩
      physicalRows :=
  physicalRows.antilipschitz_of_bound physicalRows_lower

/-- A limit of all ordered physical rows of screened order-six phases is
itself the set of rows of a unique screened phase. Convergence of the
rows implies convergence in the original completed Fourier norm. -/
theorem radial_phase_limit_of_physical_rows {ι : Type*} {l : Filter ι} [NeBot l]
    (p : ι → Phase) (hp : ∀ᶠ s in l, p s ∈ freeSpace)
    (V : RadialEnergySlotSix → RadialLinearL2)
    (h : ∀ i, Tendsto (fun s => radialRawProfileSixCLM i (p s)) l (𝓝 (V i))) :
    ∃ F : Phase, F ∈ freeSpace ∧ Tendsto p l (𝓝 F) ∧
      ∀ i, radialRawProfileSixCLM i F = V i := by
  let q (s : ι) := projectToFree (p s)
  have hq : (fun s => (q s : Phase)) =ᶠ[l] p :=
    hp.mono fun s hs => freeProjection_eq_of_mem hs
  have hRows : Tendsto (fun s => physicalRows (q s)) l (𝓝 V) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (h i).congr' (hq.mono fun s hs => congrArg (radialRawProfileSixCLM i) hs.symm)
  let _ : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe
  obtain ⟨F, hF⟩ := (physicalRows_antilipschitz.isClosed_range physicalRows.uniformContinuous).mem_of_tendsto
    hRows (Eventually.of_forall fun s => Set.mem_range_self (q s))
  rw [← hF] at hRows
  have hqF : Tendsto q l (𝓝 F) :=
    (physicalRows_antilipschitz.isUniformEmbedding physicalRows.uniformContinuous).isEmbedding.tendsto_nhds_iff.mpr hRows
  exact ⟨F, F.property, (continuous_subtype_val.continuousAt.tendsto.comp hqF).congr' hq,
    fun i => congrFun hF i⟩

/-- Strong time differentiation of the actual physical free rows supplies
the completed time derivative required by the entrance Hamilton reading.
Only the local screenedness of the original path is used to recover the
common Fourier derivative. -/
theorem radial_phase_deriv_of_physical_rows {f : ℝ → Amp} {t : ℝ}
    (ht : X 6 (f t)) (hf : ∀ᶠ s in 𝓝 t, X 6 (f s))
    (V : RadialEnergySlotSix → RadialLinearL2)
    (h : ∀ i, HasDerivAt (fun s => radialRawProfileSixCLM i (coordinates 6 (f s))) (V i) t) :
    ∃ F : Phase, F ∈ freeSpace ∧
      HasDerivAt (fun s => coordinates 6 (f s)) F t ∧
      ∀ i, radialRawProfileSixCLM i F = V i := by
  let p := fun s => slope (fun r => coordinates 6 (f r)) t s
  have hp : ∀ᶠ s in 𝓝[≠] t, p s ∈ freeSpace := by
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with s hs
    dsimp only [p]
    rw [slope_def_module]
    exact freeSpace.smul_mem _ (freeSpace.sub_mem (coordinates_mem_freeSpace_of_order hs)
      (coordinates_mem_freeSpace_of_order ht))
  obtain ⟨F, hF, hT, hRows⟩ := radial_phase_limit_of_physical_rows p hp V (fun i => by
    apply (hasDerivAt_iff_tendsto_slope.mp (h i)).congr'
    exact Eventually.of_forall fun s => by simp only [p, slope_def_module, map_smul, map_sub])
  exact ⟨F,hF,hasDerivAt_iff_tendsto_slope.mpr hT,hRows⟩

end QG.Scalar.Geometry.Dirichlet
