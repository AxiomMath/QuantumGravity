import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshRead

/-! The reciprocal energy weight on the actual annular scalar and TT mesh tests. -/

noncomputable section
open MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private nativeCollar_xWeight_zero from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
open private nativeRadialMeshWindowMode_zero_of_small from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTT

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

variable {s : Schedule} {j : ℕ}

private theorem physicalTrace_dual_of_lower_support {g : Amp} (hg : Amplitude g)
    {a : ℝ} (ha : 0 < a) (hzero : ∀ k, ‖k‖ < a → g k = 0) :
    Amplitude (toAmp units g) := by
  let W (k : Space3) := (Real.sqrt (units.hbar * ‖k‖))⁻¹
  let M := (Real.sqrt (units.hbar * a))⁻¹
  let V (k : Space3) := min M (W k)
  have hM : 0 ≤ M := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hX : X 0 g := by simpa only [X, nativeCollar_xWeight_zero] using hg
  have hV : Measurable V := measurable_const.min (by dsimp only [W]; fun_prop)
  have hB (k : Space3) : |V k| ≤ M * bracket k ^ 0 := by
    rw [abs_of_nonneg (le_min hM (inv_nonneg.mpr (Real.sqrt_nonneg _))), pow_zero, mul_one]
    exact min_le_left _ _
  have he : toAmp units g = weightedAmp g V := by
    funext k
    change W k • g k = min M (W k) • g k
    by_cases hk : a ≤ ‖k‖
    · have hpos := Real.sqrt_pos.mpr (mul_pos units.quantum ha)
      have hle := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk units.quantum.le)
      rw [min_eq_right (inv_anti₀ hpos hle)]
    · rw [hzero k (lt_of_not_ge hk), smul_zero, smul_zero]
  rw [he]
  exact (weighted_amplitude_of_X hX hV hB).1

private def physicalTrace_deweight : Amp →ₗ[ℂ] Amp where
  toFun := toAmp units
  map_add' f g := by funext k; exact smul_add _ _ _
  map_smul' c f := by
    funext k
    simp only [toAmp, weightedAmp, Pi.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _

/-- The orthonormal coordinates of the actual installed native mesh are
finite combinations of annular scalar and TT tests. Their reciprocal
energy weights are in the screened amplitude Hilbert space. -/
theorem physicalTrace_projectedMode_dual_valid (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes) :
    ∀ i, Amplitude (toAmp units (S.modes.b i)) := by
  rw [hModes]
  intro i
  obtain ⟨c, hc⟩ := (nativeRadialMeshSpeciesCoordinates s j).basisCombination i
  let v := Sum.elim (nativeRadialMeshWindows s j).mode (nativeRadialMeshTTMode (s := s) (j := j))
  have hv (q : (Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff) ⊕
      NativeRadialMeshTTIndex s j) : Amplitude (toAmp units (v q)) := by
    rcases q with q | q
    · exact physicalTrace_dual_of_lower_support (nativeRadialMeshWindowMode_amplitude q)
        (radialMeshRadius_pos _) (fun _ hk => nativeRadialMeshWindowMode_zero_of_small q hk)
    · refine physicalTrace_dual_of_lower_support (nativeRadialMeshTTMode_amplitude q)
        (radialMeshRadius_pos ((nativeRadialMeshWindows s j).left q.1.1)) (fun k hk => ?_)
      change nativeRadialMeshTTMode q k = 0
      funext a
      simp [nativeRadialMeshTTMode, nativeRadialMeshWindowMode_zero_of_small q.1 hk]
  change Amplitude (physicalTrace_deweight ((nativeRadialMeshSpeciesCoordinates s j).modes.b i))
  rw [hc, map_sum]
  simp_rw [map_smul]
  exact Finset.sum_induction _ Amplitude (fun _ _ => amplitude_add) zero_amplitude
    (fun q _ => amplitude_smul _ (hv q))

end QG.Scalar.Fields
