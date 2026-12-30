import QG.Scalar.Scattering.Shifts.LateSpatialGeometry

/-! Two-point polynomial bounds for the physical window and sampled density. -/

noncomputable section

namespace QG.Scalar.Scattering.LateSpatialZone
open ScalarModel Canonical.HardShift

private theorem spatial_mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)

private theorem spatial_energy_floor (c : Constants) :
    LateFloor (region c) (fun _ z => (total z.2.1).1) :=
  floor c fun _ _ h => h.energy

private theorem spatial_radius_floor (c : Constants) :
    LateFloor (region c) (fun _ z => radius z.2.1) :=
  floor c fun _ _ h => h.outgoing 2

private theorem spatial_radius_local (c : Constants) :
    LateLocal (region c) (fun _ z => radius z.2.1) :=
  ((args c).snd.fst.leg 2).norm

private theorem spatial_scale_local (c : Constants) :
    LateLocal (region c) (fun _ z => scale c z.2.1) :=
  (out_total c).fst.div_const c.mass

private theorem spatial_step {c : Constants} {f : ℝ → LateSpatialArgs → ℝ}
    (h : LateLocal (region c) f) :
    LateLocal (region c) (fun η z => Real.smoothTransition (f η z)) :=
  h.comp Real.smoothTransition late_step_lipschitz

theorem mask_local (c : Constants) (B : ℝ) :
    LateLocal (region c) (fun _ z => hardShiftMask c B (arguments z.2.1)) := by
  have hEnergy := (out_total c).fst
  have hMassFloor : LateFloor (region c) (fun _ z => invariantMass (total z.2.1)) :=
    floor c fun _ _ h => h.mass
  have hMass := (out_total c).mass hMassFloor
  have hScale := spatial_scale_local c
  have hScaleFloor := (spatial_energy_floor c).div_const (spatial_mass_pos c)
  have hRatio := (spatial_radius_local c).div hEnergy (spatial_energy_floor c)
  have hRatioFloor := (spatial_radius_floor c).div (spatial_energy_floor c) hEnergy
  have hBoost := ((hEnergy.div hMass hMassFloor).pow 4).mul hScale
  have hLower := (hScale.pow 6).div hRatio hRatioFloor
  have hUpper := hRatio.div (hScale.pow 4) (hScaleFloor.pow 4)
  have hEnergyRamp := spatial_step ((LateLocal.const 3).sub
    (((LateLocal.const 8).mul hEnergy).div_const B))
  have hBoostRamp := spatial_step ((LateLocal.const (16/15)).mul ((LateLocal.const 1).sub hBoost))
  have hLowerRamp := spatial_step ((LateLocal.const 2).mul ((LateLocal.const 1).sub hLower))
  have hUpperRamp := spatial_step ((LateLocal.const 2).mul ((LateLocal.const 1).sub hUpper))
  exact ((hEnergyRamp.mul hBoostRamp).mul hLowerRamp).mul hUpperRamp

theorem density_local (c : Constants) (i : Fin 2) :
    LateLocal (region c) (fun _ z => lateSpatialDensity c i z.2.1 z.2.2) := by
  have hEnergy := (out_total c).fst
  have hRadius := spatial_radius_local c
  have hRadiusFloor := spatial_radius_floor c
  have hEnergyFloor := spatial_energy_floor c
  have hScaleFloor := hEnergyFloor.div_const (spatial_mass_pos c)
  have hLogFactor : LateLocal (region c) (fun _ z => logFactor c z.2.1) :=
    (LateLocal.const 1).add (((spatial_scale_local c).log hScaleFloor).abs)
  have hLogFloor : LateFloor (region c) (fun _ z => logFactor c z.2.1) :=
    (LateFloor.const one_pos).mono fun _ _ _ => le_add_of_nonneg_right (abs_nonneg _)
  have hSlope := hRadius.div hLogFactor hLogFloor
  have hSlopeFloor := hRadiusFloor.div hLogFloor hLogFactor
  have hNominal := (nominal_local c i).snd.unit (floor c fun _ _ h => h.nominal i)
  have hEmissionAngle := (LateLocal.const 1).sub (hNominal.inner (mark_local c))
  have hBase := hEnergy.sub (hRadius.mul hEmissionAngle)
  have hJitterArg := (((in_total c).fst).sub hBase).div hSlope hSlopeFloor
  have hJitterBump := ((LateLocal.const 1).sub ((LateLocal.const 4).mul (hJitterArg.pow 2))).comp
    expNegInvGlue late_glue_lipschitz
  have hJitter := hJitterBump.div_const (∫ b, jitterBump b)
  have hRatioSq := (hRadius.div hEnergy hEnergyFloor).pow 2
  have hRatioSqFloor := (hRadiusFloor.div hEnergyFloor hEnergy).pow 2
  have hCapArg := (LateLocal.const 1).sub
    (((LateLocal.const 1).sub ((direction_local c).inner (axis_local c))).div hRatioSq hRatioSqFloor)
  have hCapBump := hCapArg.comp expNegInvGlue late_glue_lipschitz
  have hCapMass := (LateLocal.const lateSpatialCapMass).mul hRatioSq
  have hCapFloor := (LateFloor.const lateSpatialCapMass_pos).mul hRatioSqFloor
  exact (hJitter.div hSlope hSlopeFloor).mul (hCapBump.div hCapMass hCapFloor)

end QG.Scalar.Scattering.LateSpatialZone
