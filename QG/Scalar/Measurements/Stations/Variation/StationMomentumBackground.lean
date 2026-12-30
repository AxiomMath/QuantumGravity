import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond
import QG.Scalar.Fields.Peierls.WaitBoundaryPairParameter
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent

/-! The physical ADM data and homogeneous time derivative at the seed equator. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Geometry.ADM
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry (conformal_stationary_geometry)
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin
  (rimDiamond_stationary_at_zero rimSeed_stationary_radial rimSeed_adm_dateParity rimSeedConformalAt)
open QG.Scalar.Laboratory.NativePilotAdmission (pilotRadialADM)
open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
open private singletonConformal singletonPsi singletonLapse singleton_spatial_block
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedRaw_regularDate from QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields
open private seedShift_zero_at_equator from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondCausal

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem background_even_deriv_zero {f : ℝ → ℝ}
    (hEven : (fun t => f (-t)) =ᶠ[𝓝 0] f) : deriv f 0 = 0 := by
  have h := hEven.deriv_eq
  rw [deriv_comp_neg f 0, neg_zero] at h
  linarith only [h]

private theorem background_zero_shift_reads {κ ν : ℝ} (hν : 0 < ν) :
    let g := assemble (κ • (1 : Mat3)) ν 0
    spatialBlock g 0 0 = κ ∧ Real.sqrt (-g 0 0) = ν := by
  intro g
  refine ⟨?_, ?_⟩
  · change spatialBlock (assemble (κ • (1 : Mat3)) ν 0) 0 0 = κ
    rw [Canonical.Energy.spatialBlock_assemble]
    simp
  · have h : g 0 0 = -ν^2 := by simp [g, assemble]
    rw [h, neg_neg, Real.sqrt_sq hν.le]

open QG.Scalar.Fields QG.Scalar.Laboratory in
theorem stationMomentum_background {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b τ : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    let k : Function3 := fun y => spatialBlock (D.g (0,y)) 0 0
    let N : Function3 := fun y => Real.sqrt (-D.g (0,y) 0 0)
    (∀ y, D.g (0,y) = assemble (k y • (1 : Mat3)) (N y) 0 ∧
      0 < k y ∧ 0 < N y ∧ boundaryGeometricMomentum c D.g (0,y) = 0) ∧
      ∀ r : ℝ, 0 < r → fderiv ℝ (singletonPsi e z) (0,r) (1,0) = 0 ∧
        ∀ n : Angle, k (r • n.val) = singletonPsi e z (0,r)^4 ∧
          N (r • n.val) = singletonLapse e z (0,r) := by
  intro D k N
  have hτ : 0 < τ := P.future_mem.1.trans P.future_mem.2
  have hZero : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨neg_lt_zero.mpr hτ, hτ⟩
  have hSlab : Ioo (-τ) τ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds hZero
  let w (t : ℝ) := Canonical.segment e [(z,0)] 0 t
  let H (q : Four) := spatialBlock (D.g q)
  let V (i : Axis) (q : Four) := shiftOf (D.g q) i
  have hRestart : Canonical.restart e [(z,0)] 0 = energyData c z := by
    simp [Canonical.restart, Canonical.follow]
  have hFlow (t : ℝ) : w t = e.flow (energyData c z) t := by
    unfold w Canonical.segment
    rw [hRestart]
  have hParity (t : ℝ) (ht : t ∈ Ioo (-τ) τ) :
      spatialMetric c (w (-t)) (e.lift (w (-t))) = spatialMetric c (w t) (e.lift (w t)) := by
    obtain ⟨δ,hδ,_,hSize,hTime⟩ := seedRaw_regularDate (P.regular t ht)
    rw [hRestart] at hSize
    simpa only [hFlow] using (rimSeed_adm_dateParity e hz hδ hSize hTime).1
  obtain ⟨hBall,hStat,hInitial⟩ := rimDiamond_stationary_at_zero D
  obtain ⟨hConformal,hNonneg,_,hShift⟩ :=
    rimSeed_stationary_radial e.stationaryBranch hχ hz hBall hStat
  let a := e.lift (energyData c z)
  let ψ (y : Space3) := rimSeedConformalAt a ‖y‖
  let ν (y : Space3) := 1 + a.2.1 y
  obtain ⟨hSpatial,hPositive,_,_⟩ := conformal_stationary_geometry hStat
    (rimSeed_energy_scalar hz) hConformal hNonneg
  have hLapse (y : Space3) : 0 < ν y := (hStat.margins y).2.1
  have hADM (y : Space3) : D.g (0,y) = assemble (ψ y ^ 4 • (1 : Mat3)) (ν y) 0 := by
    rw [hInitial y, liftMetric, hSpatial, Canonical.Energy.conformalMetric]
    change assemble (ψ y ^ 4 • (1 : Mat3)) (ν y) (fun i => a.2.2 i y) = _
    rw [show a.2.2 = 0 from hShift]
    rfl
  have hPosDef (y : Space3) : (H (0,y)).PosDef := by
    change (spatialBlock (D.g (0,y))).PosDef
    rw [hInitial y, liftMetric, Canonical.Energy.spatialBlock_assemble]
    exact (hStat.margins y).1
  have hShiftZero (i : Axis) (y : Space3) : V i (0,y) = 0 := by
    change shiftOf (D.g (0,y)) i = 0
    simp [hADM y, shiftOf, assemble]
  obtain ⟨hPsi,_,_,_,hSmooth,_,hPos,hRadial,_,_⟩ := seedRaw_regularFields hχ hz P.regular
  have hSmoothAt (y : Space3) (i j : Index) :
      ContDiffAt ℝ 1 (fun q => D.g q i j) (0,y) :=
    ((hSmooth i j).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hZero,mem_univ _⟩)).of_le (by simp)
  have hDShift (y : Space3) (i j : Axis) : d4 (V i) j.succ (0,y) = 0 := by
    have hInv : ContDiffAt ℝ 1 (fun q => (H q)⁻¹) (0,y) :=
      mat3_inv_smooth_at (contDiffAt_mat3_iff.mpr fun i j => hSmoothAt y i.succ j.succ)
        (isUnit_iff_ne_zero.mpr (hPosDef y).det_pos.ne')
    have hV : DifferentiableAt ℝ (V i) (0,y) := by
      apply ContDiffAt.differentiableAt (n := 1) _ one_ne_zero
      change ContDiffAt ℝ 1 (fun q => ∑ l : Axis, (H q)⁻¹ i l * D.g q 0 l.succ) (0,y)
      exact ContDiffAt.sum fun l _ =>
        ((contDiffAt_mat3_iff.mp hInv) i l).mul (hSmoothAt y 0 l.succ)
    rw [d4_space hV j, show (fun u => V i (0,u)) = fun _ => (0 : ℝ) from funext (hShiftZero i)]
    simp [partialD]
  have hTime (y : Space3) (i j : Axis) : d4 (fun q => H q i j) 0 (0,y) = 0 := by
    let f (t : ℝ) := H (t,y) i j
    have hEven : (fun t => f (-t)) =ᶠ[𝓝 0] f := by
      filter_upwards [hSlab] with t ht
      exact congrArg (fun M : Metric3 => M y i j) (hParity t ht)
    have hd : DifferentiableAt ℝ (fun q => H q i j) (0,y) :=
      (hSmoothAt y i.succ j.succ).differentiableAt one_ne_zero
    rw [d4_time hd]
    exact background_even_deriv_zero hEven
  refine ⟨fun y => ?_, fun r hr => ?_⟩
  · have hReads : k y = ψ y ^ 4 ∧ N y = ν y := by
      change spatialBlock (D.g (0,y)) 0 0 = _ ∧ Real.sqrt (-D.g (0,y) 0 0) = _
      rw [hADM y]
      exact background_zero_shift_reads (hLapse y)
    refine ⟨by rw [hReads.1, hReads.2, hADM y], ?_, ?_, ?_⟩
    · rw [hReads.1]
      exact pow_pos (hPositive y) _
    · rw [hReads.2]
      exact hLapse y
    · have hK : Matrix.of (secondForm H (fun q => blockLapse (D.g q)) V (0,y)) = 0 := by
        ext i j
        simp [secondForm, lapseCurvature, normalD, shiftLower, hTime, hShiftZero, hDShift]
      change legendreMomentum c.gamma (H (0,y))
        (Matrix.of (secondForm H (fun q => blockLapse (D.g q)) V (0,y))) = 0
      simp [hK, legendreMomentum]
  · have hEven (t : ℝ) (ht : t ∈ Ioo (-τ) τ) :
        singletonPsi e z (-t,r) = singletonPsi e z (t,r) := by
      let S := facePast_sphericalFields_of_seed D hχ hz
      have htNeg : -t ∈ Ioo (-τ) τ :=
        ⟨neg_lt_neg ht.2, neg_lt.mp (by simpa using ht.1)⟩
      have hEntry := congrArg (fun M : Metric3 => M (radialPoint r) 0 0) (hParity t ht)
      change spatialMetric c (w (-t)) (e.lift (w (-t))) (radialPoint r) 0 0 =
        spatialMetric c (w t) (e.lift (w t)) (radialPoint r) 0 0 at hEntry
      rw [singleton_spatial_block S (show -t ∈ D.slab from htNeg),
        singleton_spatial_block S (show t ∈ D.slab from ht)] at hEntry
      have he : singletonConformal e z (-t,r) = singletonConformal e z (t,r) := by
        simpa [singletonConformal] using hEntry
      exact congrArg (fun u : ℝ => u ^ ((4 : ℝ)⁻¹)) he
    refine ⟨?_,fun n => ?_⟩
    · let f (t : ℝ) := singletonPsi e z (t,r)
      have hf : (fun t => f (-t)) =ᶠ[𝓝 0] f := by
        filter_upwards [hSlab] with t ht
        exact hEven t ht
      have hDiff : DifferentiableAt ℝ (singletonPsi e z) (0,r) := (hPsi.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (0,r) ∈ Ioo (-τ) τ ×ˢ univ from ⟨hZero,mem_univ _⟩))).differentiableAt (by simp)
      have hLine : HasDerivAt (fun t : ℝ => (t,r)) (1,0) 0 :=
        (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 r)
      have hLineD := (hDiff.hasFDerivAt.comp_hasDerivAt 0 hLine).deriv
      change deriv f 0 = fderiv ℝ (singletonPsi e z) (0,r) (1,0) at hLineD
      exact hLineD.symm.trans (background_even_deriv_zero hf)
    · have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
      have hg := (hRadial (0,r) ⟨hZero,mem_univ _⟩ hr n.val hn).1
      change D.g (0,r • n.val) = _ at hg
      rw [seedShift_zero_at_equator hz (P.regular 0 hZero) r] at hg
      change spatialBlock (D.g (0,r • n.val)) 0 0 = _ ∧
        Real.sqrt (-D.g (0,r • n.val) 0 0) = _
      rw [hg]
      simpa only [pilotRadialADM, zero_mul, Pi.zero_def] using
        (background_zero_shift_reads (hPos (0,r) ⟨hZero,mem_univ _⟩).2
          (κ := singletonPsi e z (0,r)^4))

end QG.Scalar.Measurements.Stations
