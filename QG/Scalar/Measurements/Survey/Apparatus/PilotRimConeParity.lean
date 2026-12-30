import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedTimeParity
import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiChart
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSelectedRimJet
import QG.Scalar.Fields.Slices.ADMTimeReflection
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The signed ADM time symmetry of the seed on the literal rim chart. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical NativePilotAdmission
open QG.Canonical.BH.FractionSymbol
open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
open private unit_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {χ : Test} {p : Param}
  {D : QG.Canonical.Null.Diamond e b z}

private theorem radial_block_pos {ψ : ℝ} (hψ : 0 < ψ) :
    (ψ ^ 4 • (1 : Mat3)).PosDef := by
  rw [show ψ ^ 4 • (1 : Mat3) = Matrix.diagonal (fun _ : Axis => ψ ^ 4) by
    ext i j
    by_cases hij : i = j <;> simp [hij]]
  exact Matrix.posDef_diagonal_iff.mpr fun _ => pow_pos hψ _

/-- Time reflection preserves the actual seed diamond's metric pairing
on its signed regular slab, with the tangent orientation reversed. -/
theorem rimSeed_diamond_metricDateParity (hz : Seed c χ p z) {t : ℝ}
    (ht : t ∈ D.slab) (r : Space3) (v : Four) :
    metricPair (D.g (-t,r)) (-QG.Scalar.Fields.reflectADML v)
      (-QG.Scalar.Fields.reflectADML v) = metricPair (D.g (t,r)) v v := by
  let y := energyData c z
  have hSingleton (s : ℝ) : Canonical.restart e [(z,s)] 0 = y := by
    simp [Canonical.restart,Canonical.follow,y]
  obtain ⟨hy,δ,hδ,hSize,hSmall,hDate⟩ := D.regular.2.2.2.2.2.2.2 t ht ⟨0,by simp⟩
  rw [hSingleton] at hy hSize
  have hδ' : δ ∈ Ioc (0 : ℝ) e.small := ⟨hδ, by simpa using hSmall⟩
  have hTime : |t| ≤ e.time / δ := (le_div_iff₀ hδ).mpr (by simpa using hDate)
  obtain ⟨hMetric,hLapse,hShift⟩ := rimSeed_adm_dateParity e hz hδ' hSize hTime
  let w := e.flow y t
  let w' := e.flow y (-t)
  change spatialMetric c w' (e.lift w') = spatialMetric c w (e.lift w) at hMetric
  change (e.lift w').2.1 = (e.lift w).2.1 at hLapse
  change (e.lift w').2.2 = -(e.lift w).2.2 at hShift
  have hNeg : |-t| ≤ e.time / δ := by simpa only [abs_neg] using hTime
  obtain ⟨hBall,hSmooth,_⟩ := (e.evolution y δ hy hSize hδ').1.2 (-t) (abs_le.mp hNeg)
  let h := spatialMetric c w' (e.lift w') r
  let n := 1 + (e.lift w').2.1 r
  let V : Space3 := WithLp.toLp 2 (fun i => (e.lift w').2.2 i r)
  have hSymm : h.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (((e.constrained w' hBall hSmooth).1.margins r).1.1)
  have hRead (s : ℝ) : D.g (s,r) = liftMetric c (e.flow y s) (e.lift (e.flow y s)) r := by
    change liftMetric c (e.flow (Canonical.restart e [(z,0)] 0) s)
      (e.lift (e.flow (Canonical.restart e [(z,0)] 0) s)) r = _
    rw [hSingleton]
  rw [hRead (-t), hRead t]
  change metricPair (assemble h n (fun i => V i)) (-QG.Scalar.Fields.reflectADML v)
    (-QG.Scalar.Fields.reflectADML v) = _
  rw [QG.Scalar.Fields.adm_metricPair_time_reversal hSymm]
  unfold h n V liftMetric
  rw [hMetric,hLapse,hShift]
  simp [w]

/-- On any matching radial chart of the canonical seed diamond, the
positive cone speed is even and the radial shift is odd in signed ADM
time. The same admissibility bound controls both dates. -/
theorem rimSeed_radialDateParity (hz : Seed c χ p z) (A : PilotRadialADM D)
    {t r : ℝ} (ht : t ∈ D.slab) (hr : 0 < r)
    (hA : (t,r) ∈ A.region) (hNeg : (-t,r) ∈ A.region) :
    A.ψ (-t,r) = A.ψ (t,r) ∧ A.lapse (-t,r) = A.lapse (t,r) ∧
      A.shift (-t,r) = -A.shift (t,r) := by
  let y := energyData c z
  have hSingleton (s : ℝ) : Canonical.restart e [(z,s)] 0 = y := by
    simp [Canonical.restart, Canonical.follow, y]
  obtain ⟨_,δ,hδ,hSize,hSmall,hDate⟩ := D.regular.2.2.2.2.2.2.2 t ht ⟨0,by simp⟩
  rw [hSingleton] at hSize
  have hTime : |t| ≤ e.time / δ := (le_div_iff₀ hδ).mpr (by simpa using hDate)
  obtain ⟨hMetric,hLapse,hShift⟩ :=
    rimSeed_adm_dateParity e hz (δ := δ) ⟨hδ, by simpa using hSmall⟩ hSize hTime
  let v := radialPoint r
  have hv : ‖v‖ = r := norm_radialPoint_of_pos hr
  have hn : grazingUnitRadius v = axis 0 :=
    unit_radial (by simp [axis]) hr
  have hActual (s : ℝ) (hs : (s,r) ∈ A.region) :
      liftMetric c (e.flow y s) (e.lift (e.flow y s)) v =
        pilotRadialADM (A.ψ (s,r)) (A.lapse (s,r)) (A.shift (s,r)) (axis 0) := by
    have h := A.metric s v (hv ▸ hs) (hv ▸ hr)
    rw [hv,hn] at h
    change liftMetric c (e.flow (Canonical.restart e [(z,0)] 0) s)
      (e.lift (e.flow (Canonical.restart e [(z,0)] 0) s)) v = _ at h
    rwa [hSingleton] at h
  let w := e.flow y t
  let w' := e.flow y (-t)
  change spatialMetric c w' (e.lift w') = spatialMetric c w (e.lift w) at hMetric
  change (e.lift w').2.1 = (e.lift w).2.1 at hLapse
  change (e.lift w').2.2 = -(e.lift w).2.2 at hShift
  have hReading (s : ℝ) (hs : (s,r) ∈ A.region) :
      spatialMetric c (e.flow y s) (e.lift (e.flow y s)) v = A.ψ (s,r) ^ 4 • (1 : Mat3) := by
    have h := congrArg spatialBlock (hActual s hs)
    simpa only [liftMetric, pilotRadialADM, Energy.spatialBlock_assemble] using h
  have hBlock := (hReading (-t) hNeg).symm.trans
    ((congrFun hMetric v).trans (hReading t hA))
  have hPower : A.ψ (-t,r) ^ 4 = A.ψ (t,r) ^ 4 := by
    simpa using congrArg (fun B : Mat3 => B 0 0) hBlock
  have hψ : A.ψ (-t,r) = A.ψ (t,r) :=
    (pow_left_inj₀ (A.ψ_pos _ hNeg).le (A.ψ_pos _ hA).le (by decide : (4 : ℕ) ≠ 0)).mp hPower
  have hReadN (s : ℝ) (hs : (s,r) ∈ A.region) (hDate : |s| ≤ e.time / δ) :
      1 + (e.lift (e.flow y s)).2.1 v = A.lapse (s,r) := by
    have hMargin : 0 < 1 + (e.lift (e.flow y s)).2.1 v := by
      have hy := CarrierLabels.smoothLabels c z
      have hSol := (e.evolution y δ hy hSize ⟨hδ, by simpa using hSmall⟩).1
      obtain ⟨hb,hw,_⟩ := hSol.2 s (abs_le.mp hDate)
      exact ((e.constrained (e.flow y s) hb hw).1.margins v).2.1
    have h := congrArg lapseOf (hActual s hs)
    rw [liftMetric, hReading s hs, pilotRadialADM,
      Energy.lapseOf_assemble _ _ _ (radial_block_pos (A.ψ_pos _ hs)) hMargin,
      Energy.lapseOf_assemble _ _ _ (radial_block_pos (A.ψ_pos _ hs)) (A.lapse_pos _ hs)] at h
    exact h
  have hReadV (s : ℝ) (hs : (s,r) ∈ A.region) :
      (e.lift (e.flow y s)).2.2 0 v = A.shift (s,r) := by
    have h := congrArg (fun g => shiftOf g 0) (hActual s hs)
    change shiftOf (liftMetric c (e.flow y s) (e.lift (e.flow y s)) v) 0 =
      shiftOf (pilotRadialADM (A.ψ (s,r)) (A.lapse (s,r)) (A.shift (s,r)) (axis 0)) 0 at h
    rw [liftMetric, hReading s hs, pilotRadialADM,
      Energy.shiftOf_assemble _ _ _ (radial_block_pos (A.ψ_pos _ hs)),
      Energy.shiftOf_assemble _ _ _ (radial_block_pos (A.ψ_pos _ hs))] at h
    simpa [axis] using h
  refine ⟨hψ, ?_, ?_⟩
  · rw [← hReadN (-t) hNeg (by simpa only [abs_neg] using hTime), ← hReadN t hA hTime]
    exact congrArg (fun n : Function3 => 1 + n v) hLapse
  · rw [← hReadV (-t) hNeg, ← hReadV t hA]
    exact congrArg (fun V : Vector3 => V 0 v) hShift

/-- On the signed equator every fixed-radius light-speed derivative
vanishes, and the signed shift has zero initial value. -/
theorem rimSeed_radialDateJet (hz : Seed c χ p z) (A : PilotRadialADM D)
    {r : ℝ} (hr : 0 < r) (hA : (0,r) ∈ A.region) :
    A.shift (0,r) = 0 ∧ deriv (fun t => A.lightSpeed (t,r)) 0 = 0 := by
  have hSlab : 0 ∈ D.slab := D.regular.2.1
    ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  have hDirect : Continuous (fun t : ℝ => (t,r)) := continuous_id.prodMk continuous_const
  have hReverse : Continuous (fun t : ℝ => (-t,r)) := continuous_neg.prodMk continuous_const
  have hNeg₀ : (-0,r) ∈ A.region := by simpa using hA
  have hShift := (rimSeed_radialDateParity hz A hSlab hr hA hNeg₀).2.2
  simp only [neg_zero] at hShift
  refine ⟨by linarith, ?_⟩
  have hEven : (fun t => A.lightSpeed (-t,r)) =ᶠ[𝓝 0] fun t => A.lightSpeed (t,r) := by
    filter_upwards [D.regular.1.mem_nhds hSlab,
      hDirect.continuousAt.tendsto (A.open_region.mem_nhds hA),
      hReverse.continuousAt.tendsto (A.open_region.mem_nhds hNeg₀)] with t ht hv hw
    obtain ⟨hψ,hN, _⟩ := rimSeed_radialDateParity hz A ht hr hv hw
    simp only [PilotRadialADM.lightSpeed,hψ,hN]
  have h := hEven.deriv_eq
  rw [deriv_comp_neg (fun t => A.lightSpeed (t,r)) 0, neg_zero] at h
  linarith

open PilotGrazingSelectedRimJet

/-- The entire fixed-coordinate mixed date row comes from the ADM
shift. This removes the light-speed term before differentiation in the
strength and shape parameters, on the same positive-radius collar. -/
theorem rimSeed_fixedSensitivityTime_eq_shift
    {z : Param → Label} {D : ∀ θ, QG.Canonical.Null.Diamond e b (z θ)}
    (A : ∀ θ, PilotRadialADM (D θ)) {β : Param} {r : ℝ} (hr : 0 < r)
    (hSeed : ∀ᶠ θ in 𝓝 β, Seed c χ θ (z θ) ∧ (0,r) ∈ (A θ).region)
    {O : Set (Param × Param)} (hO : IsOpen O) (hq : (β,(0,r)) ∈ O)
    (hS : ContDiffOn ℝ 2 (fun q : Param × Param =>
      (A q.1).lightSpeed q.2 + (A q.1).shift q.2) O) :
    fixedSensitivityTime (fun θ a => (A θ).lightSpeed a + (A θ).shift a) (β,(0,r)) =
      fixedSensitivity (fun θ a => deriv (fun t => (A θ).shift (t,a.2)) a.1) (β,(0,r)) := by
  let S (θ a : Param) := (A θ).lightSpeed a + (A θ).shift a
  rw [fixedSensitivityTime, ← fixedSensitivity_mixed (S := S) hO hS hq]
  have he : (fun θ => fderiv ℝ (S θ) (0,r) (1,0)) =ᶠ[𝓝 β]
      fun θ => deriv (fun t => (A θ).shift (t,r)) 0 := by
    filter_upwards [hSeed] with θ ⟨hz,hA⟩
    have ha := (A θ).open_region.mem_nhds hA
    have hSpeed := ((A θ).lightSpeed_smooth.contDiffAt ha).differentiableAt (by decide)
    have hShift := ((A θ).shift_smooth.contDiffAt ha).differentiableAt (by decide)
    have hLine : HasDerivAt (fun t : ℝ => (t,r)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 r)
    have hLight := (hSpeed.hasFDerivAt.comp_hasDerivAt 0 hLine).deriv
    have hV := (hShift.hasFDerivAt.comp_hasDerivAt 0 hLine).deriv
    change fderiv ℝ ((A θ).lightSpeed + (A θ).shift) (0,r) (1,0) = _
    rw [fderiv_add hSpeed hShift, add_apply, ← hLight, ← hV]
    change deriv (fun t => (A θ).lightSpeed (t,r)) 0 +
      deriv (fun t => (A θ).shift (t,r)) 0 = _
    rw [(rimSeed_radialDateJet hz (A θ) hr hA).2, zero_add]
  unfold fixedSensitivity
  rw [he.fderiv_eq]

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
