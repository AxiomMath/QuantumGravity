import QG.Scalar.Fields.Flight.Corrections.FlightFrameConeGerm

/-! The physical frequency on the signed radial line of the spherical seed. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian
open ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Canonical.BH.FractionSymbol

open private singletonPsi singletonLapse singletonShift singletonConformal
  singleton_spatial_block singleton_margins spherical_shift_axis from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem flight_frame_time_light {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (F : EinsteinFlow c) (B : SeedBox e hχ b τ center)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    {θ : Param} (hθ : θ ∈ B.V) {t : ℝ} (ht : t ∈ Ioo (-τ) τ)
    (r : ℝ) {a : Space3} (ha : ‖a‖ = 1) (k : Space3) :
    flightFrameFrequency F χ (θ,t) (r • a) k =
      ((singletonLapse e (B.z θ) (t,r) / singletonPsi e (B.z θ) (t,r)^2 * ‖k‖ -
        singletonShift e (B.z θ) (t,r) * ⟪a,k⟫_ℝ : ℝ) : ℂ) := by
  obtain ⟨S, _⟩ := B.spherical θ
  have htD : t ∈ (B.D θ).slab := B.slab θ ▸ ht
  let w := Canonical.segment e [(B.z θ,0)] 0 t
  let u := e.lift w
  let H := baseDensityValues c w u (r • a)
  let V (y : Space3) : Space3 := WithLp.toLp 2 (fun i : Axis => u.2.2 i y)
  let U := (ℝ ∙ (axis 0 - a))ᗮ.reflection
  have hU : U (axis 0) = a := Submodule.reflection_sub (by simp [axis, ha])
  have hUr : U (radialPoint r) = r • a := by
    rw [radialPoint, map_smul, hU]
  have hAxis := spherical_shift_axis V (S.shift_equivariant t htD) r
  have hShift : V (r • a) = singletonShift e (B.z θ) (t,r) • a := by
    rw [← hUr, show V (U (radialPoint r)) = U (V (radialPoint r)) from
      S.shift_equivariant t htD U (radialPoint r), hAxis, map_smul, hU]
    rfl
  have hConf : 1 + u.1.1 (r • a) = singletonConformal e (B.z θ) (t,r) := by
    rw [← hUr, show u.1.1 (U (radialPoint r)) = u.1.1 (radialPoint r) from
      S.conformal_invariant t htD U (radialPoint r)]
    rfl
  have hLapse : 1 + H.lapseCorrection = singletonLapse e (B.z θ) (t,r) := by
    change 1 + u.2.1 (r • a) = _
    rw [← hUr, show u.2.1 (U (radialPoint r)) = u.2.1 (radialPoint r) from
      S.lapse_invariant t htD U (radialPoint r)]
    rfl
  let ψ := singletonPsi e (B.z θ) (t,r)
  have hPositive := (singleton_margins S (t,r) ⟨htD, mem_univ _⟩).1
  have hψ : 0 < ψ := Real.rpow_pos_of_pos hPositive _
  have hψPow : ψ^4 = singletonConformal e (B.z θ) (t,r) :=
    Real.rpow_inv_natCast_pow (n := 4) hPositive.le (by decide)
  have hSpatial : H.metric = (1 + u.1.1 (r • a)) • (1 : Mat3) :=
    singleton_spatial_block S htD (r • a)
  have hMetric : H.metric = ψ^4 • (1 : Mat3) := by
    rw [hSpatial, hConf, hψPow]
  have hRoot : flightFrameRoot H = ψ := by
    rw [flightFrameRoot, hMetric, show ψ^4 = (ψ^2)^2 by ring]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hψ.le]
  have hShiftEntry (i : Axis) : H.shift i = singletonShift e (B.z θ) (t,r) * a i :=
    congrArg (fun v : Space3 => v i) hShift
  have hDot : (∑ i : Axis, H.shift i * k i) =
      singletonShift e (B.z θ) (t,r) * ⟪a,k⟫_ℝ := by
    rw [grazingInner_coords, Finset.mul_sum]
    simp only [hShiftEntry, mul_assoc]
  have hRestart : Canonical.restart e [(B.z θ,0)] 0 = energyData c (B.z θ) := by
    simp [Canonical.restart, Canonical.follow]
  have hState : F.flow (energyData c (seedLabel c χ θ)) t = w := by
    rw [← B.label θ hθ, ← hFlow]
    unfold w Canonical.segment
    rw [hRestart]
  let y := F.flow (energyData c (seedLabel c χ θ)) t
  change flightFrameCone (baseDensityValues c y (F.base.lift y) (r • a)) k = _
  rw [show y = w from hState, ← hLift]
  change flightFrameCone H k = _
  rw [flightFrameCone, hLapse, hRoot, hDot]

end QG.Scalar.Fields
