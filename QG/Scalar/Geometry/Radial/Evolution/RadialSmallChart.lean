import QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement
import QG.Scalar.Geometry.MassVariation.MassRayStrongLiftGerm
import QG.Scalar.Geometry.Dirichlet.StrongBranch
import QG.Scalar.Geometry.Dirichlet.WeakDerivatives

/-! Independent radiality and exact radial solves on the canonical small
stationary chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Boson QG.Geometry QG.Canonical QG.Canonical.SmallBranch
open QG.Canonical.BH.RegularFlow
open QG.ScalarModel.BH (units Schedule)
open QG.Canonical.BH.FractionSymbol
open private dilatedEnergy_scalarOnly from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement
open private rotated_conformal_slot from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryRotation
open private pureRotation rotation_point from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private radial_of_local_rotations from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixSphere
open private conformal_momentum_limit_of_derivative_end from QG.Scalar.Geometry.Radial.Evolution.RadialContinuation
open private regularSolve_of_scalar_fields from QG.Scalar.Geometry.Radial.Evolution.RadialSolve

local notation "Rotation" => (Space3 ≃ₗᵢ[ℝ] Space3)

set_option synthInstance.maxSize 2048

private def rotateSmallSlots (U : Rotation) (p : Auxiliary 2) : AuxiliarySlot → ScalarCompletion 2
  | (b, none) => dirichletRotate U 2 (slot (b, none) p)
  | (b, some i) => ∑ j : Axis, (U (axis j)) i • dirichletRotate U 2 (slot (b, some j) p)

private theorem rotateSmallSlots_refl (p : Auxiliary 2) :
    rotateSmallSlots (LinearIsometryEquiv.refl ℝ Space3) p = fun q => slot q p := by
  funext q
  rcases q with ⟨b, _ | i⟩
  · simp [rotateSmallSlots]
  · simp only [rotateSmallSlots, dirichletRotate_refl]
    change (∑ j : Axis, (axis j) i • slot (b, some j) p) = _
    classical
    have h (j : Axis) : (axis j) i = if j = i then 1 else 0 := by
      by_cases hij : j = i
      · subst j
        simp [axis]
      · simp [axis, hij, Ne.symm hij]
    simp [h, ite_smul]

private theorem continuous_rotateSmallSlots {α : Type} [TopologicalSpace α]
    (U : α → Rotation) (hU : ∀ i : Axis, Continuous (fun r => U r (axis i))) (p : Auxiliary 2) :
    Continuous (fun r => rotateSmallSlots (U r) p) := by
  have hPull (q : AuxiliarySlot) :
      Continuous (fun r => dirichletRotate (U r) 2 (slot q p)) :=
    continuous_dirichletRotate 2 U hU _ continuous_const
  apply continuous_pi
  rintro ⟨b, _ | i⟩
  · exact hPull (b, none)
  · exact continuous_finsetSum _ fun j _ =>
      ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).comp (hU j)).smul (hPull (b, some j))

private theorem realizeAux_rotateSmallSlots (U : Rotation) (p : Auxiliary 2) :
    realizeAux (assembleAux (rotateSmallSlots U p)) = rotatedAux U (realizeAux p) := by
  let a := realizeAux p
  have he (q : AuxiliarySlot) (x : Space3) :
      auxiliarySlot a q x = dirichletValue 0 (slot q p) x := by
    rw [show a = realizeAux p from rfl, auxiliarySlot_realizeAux]
    rfl
  have hSlot (q : AuxiliarySlot) : auxiliarySlot (realizeAux (assembleAux (rotateSmallSlots U p))) q =
      auxiliarySlot (rotatedAux U a) q := by
    funext x
    rw [auxiliarySlot_realizeAux, slot_assembleAux]
    change dirichletValue 0 (rotateSmallSlots U p q) x = _
    rcases q with ⟨b, _ | i⟩
    · rw [rotateSmallSlots, dirichletValue_rotate, ← he]
      cases b <;> exact congrArg _ (rotation_point U x).symm
    · simp only [rotateSmallSlots, map_sum, map_smul, BoundedContinuousFunction.sum_apply,
        BoundedContinuousFunction.smul_apply, smul_eq_mul, dirichletValue_rotate, ← he]
      cases b
      · change _ = (∑ j : Axis, (U (axis j)) i *
          auxiliarySlot a (false, some j) ((pureRotation U).point x))
        rw [rotation_point]
      · change _ = (∑ j : Axis, (U (axis j)) i *
          auxiliarySlot a (true, some j) ((pureRotation U).point x))
        rw [rotation_point]
  exact Prod.ext (Prod.ext (hSlot (false, none)) (funext fun i => hSlot (false, some i)))
    (Prod.ext (hSlot (true, none)) (funext fun i => hSlot (true, some i)))

/-- The exact small stationary class fixes nearby rotations at every
smooth scalar-radial input in its full domain. The strict physical
auxiliary norm radius supplies the neighborhood of the identity. -/
theorem smallStationaryClass_nearby_rotations_fix {R : ℝ} {solve : Amp → Aux}
    (B : StationaryClass units R solve) {y : Amp} (hy : inBall R y) (hs : SmoothEnergy y)
    (hScalar : ScalarOnly y) (hStat : Energy.Stationary units y 0 (solve y))
    {α : Type} [TopologicalSpace α] {r₀ : α} (U : α → Rotation)
    (hU : ∀ i : Axis, Continuous (fun r => U r (axis i)))
    (hU₀ : U r₀ = LinearIsometryEquiv.refl ℝ Space3)
    (hPosition : ∀ r x, position y sc ((U r).symm x) = position y sc x)
    (hVelocity : ∀ r x, velocity y sc ((U r).symm x) = velocity y sc x) :
    ∀ᶠ r in 𝓝 r₀, rotatedAux (U r) (solve y) = solve y := by
  let a := solve y
  have ha := B.chosen y hy hs
  obtain ⟨p, hp, hCoord, _⟩ := exists_auxiliary_of_smooth a
    (fun f hf => (hStat.regular f hf).1) hStat.dirichlet ha.1
  let w (r : α) := assembleAux (rotateSmallSlots (U r) p)
  have hw (r : α) : realizeAux (w r) = rotatedAux (U r) a := by
    change realizeAux (assembleAux (rotateSmallSlots (U r) p)) = _
    rw [realizeAux_rotateSmallSlots, hp]
  have hc : Continuous w := by
    change Continuous (fun r => ((_, _), _, _))
    exact (continuous_apply (false, none) |>.comp (continuous_rotateSmallSlots U hU p)).prodMk
      (assembleVector.continuous.comp (continuous_pi fun i =>
        (continuous_apply (false, some i)).comp (continuous_rotateSmallSlots U hU p))) |>.prodMk
      (((continuous_apply (true, none)).comp (continuous_rotateSmallSlots U hU p)).prodMk
        (assembleVector.continuous.comp (continuous_pi fun i =>
          (continuous_apply (true, some i)).comp (continuous_rotateSmallSlots U hU p))))
  have hw₀ : w r₀ = p := by
    simp [w, hU₀, rotateSmallSlots_refl]
  let N (r : α) := ∑ q : AuxCoordinate, ‖strongCoordinates (w r) q‖
  have hN : Continuous N := continuous_finsetSum _ fun q _ =>
    ((continuous_apply q).comp (strongCoordinates.continuous.comp hc)).norm
  have hN₀ : N r₀ < B.auxRadius := by
    simpa only [N, hw₀, hCoord, auxNorm] using ha.2
  filter_upwards [hN.continuousAt.tendsto.eventually_lt_const hN₀] with r hr
  have hrot := stationary_rotated_aux (U r) hScalar hs (hPosition r) (hVelocity r) hStat
  have hSmooth : ∀ f ∈ auxFields (realizeAux (w r)), ∀ n : ℕ, ContDiff ℝ n f := by
    rw [hw]
    exact fun f hf => (hrot.regular f hf).1
  have hsmall : smallAux B.auxRadius (realizeAux (w r)) :=
    ⟨memLp_derivative_realizeAux hSmooth,
      by simpa only [auxNorm, auxCoordinates_realizeAux hSmooth] using hr⟩
  rw [hw] at hsmall
  exact B.unique y hy hs _ hrot hsmall

/-- The conformal and lapse slots of the small stationary chart are
radial on the whole smooth scalar-radial part of its input ball. -/
theorem smallStationaryClass_radial_scalar_slots {R : ℝ} {solve : Amp → Aux}
    (B : StationaryClass units R solve) {q : Amp} (hy : inBall R (toEnergy units q))
    (hs : SmoothEnergy (toEnergy units q)) (hScalar : ScalarOnly (toEnergy units q))
    (hRadial : radialScalar q) (hStat : Energy.Stationary units (toEnergy units q) 0 (solve (toEnergy units q))) :
    ∀ x x' : Space3, ‖x‖ = ‖x'‖ →
      (solve (toEnergy units q)).1.1 x = (solve (toEnergy units q)).1.1 x' ∧
      (solve (toEnergy units q)).2.1 x = (solve (toEnergy units q)).2.1 x' := by
  let a := solve (toEnergy units q)
  let f (x : Space3) := (a.1.1 x, a.2.1 x)
  have h := radial_of_local_rotations f (fun {α} _ {r₀} U hU hU₀ =>
    (smallStationaryClass_nearby_rotations_fix B hy hs hScalar hStat U hU hU₀
      (fun r x => (radial_scalar_fields hRadial (U r).symm x).1)
      (fun r x => (radial_scalar_fields hRadial (U r).symm x).2)).mono (fun r he x => by
      have h₁ : (rotatedAux (U r) a).1.1 x = a.1.1 ((U r).symm x) :=
        congrArg a.1.1 (rotation_point (U r) x)
      have h₂ : (rotatedAux (U r) a).2.1 x = a.2.1 ((U r).symm x) :=
        congrArg a.2.1 (rotation_point (U r) x)
      rw [show rotatedAux (U r) a = a from he] at h₁ h₂
      exact Prod.ext h₁.symm h₂.symm))
  exact fun x x' hxx => Prod.ext_iff.mp (h x x' hxx)

/-- The exact conformal lapse and momentum constraints and the physical
derivative end provide the regular radial solve throughout the scalar
radial part of the small stationary input ball. -/
theorem smallStationaryClass_regularSolve {R : ℝ} {solve : Amp → Aux}
    (B : StationaryClass units R solve) {q : Amp} (hy : inBall R (toEnergy units q))
    (hs : SmoothEnergy (toEnergy units q)) (hScalar : ScalarOnly (toEnergy units q))
    (hRadial : radialScalar q) (hStat : Energy.Stationary units (toEnergy units q) 0 (solve (toEnergy units q))) :
    regularSolve q (solve (toEnergy units q)) (radialFourthRoot (solve (toEnergy units q))) := by
  have h := smallStationaryClass_radial_scalar_slots B hy hs hScalar hRadial hStat
  have hConf := stationary_radialFourthRoot hStat hScalar (fun x x' he => (h x x' he).1)
  have hn (x : Space3) : 0 ≤ radialFourthRoot (solve (toEnergy units q)) ‖x‖ :=
    radialFourthRoot_nonneg _ _
  have hEnd := conformal_momentum_limit_of_derivative_end hStat hScalar hConf hn (fun i j =>
    stationary_partialD_tendsto_cobounded hStat (B.chosen _ hy hs).1 (false, some i) j)
  exact regularSolve_of_scalar_fields hs hStat hScalar hConf hn
    (fun U x => (radial_scalar_fields hRadial U x).1)
    (fun U x => (radial_scalar_fields hRadial U x).2) hEnd

/-- Every smooth native spherical datum in the canonical Einstein
small-data ball has a regular radial solve, with the same input radius
for all stages and all placements. -/
theorem solveStrong_regularSolve_radialData {s : Schedule} {j : ℕ} (S : Stage s j)
    {z : Amp} (hz : Amplitude z) :
    let B := solveStrong units
    let q := S.radialData z
    inBall B.radius (toEnergy units q) →
      regularSolve q (B.base.lift (toEnergy units q)) (radialFourthRoot (B.base.lift (toEnergy units q))) := by
  intro B q hy
  have hs := stage_radialData_smoothEnergy S hz
  exact smallStationaryClass_regularSolve B.stationaryBranch hy hs (scalarOnly_spherical_energy _)
    (spherical_is_radial _) (B.constrained _ hy hs).1

/-- The selected order-six branch agrees with the canonical small chart
at every endpoint satisfying the explicit canonical zeroth-jet budget. -/
theorem onBranch_eq_smallStationaryClass_of_zeroth_bound {R : ℝ} {lift : Amp → Aux}
    (B : StationaryClass units R lift) {y u : Amp} {a : Aux} {d : ℝ} {M : ℕ → ℝ}
    {solve : Amp → Aux} (chart : Canonical.BH.onBranch y a 6 d M solve)
    (hu : SmoothEnergy u) (hnear : xNorm 6 (u-y) < d) (hBall : inBall R u)
    (hM : (Fintype.card AuxCoordinate : ℝ) * M 0 < B.auxRadius) :
    solve u = lift u :=
  B.unique u hBall hu _ (chart.2 _ hu hnear).1
    ⟨onBranch_memLp_derivative chart hu hnear,
      (onBranch_auxNorm_le_zeroth_bound chart hu hnear).trans_lt hM⟩

/-- For an entrance inside the canonical X₂ radius with a strict
zeroth-jet budget, one native scalar Fourier L² width suffices to make
all transported selected endpoints regular radial at this stage. -/
theorem continuation_transported_stage_radialSolve_of_small_chart
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {s : Schedule} {j : ℕ}
    (S : Stage s j) {d : ℝ} {B : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hSmall : (Fintype.card AuxCoordinate : ℝ) * B 0 < (solveStrong units).stationaryBranch.auxRadius)
    (hpower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * S.edge ≤ probePower S.probe (L • dilate L (toAmp units (A.y t))))
    (hBand : 2 / s.band j * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t)) <
      min d ((solveStrong units).radius - xNorm 2 (A.y t)) / (2 * 4 ^ (6 : ℕ))) :
    ∃ ρ > (0 : ℝ), ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ (z : Amp) (a : Space3), Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc) 2 volume < ρ →
      let q := S.radialData z
      let u := toEnergy units q
      let b := dilatedSolve L (A.solve t) u
      regularSolve q b (radialFourthRoot b) := by
  let F := solveStrong units
  let d' := min d (F.radius - xNorm 2 (A.y t))
  have hBand' : 2 / s.band j * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t)) < d / (2 * 4 ^ (6 : ℕ)) :=
    hBand.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
  obtain ⟨ρ₁, hρ₁, hPlace⟩ := continuation_transported_stage_radialSolve A t S chart hpower hBand'
  obtain ⟨ρ₂, hρ₂, hOverlap⟩ := continuation_native_radialData_overlap A t S 6 hpower hBand
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun L hL z a hz hNear => ?_⟩
  let q := S.radialData z
  let u := toEnergy units q
  let y := dilatedEnergy L⁻¹ u
  let c := A.solve t y
  let b := dilatedSolve L (A.solve t) u
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hLinv : 0 < L⁻¹ := inv_pos.mpr hLpos
  obtain ⟨hu, hOverlap₀⟩ := hOverlap L hL z a hz (hNear.trans_le (min_le_right ρ₁ ρ₂))
  obtain ⟨hy, hChart⟩ := continuation_inverse_dilated_overlap A t hL hu hOverlap₀
  change xNorm 6 (y-A.y t) < d' at hChart
  have hNearSelected := hChart.trans_le (min_le_left d (F.radius - xNorm 2 (A.y t)))
  have hDiff : xNorm 2 (y-A.y t) < F.radius - xNorm 2 (A.y t) :=
    (lower_X (by decide : 2 ≤ 6) (x_sub (hy 6) ((A.lift t).2.1 6))).2.trans_lt
      (hChart.trans_le (min_le_right _ _))
  have hBall : inBall F.radius y := by
    refine ⟨hy 2, ?_⟩
    calc
      xNorm 2 y = xNorm 2 ((y-A.y t) + A.y t) := by rw [sub_add_cancel]
      _ ≤ xNorm 2 (y-A.y t) + xNorm 2 (A.y t) :=
        xNorm_add_le (x_sub (hy 2) ((A.lift t).2.1 2)) ((A.lift t).2.1 2)
      _ < F.radius := by linarith only [hDiff]
  have hSelect : c = F.base.lift y :=
    onBranch_eq_smallStationaryClass_of_zeroth_bound F.stationaryBranch chart hy hNearSelected hBall hSmall
  have hStat := (F.constrained y hBall hy).1
  have hScalar : ScalarOnly y := dilatedEnergy_scalarOnly hLinv.ne' (scalarOnly_spherical_energy _)
  have hPos (U : Rotation) (x : Space3) : position y sc (U x) = position y sc x := by
    simp only [y, dilatedEnergy_position hLinv, ← map_smul]
    exact (radial_scalar_fields (spherical_is_radial _) U (L⁻¹⁻¹ • x)).1
  have hVel (U : Rotation) (x : Space3) : velocity y sc (U x) = velocity y sc x := by
    simp only [y, dilatedEnergy_velocity hLinv, ← map_smul]
    exact congrArg (L⁻¹⁻¹ * ·) (radial_scalar_fields (spherical_is_radial _) U (L⁻¹⁻¹ • x)).2
  have hSpheres : ∀ x x' : Space3, ‖x‖ = ‖x'‖ → c.1.1 x = c.1.1 x' := by
    rw [hSelect]
    apply radial_of_local_rotations
    intro α _ r₀ U hU hU₀
    exact (smallStationaryClass_nearby_rotations_fix F.stationaryBranch hBall hy hScalar hStat U hU hU₀
      (fun r => hPos (U r).symm) (fun r => hVel (U r).symm)).mono fun r hr x => by
        have he : (rotatedAux (U r) (F.base.lift y)).1.1 x =
            (F.base.lift y).1.1 ((U r).symm x) := congrArg (F.base.lift y).1.1 (rotation_point (U r) x)
        rw [hr] at he
        exact he.symm
  have hStage := (hPlace L hL z a hz (hNear.trans_le (min_le_left ρ₁ ρ₂))).2
  apply hStage
  intro U _
  funext x
  rw [rotated_conformal_slot]
  change c.1.1 (L⁻¹ • U.symm x) = c.1.1 (L⁻¹ • x)
  exact hSpheres _ _ (by rw [norm_smul, norm_smul, U.symm.norm_map])

end QG.Scalar.Geometry.Dirichlet
