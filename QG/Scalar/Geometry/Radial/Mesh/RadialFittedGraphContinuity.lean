import QG.Scalar.Geometry.Radial.Mesh.RadialFittedSymbolMeasurable
import QG.Scalar.Geometry.Radial.Evolution.RadialProjectedStageCoordinates
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedStrongIncrement

/-! The bounded strong graph neighborhood needed to supply measured
physical slots on the fitted translated orbit. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.ScalarModel.BH (Schedule constraintsNorm units)
open Dirichlet (ScalarCompletion StrongPhaseSixParameter phaseSixAuxiliary)

open private stationary_weak_zero from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixRotationUniqueness

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A continuous completed free family of selected stationary endpoints
has jointly continuous transported conformal and shift slots whenever
the physical endpoints have exact representatives in one fixed strong
ball. The comparison is membership of the selected solutions in the
inverse-function neighborhood. No continuity of the representatives is
assumed. -/
theorem continuation_phaseSix_selected_slots_continuous
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C) :
    ∃ ε > (0 : ℝ), ∀ {T : Type*} [TopologicalSpace T]
      (u : T → Amp) (_hu : ∀ x, SmoothEnergy (u x))
      (_hp : Continuous (fun x => coordinates 6 (u x))) (L : ℝ)
      (_hStat : ∀ x, Energy.Stationary units (u x) 0 (A.solve t (u x)))
      (_hRep : ∀ x, ∃ v : AuxiliarySlot → ScalarCompletion 6,
        let p := coordinates 6 (u x) - coordinates 6 (A.y t)
        (p, v) ∈ ball (0 : StrongPhaseSixParameter) ε ∧
          phaseSixAuxiliary (A.a t) (p, v) = A.solve t (u x)),
      ∀ i : Option Axis, Continuous (fun w : T × Space3 =>
        auxiliarySlot (dilatedAux L (A.solve t (u w.1))) (false, i) w.2) := by
  obtain ⟨Z, _, hZ, hGraph⟩ := Dirichlet.continuationCentre_phaseSixStationaryGraph A t hC 1 one_ne_zero
  obtain ⟨ε₁, hε₁, hGraph⟩ := Metric.eventually_nhds_iff.mp hGraph
  obtain ⟨ε₂, hε₂, hLocal⟩ := Metric.eventually_nhds_iff.mp (hZ.eventually (by simp))
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {T} _ u hu hp L hStat hRep => ?_⟩
  let p (x : T) := coordinates 6 (u x) - coordinates 6 (A.y t)
  choose v hv using hRep
  have hBall (x : T) : (p x, v x) ∈ ball (0 : StrongPhaseSixParameter) (min ε₁ ε₂) := (hv x).1
  have hZcont : ContinuousOn Z (range p) := by
    rintro _ ⟨x, rfl⟩
    have hIn : (p x, v x) ∈ ball (0 : StrongPhaseSixParameter) ε₂ :=
      ball_subset_ball (min_le_right _ _) (hBall x)
    have hNorm : ‖p x‖ < ε₂ := norm_fst_le (p x, v x) |>.trans_lt (by
      simpa only [mem_ball, dist_zero_right] using hIn)
    exact (hLocal (by simpa only [mem_ball, dist_zero_right] using hNorm)).continuousAt.continuousWithinAt
  have hb (i : AuxiliarySlot) : Continuous (auxiliarySlot (A.a t) i) :=
    (((A.lift t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem (A.a t) i)).1 0).continuous
  refine continuous_phaseSix_auxiliary_slots_of_graph p (hp.sub continuous_const) Z hZcont
    (A.a t) hb (a := fun x => dilatedAux L (A.solve t (u x))) L ?_
  intro x
  have hIn : (p x, v x) ∈ ball (0 : StrongPhaseSixParameter) ε₁ :=
    ball_subset_ball (min_le_left _ _) (hBall x)
  have hEq : phaseSixAuxiliary (A.a t) (p x, v x) = A.solve t (u x) := (hv x).2
  have hCoord : coordinates 6 (A.y t) + p x = coordinates 6 (u x) := by
    dsimp only [p]
    abel
  have hZeq : Z (p x) = v x := by
    apply (hGraph hIn (u x) (hu x) hCoord).mpr
    rw [hEq]
    exact stationary_weak_zero (hStat x) (hu x)
  rw [hZeq, hEq]

/-- On the valid placed tube, the same small strong-graph comparison
used for the selected radial branch supplies the measured six-mass defect
and the ordinary Lebesgue integrability of the fitted symbol. -/
theorem continuation_stage_onTube_of_phaseSix_graph
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C) :
    ∃ ε > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
      (_hb : 1 ≤ s.band j) {L : ℝ} (_hL : L ∈ Icc (1 / 4 : ℝ) 4)
      {d : ℝ} (_hd : 0 < d) {B : ℕ → ℝ}
      (_chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
      {z : Amp} (_hz : Amplitude z) (_hValid : S.valid) (_hInput : z ∈ S.tube)
      (_hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
        S.project (DS.translate y z) ∈ S.tube)
      (_hPlaced : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
        let q := S.radialData (S.project (DS.translate y z))
        let e := toEnergy units q
        S.solve q = dilatedSolve L (A.solve t) e ∧
        xNorm 6 (e - toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) <
          d / (2 * 4 ^ (6 : ℕ)))
      (_hRep : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
        let q := S.radialData (S.project (DS.translate y z))
        let u := dilatedEnergy L⁻¹ (toEnergy units q)
        ∃ v : AuxiliarySlot → ScalarCompletion 6,
          let p := coordinates 6 u - coordinates 6 (A.y t)
          (p, v) ∈ ball (0 : StrongPhaseSixParameter) ε ∧
            phaseSixAuxiliary (A.a t) (p, v) = A.solve t u),
      S.onTube z := by
  obtain ⟨ε, hε, hCont⟩ := continuation_phaseSix_selected_slots_continuous A t hC
  refine ⟨ε, hε, fun {s} {j} S hb {L} hL {d} hd {B} chart {z} hz hValid hInput hProj hPlaced hRep => ?_⟩
  let w (y : Space3) := S.project (DS.translate y z)
  let U := {y : Space3 | S.edge < probePower S.probe (w y)}
  let q (y : U) := S.radialData (w y)
  let e (y : U) := toEnergy units (q y)
  let u (y : U) := dilatedEnergy L⁻¹ (e y)
  have hLocal (y : U) : SmoothEnergy (u y) ∧ xNorm 6 (u y - A.y t) < d :=
    continuation_inverse_dilated_overlap A t hL
      (stage_radialData_smoothEnergy S (stage_project_amplitude S _))
      (hPlaced y y.prop).2
  have hCoord : Continuous (fun y => coordinates 6 (u y)) :=
    stage_projected_radial_coordinates_continuous S hb hL hz hValid hProj 6
  have hStationary (y : U) : Energy.Stationary units (u y) 0 (A.solve t (u y)) :=
    (chart.2 _ (hLocal y).1 (hLocal y).2).1
  have hF := hCont u (fun y => (hLocal y).1) hCoord L hStationary (fun y => hRep y y.prop)
  refine continuation_stage_onTube_of_fitted_measurable_auxiliary A t hd chart S hL hz hValid
    hInput hProj hPlaced ?_
  show ∀ i : Option Axis, Measurable (fun p : U × Space3 =>
    auxiliarySlot (S.solve (q p.1)) (false, i) p.2)
  intro i
  have hM := (hF i).measurable
  have he (p : U × Space3) :
      auxiliarySlot (dilatedAux L (A.solve t (u p.1))) (false, i) p.2 =
        auxiliarySlot (S.solve (q p.1)) (false, i) p.2 := by
    have hSolve := (hPlaced p.1 p.1.prop).1
    change S.solve (q p.1) = dilatedAux L (A.solve t (u p.1)) at hSolve
    exact congrArg (fun a : Aux => auxiliarySlot a (false, i) p.2) hSolve.symm
  rw [funext he] at hM
  exact hM


/-- A strict aperture for the recentered data and a centered order-six
constraint bound imply the exact selected graph comparison. The two
margins are independent of stage, input, translation, and dilation ratio
in the prescribed interval, at the fixed continuation date. -/
theorem continuation_stage_onTube_of_constraints_increment
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t)) :
    ∃ d₀ > (0 : ℝ), ∃ κ > (0 : ℝ),
      ∀ {s : Schedule} {j : ℕ} (S : Stage s j) (_hb : 1 ≤ s.band j)
      {L : ℝ} (_hL : L ∈ Icc (1 / 4 : ℝ) 4)
      {z : Amp} (_hz : Amplitude z) (_hValid : S.valid) (_hInput : z ∈ S.tube)
      (_hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
        S.project (DS.translate y z) ∈ S.tube)
      (_hPlaced : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
        let q := S.radialData (S.project (DS.translate y z))
        let e := toEnergy units q
        S.solve q = dilatedSolve L (A.solve t) e ∧
          xNorm 6 (e - toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) <
            d₀ / (2 * 4 ^ (6 : ℕ)) ∧
          constraintsNorm 6 (A.solve t (dilatedEnergy L⁻¹ e) - A.a t) ≤ ENNReal.ofReal κ),
      S.onTube z := by
  obtain ⟨ε, hε, hGraph⟩ := continuation_stage_onTube_of_phaseSix_graph A t hC
  let d₀ := min d ε
  let K := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ)
  let κ := ε / (K + 1)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hDen : 0 < K + 1 := by positivity
  have hκ : 0 < κ := div_pos hε hDen
  have hBudget : K * κ < ε := by
    rw [show K * κ = (K * ε) / (K + 1) by dsimp [κ]; ring]
    apply (div_lt_iff₀ hDen).mpr
    nlinarith only [hε]
  refine ⟨d₀, lt_min hd hε, κ, hκ, fun {s} {j} S hb {L} hL {z} hz hValid hInput hProj hPlaced => ?_⟩
  refine hGraph S hb hL hd chart hz hValid hInput hProj ?_ ?_
  · intro y hy
    obtain ⟨hSolve, hFree, _⟩ := hPlaced y hy
    exact ⟨hSolve, hFree.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))⟩
  · intro y hy
    obtain ⟨_, hFree, hAux⟩ := hPlaced y hy
    obtain ⟨hu, hNear⟩ := continuation_inverse_dilated_overlap A t hL
      (stage_radialData_smoothEnergy S (stage_project_amplitude S _)) hFree
    exact Dirichlet.onBranch_phaseSixAuxiliary_ball_of_constraintsNorm chart (A.lift t).2.1 hd hu
      (hNear.trans_le (min_le_left _ _)) hκ.le (hNear.trans_le (min_le_right _ _)) hBudget hAux

end QG.Scalar.Geometry
