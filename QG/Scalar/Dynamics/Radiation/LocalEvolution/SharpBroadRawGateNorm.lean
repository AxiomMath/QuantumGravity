import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRawGate
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadRowTransfer

/-! The raw gate commutator is supported on band three and vanishes
on the smaller plateau band. -/

noncomputable section

open Filter MeasureTheory Set QG.Spectral
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand newton_colour_mono)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1450000

/-- Moving the self-adjoint gate and using cross-count row symmetry
removes the complementary energy column before applying the form bound. -/
theorem broad_raw_gate_norm {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      let E : Spectrum completedHilbert := (base c).F.energy
      ∀ᶠ d : ℝ in atTop, ∀ (t b : Bool) (n j : ℕ),
        let G := broadGate c d 1 2
        let H := Y.A t b n j
        ∀ v : completedHilbert.E, finiteCount (base c) n v →
          ‖G (H v) - H (G v)‖ ≤ d*‖v‖ ∧
          (E.P (newtonColourBand d (1/2)) v = v → G (H v) = H (G v)) := by
  filter_upwards [broad_raw_gate_pair c C] with j₀ hAtStage
  intro W η Z visible Ec δ a Y E
  filter_upwards [hAtStage Z Y, broad_row_transfer Y, eventually_gt_atTop (0 : ℝ)]
    with d hPair hTransfer hd
  intro t b n j G H v hv
  let Hn (m : ℕ) := Y.A t b m j
  let B (i : ℕ) : Op completedHilbert := if t then Y.mask j i else 1
  have hRow : NewtonColourAt Z.window Y.U B (newtonRawKeep Z.window.d b j) Hn := by
    cases t
    · exact Y.unmasked b j
    · exact Y.masked b j
  let P (p : ℝ) := E.P (newtonColourBand d p)
  let Q := E.P (Iic (2*d))
  obtain ⟨_, hSelf, hComm, hCount, hOuter, hInner⟩ :=
    broad_gate c hd (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≤ 10)
  have hAdj : G.adjoint = G := hSelf
  have hPAdj : (P 3).adjoint = P 3 := (E.symm _ measurableSet_Icc).adjoint_eq
  have hLift {p q : ℝ} {u : completedHilbert.E} (hpq : p ≤ q) (hu : P p u = u) :
      P q u = u :=
    (congrArg (P q) hu.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
        (newton_colour_mono hd hpq) u).trans hu)
  have hCeiling {u : completedHilbert.E} (hu : P 3 u = u) : Q u = u := by
    have hSub : newtonColourBand d 3 ⊆ Iic (2*d) := fun _ h =>
      h.2.trans (by linarith only [hd])
    exact (congrArg Q hu.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Iic hSub u).trans hu)
  have hGateOut (u : completedHilbert.E) : P 2 (G u) = G u :=
    DFunLike.congr_fun hOuter u
  have hGate3 (u : completedHilbert.E) : P 3 (G u) = G u :=
    hLift (by norm_num) (hGateOut u)
  have hGateIn {u : completedHilbert.E} (hu : P 1 u = u) : G u = u :=
    (congrArg G hu.symm).trans ((DFunLike.congr_fun hInner u).trans hu)
  have hRow3 (m : ℕ) (u : completedHilbert.E) (hu : finiteCount (base c) m u) (huB : P 2 u = u) :
      P 3 (Hn m u) = Hn m u :=
    hLift (by norm_num : (2 : ℝ)+1/16 ≤ 3)
      ((hTransfer 2 (by norm_num) t b (fun i => W.stage (r i)) m u hu huB).1 j)
  let u := P 3 v
  let y := v-u
  have hu : finiteCount (base c) n u := outer_energy_project_finiteCount measurableSet_Icc hv
  have hu3 : P 3 u = u :=
    outer_projection_of_subset E measurableSet_Icc measurableSet_Icc Subset.rfl v
  have hy : finiteCount (base c) n y := by
    let Ncut : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    change Ncut (v-u) = v-u
    rw [map_sub, show Ncut v = v from hv, show Ncut u = u from hu]
  have hy3 : P 3 y = 0 := by
    change P 3 (v-u) = 0
    rw [map_sub, hu3]
    exact sub_self _
  have hyG : G y = 0 := by
    have hComm3 : Commute G (P 3) :=
      hComm (newtonColourBand d 3) measurableSet_Icc
    have hMove : G (P 3 y) = P 3 (G y) :=
      DFunLike.congr_fun hComm3.eq y
    rw [hy3, map_zero, hGate3] at hMove
    exact hMove.symm
  have hyHG : G (H y) = 0 := by
    let x := G (H y)
    have hx : finiteCount (base c) (n+1) x :=
      hCount (n+1) _ (hRow.step n y hy).1
    have hGx : finiteCount (base c) (n+1) (G x) := hCount (n+1) x hx
    have hOut := hRow3 (n+1) (G x) hGx (hGateOut x)
    have hInnerZero : ⟪x,x⟫_ℂ = 0 := calc
      _ = ⟪G x,H y⟫_ℂ := by
        change ⟪x,G (H y)⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
      _ = ⟪Hn (n+1) (G x),y⟫_ℂ := (hRow.symmetric (n+1) n (G x) y hGx hy).symm
      _ = 0 := by
        rw [← hOut, ← ContinuousLinearMap.adjoint_inner_right, hPAdj, hy3, inner_zero_right]
    exact inner_self_eq_zero.mp hInnerZero
  have hRead : G (H v) - H (G v) = G (H u) - H (G u) := by
    have hSplit : v = u+y := by dsimp only [y]; abel
    conv_lhs => rw [hSplit]
    simp only [map_add, hyG, hyHG, add_zero]
  constructor
  · rw [hRead]
    let x := G (H u) - H (G u)
    have hx3 : P 3 x = x := by
      change P 3 (G (H u) - H (G u)) = _
      rw [map_sub, hGate3, show P 3 (H (G u)) = H (G u) from
        hRow3 n (G u) (hCount n u hu) (hGateOut u)]
    have hForm : ‖⟪x,x⟫_ℂ‖ ≤ d*‖x‖*‖u‖ :=
      hPair t b n j x u hu (hCeiling hx3) (hCeiling hu3)
    have hNorm : ‖x‖ ≤ d*‖u‖ := by
      by_cases hx : ‖x‖ = 0
      · rw [hx]
        positivity
      · have hSq : ‖x‖ * ‖x‖ ≤ (d*‖u‖)*‖x‖ := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two,
            mul_right_comm d ‖x‖ ‖u‖] at hForm
          exact hForm
        exact le_of_mul_le_mul_right hSq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
    exact hNorm.trans (mul_le_mul_of_nonneg_left
      ((fromSpectral E).toEvents.contract measurableSet_Icc v) hd.le)
  · intro hSmall
    have hSmall1 := hLift (by norm_num : (1/2 : ℝ) ≤ 1) hSmall
    have hOut := (hTransfer (1/2) (by norm_num) t b (fun i => W.stage (r i)) n v hv hSmall).1 j
    have hOut1 := hLift (by norm_num : (1/2 : ℝ)+1/16 ≤ 1) hOut
    rw [hGateIn hSmall1, show G (H v) = H v from hGateIn hOut1]

end QG.Scalar.Dynamics.Radiation
