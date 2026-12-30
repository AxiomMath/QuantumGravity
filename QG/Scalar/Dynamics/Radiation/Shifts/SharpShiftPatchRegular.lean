import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuter
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRegular
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatchInner
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatchSubtraction
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatchSpecies
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatchLift
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftTagged

/-! The marked hard shell through the regular Newton rotation, in both orders. -/

noncomputable section

open Filter Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest speciesTest)
open QG.Scalar.Integration.RegisteredSplitting (Anchor Slow outerWord Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

open private regular_hard_compose from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRegular
open private shift_outer_carrier_fixed from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterCompose

private theorem shift_patch_inner_hard {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube 25 η j₀ W) :
    ShiftOuterHardPropagation c (c.length*(6/(2 : ℝ)^Z.window.d)) Z.inner.map := by
  let H := c.length*(6/(2 : ℝ)^Z.window.d)
  obtain ⟨V, hZ, hV⟩ := sharp_shift_shell_inner_colour Z (H := H) le_rfl
  let I : Unitary completedHilbert completedHilbert := LinearIsometryEquiv.refl ℂ _
  have hId : ShiftOuterHardPropagation c H I := by
    intro C C₀ θ θ' N hC hC₀ hθ hGap hθ' hN
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd sign
    rw [zero_mul]
    have hFixed (v : completedHilbert.E) :
        (if sign then (I : completedHilbert.E → completedHilbert.E)
         else (I.symm : completedHilbert.E → completedHilbert.E)) v = v := by
      cases sign <;> rfl
    exact (ShiftOuterStep.of_fixed (c := c) (H := H)
      (P := ShiftOuterHard c C C₀ d θ') (fun v _ => hFixed v)).to_weaker
      (fun _ => shiftOuterHard_weaken hd hGap.le)
  have hIdTrans : ((V 0 1).trans (V 1 1)).trans I = (V 0 1).trans (V 1 1) := by
    apply LinearIsometryEquiv.ext
    intro v
    rfl
  rw [hZ, ← hIdTrans]
  exact @regular_hard_compose c H (V 0 1) (V 1 1) I (hV 0).2 (hV 1).2 hId

private theorem shift_patch_carrier {c : Constants} {x : Realized c} {W : Windows}
    {a : ℝ} {m : ℕ} {B H : ℝ} {F K G : ℕ → Op completedHilbert}
    {Sa Ss : FactorMap (elementaryBoundary c)}
    (A : CellRegion.Data x W a m)
    (hSa : Anchor c W A.carrierStart F Sa.map) (hSs : Slow c W A.carrierStart B K G Ss.map)
    (s : Bool) :
    ShiftMarkedStep c H (fun C d => ShiftExterior c (impulseHardThreshold C d))
      (fun _ _ => if s then Sa.map.trans Ss.map else (Sa.map.trans Ss.map).symm) := by
  intro C C₀ θ θ' δ N hC hC₀ hθ hGap hθ' hδ hN
  have hPos := hθ.trans hGap
  have hCarrier := shift_outer_carrier_fixed (B := B) (F := F) (K := K) (G := G)
    A hC hC₀ (ρ := 0) le_rfl (show 0 < θ'/10 by positivity) hPos hθ'
  refine ⟨0, le_rfl, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hCarrier] with d hd hCarrier
  intro L t _ _ _ _ P _
  rw [zero_mul]
  have hFixed (v : completedHilbert.E) (hv : ShiftOuterHard c C C₀ d θ' v) :
      (if s then Sa.map.trans Ss.map else (Sa.map.trans Ss.map).symm : Unitary _ _) v = v := by
    obtain ⟨⟨hA, hA'⟩, ⟨hS, hS'⟩⟩ := hCarrier v (shiftOuterHard_carrier hv) hSa hSs
    cases s
    · change Sa.map.symm (Ss.map.symm v) = v
      exact (congrArg (Sa.map.symm : completedHilbert.E → completedHilbert.E) hS').trans hA'
    · change Ss.map (Sa.map v) = v
      exact (congrArg (Ss.map : completedHilbert.E → completedHilbert.E) hA).trans hS
  exact (ShiftOuterStep.of_fixed (c := c) (H := H)
    (P := fun v => ShiftOuterHard c C C₀ d θ' v ∧ Supported (base c) v (fun _ k σ => P.value k σ))
    (fun v hv => hFixed v hv.1)).to_weaker
    (fun _ hv => ⟨shiftOuterHard_weaken hd hGap.le hv.1, hv.2⟩)

/-- The same Newton floors give ordinary and marked propagation for the literal regular word. -/
theorem sharp_shift_patch_regular_newton (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {A : CollisionData}
    (S : RadialRegistration.Selection c A) {N j₀ : ℕ} {η δ a : ℝ}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ a)
    (_ : TrialOnsets S.design.windows) {scale : ℝ} (ha : 0 < scale),
    let W := S.design.windows
    let stage := fun j => W.stage (r j)
    let Ec := S.fit.region.carrierStart
    ∀ᶠ first : ℕ in atTop, ∀ original originalSpecies : ℕ → ℝ,
      ∃ floor floorSpecies : ℕ → ℝ, original ≤ floor ∧ originalSpecies ≤ floorSpecies ∧
      ∃ H ≥ (1 : ℝ), ∀ D D' : ℕ → ℝ, floor ≤ D → floorSpecies ≤ D' →
      ∀ {s : Schedule} {B : ℝ}, 0 < B →
      ∀ {U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)}
        {T₀ Tg : Bool → ℕ → Op completedHilbert} {F K G : ℕ → Op completedHilbert},
      FromRows c s visible first stage Y.K (Y.A false) (nearTest c S.design.g D) T₀ 1 B U₀.map →
      FromRows c s visible first stage Y.K (Y.A true) (nearTest c S.design.g D) Tg 1 B Ug.map →
      Anchor c W Ec F Sa.map → Slow c W Ec B K G Ss.map →
      QG.Scalar.Integration.RegisteredSpeciesBlocks.Installed (RegisteredTensor.transfer ha)
        c s stage ha (speciesTest c S.design.g D') B first R.map →
      ShiftOuterPropagation c H (outerWord U₀ Ug Sa Ss R).map ∧
      ∀ s : Bool, ShiftShellMotion c (fun _ _ =>
        let U := (Z.regular (outerWord U₀ Ug Sa Ss R)).map
        if s then U else U.symm) := by
  filter_upwards [sharp_shift_shell_outer_newton_parts c, sharp_patch_subtraction c]
    with visible hOuter hSubtract
  intro A S N j₀ η δ a cube Z Y hW scale ha W stage Ec
  filter_upwards [hOuter S Y hW ha] with first hFirst
  intro original originalSpecies
  obtain ⟨floor, floorSpecies, hFloor, hFloorSpecies, H, hH, hParts⟩ := hFirst original originalSpecies
  refine ⟨floor, floorSpecies, hFloor, hFloorSpecies, H, hH, ?_⟩
  intro D D' hD hD' s B hB U₀ Ug Sa Ss R T₀ Tg F K G h₀ hg hSa hSs hR
  obtain ⟨hOuter, h₀Hard, hgHard, hRHard⟩ := hParts D D' hD hD' hB h₀ hg hSa hSs hR
  let Q := outerWord U₀ Ug Sa Ss R
  obtain ⟨H', hH', hHard, hFill⟩ := sharp_shift_shell_regular Z Q hOuter
  let Hinner := c.length*(6/(2 : ℝ)^Z.window.d)
  let M := max H' Hinner
  have hHM : H ≤ M := ((le_max_left H (1 : ℝ)).trans hH').trans (le_max_left ..)
  have hH'M : H' ≤ M := le_max_left _ _
  have hInner (t : Bool) : ShiftTagged c M (fun _ _ => if t then Z.inner.map else Z.inner.map.symm) :=
    ShiftMarkedStep.threshold
      (ShiftOuterHardPropagation.marked (shift_patch_inner_hard Z) (sharp_patch_inner Z) t)
      (le_max_right H' Hinner)
  have hNear₀ (t : Bool) : ShiftTagged c M (fun _ _ => if t then U₀.map else U₀.map.symm) :=
    ShiftMarkedStep.threshold (h₀Hard.marked (hSubtract Y S.design.g D false s h₀ hB) t) hHM
  have hNearg (t : Bool) : ShiftTagged c M (fun _ _ => if t then Ug.map else Ug.map.symm) :=
    ShiftMarkedStep.threshold (hgHard.marked (hSubtract Y S.design.g D true s hg hB) t) hHM
  have hSpecies (t : Bool) : ShiftTagged c M (fun _ _ => if t then R.map else R.map.symm) :=
    ShiftMarkedStep.threshold (hRHard.marked (sharp_patch_species c S.design.g D' ha hB hR) t) hHM
  have hCarrier (t : Bool) : ShiftTagged c M
      (fun _ _ => if t then Sa.map.trans Ss.map else (Sa.map.trans Ss.map).symm) :=
    shift_patch_carrier S.fit.region hSa hSs t
  have hMarked (t : Bool) : ShiftTagged c M
      (fun _ _ => if t then (Z.regular Q).map else (Z.regular Q).map.symm) := by
    cases t
    · exact ShiftMarkedStep.trans
        (ShiftMarkedStep.trans
          (ShiftMarkedStep.trans (ShiftMarkedStep.trans (hSpecies true) (hCarrier true)) (hNearg false))
          (hNear₀ true))
        (hInner false)
    · exact ShiftMarkedStep.trans
        (ShiftMarkedStep.trans
          (ShiftMarkedStep.trans (ShiftMarkedStep.trans (hInner true) (hNear₀ false)) (hNearg true))
          (hCarrier false))
        (hSpecies false)
  exact ⟨hOuter, fun t => ⟨M, ShiftNormalStep.regular (hHard.threshold hH'M)
    (hFill.threshold hH'M) t, hMarked t⟩⟩

end QG.Scalar.Dynamics.Radiation
