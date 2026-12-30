import QG.Scalar.Integration.LocalTests.RegisteredWordUltrasoft
import QG.Scalar.Laboratory.Newton.Shear.NewtonGlobalArcs
import QG.Scalar.Dynamics.Einstein.MarkedWords.PhysicalPrice

/-! The physical word, global profiles and regular prices on the same aperture. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Boson Witness Fields Scattering QG.Scalar.Laboratory
open RegisteredNearby RegisteredSplitting
open RegisteredSplitting.ColourSeries (nearBand_measurable speciesBand_measurable)
open Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

/-- One physical shell supplies the compact captures and both distance floors.
The resulting word carries the global profiles, fixation and both shift prices. -/
def ApertureRays (c : Constants) {n : ℕ} (cube : WickVertexCubeFamily n) (visible j₀ : ℕ) : Prop :=
    ∃ shell : ℕ → Op completedHilbert,
      (∀ᶠ k in atTop, SlowPhysical cube c (lateShear c).cut k (shell k)) ∧
    ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {Z : Choice c cube 25 (1/2) j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart (1/2) S.blocks.a)
      {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
      TrialOnsets S.design.windows →
      (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
        (Real.log e)^3 / e ≤ 1) →
    ∀ s : Schedule, ∀ᶠ first : ℕ in atTop,
      (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ S.design.windows.stage (r j)) ∧
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j ∧ w j ≤ (r j ^ 500)⁻¹) ∧
    ∀ modes : ℕ → Set HitLeg, (∀ j, IsCompact (modes j)) →
    ∀ (dim : ℕ → ℕ) (tol : ℕ → ℝ), (∀ j, 0 < tol j) →
    ∃ space species : ℕ → ℝ, (∀ j, r j ^ 1000 ≤ space j ∧ r j ^ 210 ≤ species j) ∧
    ∀ d d' : ℕ → ℝ, space ≤ d → species ≤ d' →
      (∀ j, Captures c (nearBand_measurable c j) (nearTest c S.design.g d j)
        (modes j) (dim j) (r j) (tol j) ∧
        Captures c (speciesBand_measurable c j) (speciesTest c S.design.g d' j)
          (modes j) (dim j) (r j) (tol j) ∧
        NewtonPositionTransfer c j (nearTest c S.design.g d j) (w j)) ∧
    ∃ word : PhysicalWord S Y motion s first d d' shell,
      let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
      let U := (Z.regular Q).map
      Ultrasoft Q ∧
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) ∧
      PowerPlacementFix (base c) S.design.windows Q.map ∧
      (∀ {t : ℝ}, 1 ≤ t → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors t v →
        Q.map v = v) ∧
      (∀ sign : Bool, ShiftShellMotion c (fun _ _ => if sign then U else U.symm)) ∧
      ∀ rows : ShiftRows c, rows.Enclosed →
        ∀ sign : Bool, rows.PricedBlock (fun _ => if sign then U else U.symm)

theorem eventually_aperture_rays (c : Constants) {n : ℕ} (cube : WickVertexCubeFamily n) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop, ApertureRays c cube visible j₀ := by
  obtain ⟨shell, slow, rays⟩ := physical_rays c cube
  filter_upwards [rays, newton_global_arcs c cube, QG.Scalar.Dynamics.Einstein.eventually_priced_physical c]
    with visible positions arcs physicalPrice
  filter_upwards [arcs] with j₀ profiles
  refine ⟨shell, slow, ?_⟩
  intro A S Z Y motion rotation onsets hStart s
  obtain ⟨arcFloor, placeArc⟩ := profiles Y (by norm_num) S.fit.region.a_pos S.design.g s
  filter_upwards [positions S Y rotation s onsets hStart, eventually_ultrasoft S,
    physicalPrice S Y onsets] with first ready soft priceAt
  obtain ⟨starts, _, w, hw, selectWord⟩ := ready
  refine ⟨starts, w, hw, ?_⟩
  intro modes compact dim tol hTol
  obtain ⟨space, species, floors, placeWord⟩ := selectWord modes compact dim tol hTol
  obtain ⟨floor, speciesFloor, hFloor, hSpecies, pricedWord⟩ := priceAt (space ⊔ arcFloor) species
  refine ⟨floor, speciesFloor,
    fun j => ⟨(floors j).1.trans ((le_sup_left (b := arcFloor) j).trans (hFloor j)),
      (floors j).2.trans (hSpecies j)⟩, ?_⟩
  intro d d' hd hd'
  have hSpace : space ⊔ arcFloor ≤ d := hFloor.trans hd
  obtain ⟨captures, ⟨word⟩⟩ := placeWord d d' (le_sup_left.trans hSpace) (hSpecies.trans hd')
  have hArcs : NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
      Y.K (Y.A true) (nearTest c S.design.g d) := placeArc d (le_sup_right.trans hSpace)
  exact ⟨captures, word, soft word, hArcs, pricedWord word hd hd'⟩

end QG.Scalar.Integration.Marked
