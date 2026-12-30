import QG.Scalar.Dynamics.Einstein.MarkedWords.InnerCapped
import QG.Scalar.Dynamics.Einstein.MarkedWords.OuterCapped
import QG.Scalar.Dynamics.Einstein.MarkedWords.SpeciesShell
import QG.Scalar.Dynamics.Einstein.MarkedWords.CarrierPrice

/-! The installed regular map of the Newton construction. Both signs
use one pair of position floors chosen before the five outer factors.
The auxiliary map for the two caps omits just the occupied carrier. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest speciesTest)
open QG.Scalar.Integration.RegisteredSplitting (Anchor Slow outerWord Choice OuterBands)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

private theorem capped_newton_pair {c : Constants}
    {Z U V : Unitary completedHilbert completedHilbert}
    (hZ : ∀ s : Bool, CappedMotion c (fun _ => if s then Z else Z.symm))
    (hU : ∀ s : Bool, CappedMotion c (fun _ => if s then U else U.symm))
    (hV : ∀ s : Bool, CappedMotion c (fun _ => if s then V else V.symm)) :
    ∀ s : Bool, let A := (Z.trans U.symm).trans V
      CappedMotion c (fun _ => if s then A else A.symm) := by
  intro s A
  have rev : A.symm = (V.symm.trans U).trans Z.symm := LinearIsometryEquiv.ext fun _ => rfl
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, rev]
    exact ((hV false).trans (hU true)).trans (hZ false)
  · exact ((hZ true).trans (hU false)).trans (hV true)

set_option backward.isDefEq.respectTransparency false in
theorem priced_regular_newton (c : Constants) :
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
      RegisteredSpeciesBlocks.Installed (RegisteredTensor.transfer ha)
        c s stage ha (speciesTest c S.design.g D') B first R.map →
      OuterBands c B 3 R.map →
      ShiftOuterPropagation c H (outerWord U₀ Ug Sa Ss R).map ∧
      ∀ (rows : ShiftRows c), rows.Enclosed → ∀ sign : Bool,
        let U := (Z.regular (outerWord U₀ Ug Sa Ss R)).map
        rows.PricedBlock (fun _ => if sign then U else U.symm) := by
  filter_upwards [sharp_shift_patch_regular_newton c, newton_capped_motion c]
    with visible shell caps
  intro A S N j₀ η δ a cube Z Y hW scale ha W stage Ec
  obtain ⟨species,hSpecies⟩ := sharp_shift_shell_species_newton c S.design.g
  filter_upwards [shell S Y hW ha] with first hFirst
  intro original originalSpecies
  obtain ⟨floor,floorSpecies,hFloor,hFloorSpecies,H,hH,hParts⟩ :=
    hFirst original (fun i => max (originalSpecies i) (species i))
  refine ⟨floor,floorSpecies,hFloor,fun i => (le_max_left ..).trans (hFloorSpecies i),H,hH,?_⟩
  intro D D' hD hD' s B hB U₀ Ug Sa Ss R T₀ Tg F K G h₀ hg hSa hSs hR hBands
  obtain ⟨outer,motion⟩ := hParts D D' hD hD' hB h₀ hg hSa hSs hR
  have hSpec : species ≤ D' :=
    fun i => (le_max_right ..).trans ((hFloorSpecies i).trans (hD' i))
  have hard : ShiftOuterHardPropagation c
      (max (c.length*(6*scale)) ((r first)^(-(1/2) : ℝ))) R.map :=
    hSpecies D' hSpec ha hB hR
  let innerPair := (Z.inner.map.trans U₀.map.symm).trans Ug.map
  have hPrefix := capped_newton_pair (Z := Z.inner.map) (U := U₀.map) (V := Ug.map)
    (inner_capped_motion Z) (caps Y S.design.g D false hB h₀)
    (caps Y S.design.g D true hB hg)
  have hWord : (Z.regular (outerWord U₀ Ug Sa Ss R)).map =
      (innerPair.trans (Sa.map.trans Ss.map).symm).trans R.map.symm :=
    LinearIsometryEquiv.ext fun _ => rfl
  rw [hWord] at motion
  refine ⟨outer,fun rows hr sign => ?_⟩
  rw [hWord]
  exact hr.carrier_price (A := innerPair) (C := Sa.map.trans Ss.map) (Y := R.map)
    (carrier_comparison S.fit.region hSa hSs)
    (species_shell_motion hR hB hard true) motion hPrefix
    (conversion_capped_motion hR hB hBands) sign

end QG.Scalar.Dynamics.Radiation
