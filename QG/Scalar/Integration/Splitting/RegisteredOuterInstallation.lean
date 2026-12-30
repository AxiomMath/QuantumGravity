import QG.Scalar.Integration.Splitting.RegisteredOuterWord
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs
import QG.Scalar.Integration.Placement.RegisteredOccupiedFactor
import QG.Scalar.Integration.Splitting.RegisteredSpeciesAction
import QG.Scalar.Integration.Splitting.RegisteredConversionStarts
import QG.Scalar.Scattering.UpperClock.Calibration.PaidTrialMesh

/-! Assembly at the selected trial stages. The same visible start,
energy windows and position tests occur in both colour products.
The conversion is installed on the same corrected slabs. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness ColourSeries
open RegisteredSpeciesCompression RegisteredSpeciesMotion
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

/-- Choose the floor before the two fields and the position operators.
The price and the reference dyads do not depend on the experiment. -/
theorem install_at_windows (c : Constants) (s : Schedule) (W : Windows)
    (hW : TrialOnsets W) (visible j₀ : ℕ) (D : PairDyads) {a : ℝ} (ha : 0 < a)
    (tensor : ∀ (M : RadialMotion) j, TransferMotion M c (D j))
    (K : Bool → ℕ → ℕ → Op completedHilbert) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ i, Hidden c visible (K i) C) :
    let B := c.mass * r visible / 2
    let stage := fun j => W.stage (r j)
    ∀ᶠ first : ℕ in atTop, (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ stage j) ∧
    ∀ (near L : ℕ → Op completedHilbert) (A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert),
      Position c first near →
      (∀ i, Raw c visible first stage (K i) (A₀ i) C) →
      (∀ i, Raw c visible first stage (K i) (Ag i) C) →
      (∀ j, IsSelfAdjoint (L j)) →
      (∀ j ≥ first, ∀ M : RadialMotion, Function.Commute (L j) (M.act (base c))) →
      ∃ (U₀ Ug R : FactorMap (elementaryBoundary c)) (T₀ Tg : Bool → ℕ → Op completedHilbert),
        FromRows c s visible first stage K A₀ near T₀ C B U₀.map ∧
        FromRows c s visible first stage K Ag near Tg C B Ug.map ∧
        RegisteredSpeciesBlocks.Installed D c s stage ha L B first R.map ∧
        OuterBands c B 3 R.map ∧ JointOrders (base c).F R.map := by
  intro B stage
  filter_upwards [registeredConversionStarts c W hW.step visible j₀,
    eventually_ge_atTop (visible+7)] with first hFirst hLate
  refine ⟨fun j hj => ⟨(hFirst j hj).1, (hFirst j hj).2.1⟩, ?_⟩
  intro near L A₀ Ag hN h₀ hg hL hM
  have hp := mul_pos (mass_pos c) (radialDyad_pos visible)
  have hB : B ∈ Ioc 0 (c.mass * r visible) := ⟨half_pos hp, (half_lt_self hp).le⟩
  have hB' : B ∈ Ioo 0 (c.mass * r first / 4) :=
    ⟨hB.1, hB.2.trans_lt (hFirst first le_rfl).2.2.1⟩
  obtain ⟨U₀, Ug, T₀, Tg, hU₀, hUg⟩ :=
    install_raw s hC hK hN h₀ hg hB hLate (fun j hj => (hFirst j hj).2.2.2.2)
  obtain ⟨R, hR, hRB, hRJ⟩ :=
    RegisteredSpeciesBlocks.install_of_pair D c s stage ha L B first hB' hL hM tensor
  exact ⟨U₀, Ug, R, T₀, Tg, hU₀, hUg, hR, hRB, hRJ⟩

variable {c : Constants} {U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)}
    {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert}
    {near : ℕ → Op completedHilbert} {T₀ Tg : Bool → ℕ → Op completedHilbert}
    {C B Ka Ks : ℝ}

/-- Both joint graph orders and both band transfers are on the literal
word with the same two middle differences as the free comparison. -/
theorem outerWord_graphs
    (h₀ : FromRows c s visible first stage K A₀ near T₀ C B U₀.map)
    (hg : FromRows c s visible first stage K Ag near Tg C B Ug.map)
    (hBa : OuterBands c B Ka Sa.map) (hJa : JointOrders (base c).F Sa.map)
    (hBs : OuterBands c B Ks Ss.map) (hJs : JointOrders (base c).F Ss.map)
    (hBR : OuterBands c B 3 R.map) (hJR : JointOrders (base c).F R.map) :
    let Q := outerWord U₀ Ug Sa Ss R
    OuterBands c B (9 * 9 * (Ka * Ks) * 3) Q.map ∧ JointOrders (base c).F Q.map := by
  intro Q
  exact ⟨((h₀.bands.inverse.colours hg.bands).colours
    (hBa.colours hBs).inverse).colours hBR.inverse,
    ((h₀.joint.inverse.compose hg.joint).compose (hJa.compose hJs).inverse).compose hJR.inverse⟩

/-- At a fitted active column the two occupied corrections cancel
exactly. The remaining conversion acts last in direct order. -/
theorem outerWord_active (U₀ Ug R : FactorMap (elementaryBoundary c))
    {v : (elementaryBoundary c).H.E} (ha : Sa.map.symm v = v) (hs : Ss.map.symm v = v) :
    let Q := outerWord U₀ Ug Sa Ss R
    Q.map (U₀.map (Ug.map.symm v)) = R.map.symm v ∧
      Q.map.symm (R.map.symm v) = U₀.map (Ug.map.symm v) := by
  intro Q
  have h : Q.map (U₀.map (Ug.map.symm v)) = R.map.symm v := by
    change R.map.symm (Sa.map.symm (Ss.map.symm
      (Ug.map (U₀.map.symm (U₀.map (Ug.map.symm v)))))) = R.map.symm v
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply, hs, ha]
  exact ⟨h, Q.map.symm_apply_eq.mpr h.symm⟩

end QG.Scalar.Integration.RegisteredSplitting
