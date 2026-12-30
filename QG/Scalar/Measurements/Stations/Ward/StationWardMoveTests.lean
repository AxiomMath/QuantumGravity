import QG.Scalar.Measurements.Stations.Ward.StationWardSpacetime
import QG.Scalar.Measurements.Stations.Ward.StationWardField
import QG.Scalar.Measurements.Stations.Ward.StationWardMoveList

/-! Annular strip tests from the literal Green master waves. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {u v : QuotientPoint → ℝ}

def StationRankCone.MasterRead (C : StationRankCone D B θ u v H)
    (f : Amp) (Z : ModeIndex → QuotientPoint → ℝ) : Prop :=
  let E := C.P.realize hχ C.hz
  ∃ w : Label, amplitude c.hbar w = f ∧
    ∃ J R A, Green c E.g E.field E.slab J R true ∧ Green c E.g E.field E.slab J A false ∧
      A-R = faceWardVariation E w ∧ ∃ V : SeedMasterMove C.P hχ C.hz (A-R),
        Z = fun j q => V.wave true modes j (D.bondi θ b q)

theorem StationRankCone.strip_of_master (C : StationRankCone D B θ u v H)
    {s l t r d M : ℝ} (U : StationWardStrip s l t r d b)
    (ordinary : ∀ f, Annular f → ∀ Z, C.MasterRead f Z → ∀ J : Finset ModeIndex,
      (∑ j ∈ J, ∫ t in s..l, ∫ x in (0:ℝ)..d,
        (Z j (t,x))^2 + (angularSliceDeriv (Z j) (t,x))^2) ≤ M * normAmp (toEnergy c f)^2)
    (raised : ∀ f, Annular f → ∀ Z, C.MasterRead (toEnergy c f) Z → ∀ J : Finset ModeIndex,
      (∑ j ∈ J, ∫ t in s..l, ∫ x in (0:ℝ)..r, (Z j (t,x))^2) ≤ M * normAmp f ^ 2) :
    C.StripTests s l r d M := by
  intro S P ho f hf
  obtain ⟨_, _, hrd, _, _, hr, hd⟩ := U.geometry
  have hNarrow : l + r ≤ b := by linarith only [hrd, U.cone]
  have read (g : Amp) (hg : Annular g) :
      ∃ (W : Profile) (Y : StationCapField C W) (Z : ModeIndex → QuotientPoint → ℝ),
        C.CutRead g (Y.cut S P) ∧ C.MasterRead g Z ∧
        ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
          (∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 → Y.scalar j q = Z j q) ∧
          (∀ (m : StationPolarIndex) i, Y.polar m q i =
            Z (seedMasterHighPair m.1.property m.2 i) q) := by
    obtain ⟨w, hw, J, R, A, hR, hA, hV, V, hWard⟩ := C.ward g hg
    obtain ⟨Y, hMatch⟩ := C.wardField hR hA V
    let Z := fun j q => V.wave true modes j (D.bondi θ b q)
    exact ⟨_, Y, Z, ⟨w, hw, J, R, A, hR, hA, hV, V, Y, rfl, hWard⟩,
      ⟨w, hw, J, R, A, hR, hA, hV, V, rfl⟩, hMatch⟩
  constructor
  · obtain ⟨W, Y, Z, hCut, hMaster, hMatch⟩ := read f hf
    obtain ⟨J, hTime, _⟩ := Y.wardMoveList Z hMatch S P ho U.start U.window hd U.cone
    exact ⟨W, Y, hCut, hTime.trans_le (ordinary f hf Z hMaster J)⟩
  · obtain ⟨W, Y, Z, hCut, hMaster, hMatch⟩ := read (toEnergy c f) (stationAnnularEnergy c hf)
    obtain ⟨J, _, hValue⟩ := Y.wardMoveList Z hMatch S P ho U.start U.window hr hNarrow
    exact ⟨W, Y, hCut, hValue.trans_le (raised f hf Z hMaster J)⟩

end QG.Scalar.Measurements.Stations
