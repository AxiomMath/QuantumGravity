import QG.Scalar.Measurements.Stations.Readout.StationRowIdealSelected
import QG.Scalar.Measurements.Stations.Readout.StationReaderTelescope
import QG.Scalar.Measurements.Stations.Recovery.StationDecodedEntry

/-! The common retained row directions of the two ideal reader words. -/

noncomputable section

open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)
open private idealSelected_one from QG.Scalar.Measurements.Stations.Readout.StationRowIdealSelected
open private stationReaderGroups_disjoint from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {L C : ℝ} {A : Slots P k} {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

theorem stationCommonAxes (D : Reader w S A T) (M : Mask) (r : Record)
    (hr : r ∈ T.records) (h : ¬D.vetoed five r)
    {α ι : Type} [Fintype α] [Fintype ι]
    (X : Matrix (AxisIndex α) (AxisIndex ι) ℝ)
    (Z : Matrix (AxisIndex α) (AxisIndex A.layout.Ports) ℝ)
    (v : Matrix (AxisIndex ι) (AxisIndex A.layout.Ports) ℝ)
    (W : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (hX : symplecticAdjoint X * X = 1) (hZ : symplecticAdjoint Z * Z = 1)
    (hXZ : symplecticAdjoint X * Z = 0) (hv : symplecticAdjoint v * v = 1) :
    let l := fun Q => stationEnabledRows D Q r hr
    let P := fun Q => W * stationRowExchangeWord X Z v A.layout.group (l Q)
    ∀ j : A.layout.Ports, A.layout.inMask M j →
      ∃ i, i ∈ l M ∧ i ∈ l five ∧ j ∈ A.layout.group i ∧
        P M * stationRowRestrict Z (fun t : ↥(A.layout.group i) => t.val) =
          P five * stationRowRestrict Z (fun t : ↥(A.layout.group i) => t.val) := by
  intro l P j hj
  have hPass : ¬D.vetoed M r := by
    rintro (hPilot | ⟨i,_,hi⟩)
    · exact h (Or.inl hPilot)
    · exact h (Or.inr ⟨i,Finset.mem_univ _,hi⟩)
  let i : Row := (j.2.1,j.2.2,j.1.1)
  have hiM : i ∈ l M := (stationEnabledRows_of_pass D M r hr hPass i).mpr hj
  have hiFive : i ∈ l five :=
    (stationEnabledRows_of_pass D five r hr h i).mpr (Finset.mem_univ _)
  have hGroup : j ∈ A.layout.group i :=
    (A.layout.mem_group j i).mpr ⟨rfl,rfl,rfl⟩
  have hDisjoint (Q : Mask) : (l Q).Pairwise (fun a b => Disjoint (A.layout.group a) (A.layout.group b)) :=
    (stationEnabledRows_spec D Q r hr).1.imp
      (fun hlt => stationReaderGroups_disjoint A (fun he => hlt.ne (congrArg (D.date r) he)))
  have hWord (Q : Mask) := (stationRowIdealPorts X Z v hX
    (hZ.trans (idealSelected_one _ _)) hXZ (hv.trans (idealSelected_one _ _))
    A.layout.group (l Q) (hDisjoint Q)).1
  refine ⟨i, hiM, hiFive, hGroup, ?_⟩
  apply Matrix.ext
  intro a t
  let p : AxisIndex A.layout.Ports := (t.1.val,t.2)
  have hCol (Q : Mask) (hi : i ∈ l Q) :
      stationRowExchangeWord X Z v A.layout.group (l Q) *ᵥ Z.col p = X *ᵥ v.col p :=
    (hWord Q p ⟨i,hi,t.1.property⟩).1
  change ((W * stationRowExchangeWord X Z v A.layout.group (l M)) *ᵥ Z.col p) a =
    ((W * stationRowExchangeWord X Z v A.layout.group (l five)) *ᵥ Z.col p) a
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCol M hiM, hCol five hiFive]

end QG.Scalar.Measurements.Stations
