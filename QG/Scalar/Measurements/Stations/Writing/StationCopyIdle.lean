import QG.Scalar.Measurements.Stations.Writing.StationWeylIdle
import QG.Scalar.BlackHoles.Records.Memory.Triangle

/-! Finite Weyl cost under enlargement with commuting residual displacements. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition

set_option autoImplicit false

theorem stationCopyIdle {H K Y V Z W : Hilbert} {S : Sectors H}
    {J : Split H K Y} {A : Op Y} {C : ℝ} (h : StationWeylCost S J A C)
    (P : Split Y V Z) (Q : Split H W Z)
    (hQ : ∀ {ι : Type} [Fintype ι] (f : ι → Amp) {R : ℝ}, StationWeylTest f R →
      ∃ (g : ι → Amp) (U : ι → Unitary Z Z), StationWeylTest g R ∧
        (∀ i, Commute (unitaryOp (U i)) (P.left.pull A)) ∧
        ∀ i, stationWeyl S Q (f i) =
          unitaryOp (U i) * P.left.pull (stationWeyl S J (g i))) :
    StationWeylCost S Q (P.left.pull A) C := by
  refine ⟨h.1, ?_⟩
  intro ι _ f R hf v
  obtain ⟨g, U, hg, hComm, hW⟩ := hQ f hf
  obtain ⟨_,⟨B⟩⟩ := hasSplit K V
  obtain ⟨T,_,hT,_,_⟩ := Records.reassociateSplit_exists J P B
  let d (i : ι) := P.left.pull (stationWeyl S J (g i)) (P.left.pull A v) -
    P.left.pull A (P.left.pull (stationWeyl S J (g i)) v)
  have hNorm (i : ι) : ‖stationWeyl S Q (f i) (P.left.pull A v) -
      P.left.pull A (stationWeyl S Q (f i) v)‖ = ‖d i‖ := by
    have hAt := DFunLike.congr_fun (hComm i).symm.eq (P.left.pull (stationWeyl S J (g i)) v)
    simp only [mul_apply_eq_comp] at hAt
    simp only [hW i, mul_apply_eq_comp, hAt, ← map_sub]
    exact (U i).norm_map (d i)
  have hTest := (h.idle P T hT).2 g hg v
  have he (i : ι) : stationWeyl S T (g i) = P.left.pull (stationWeyl S J (g i)) := hT _
  simpa only [hNorm, d, he] using hTest

end QG.Scalar.Measurements.Stations
