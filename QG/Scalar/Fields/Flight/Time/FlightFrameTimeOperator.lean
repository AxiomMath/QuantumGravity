import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdered
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLogOp
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedMatrix

/-! Smoothness and compact operator norm bounds for the ordered time inverse. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp
local notation "Mat" => Matrix Component Component ℂ
local notation "Time" => Param × ℝ

theorem flight_frame_time_operator {n : ℕ} {I : Set (Time)} (hI : IsOpen I)
    {p : Time → Function3} (hp : FlightFrameCoefficient I p)
    {P : Fin n → Time → Space3 → Space3 → Mat} {g : Fin n → Param → ℝ → Factor}
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i)) :
    let W := fun t : Time => flightFrameInverse (pilotGrazingLogOp (p t))
      ((pilotGrazingCorrections g t.1).map fun f => f t.2)
    ContDiffOn ℝ ∞ W I ∧ ∀ K : Set (Time), IsCompact K → K ⊆ I →
      ∃ C ≥ (1:ℝ), ∀ t ∈ K, ‖W t‖ ≤ C := by
  intro W
  obtain ⟨L, hL⟩ := flight_frame_diagonal_map
  obtain ⟨u, hu, hRep⟩ := hp.uniform hI
  have hLog : ContDiffOn ℝ ∞ (fun t => pilotGrazingLogOp (p t)) I := by
    refine (L.contDiff.comp_contDiffOn hu).congr ?_
    intro t ht
    symm
    apply (pilotGrazingLogOp_kernel hI hp ht).2
    intro d hd he
    apply hL _ _ hd
    intro j z _
    rw [(hRep t ht).1 z]
    exact he j z
  have hPart (i : Fin n) : ContDiffOn ℝ ∞ (fun t : Time => flightFramePart (g i t.1 t.2)) I := by
    obtain ⟨ι, hι, _, _, _, _, q, _, _, hq, hGiven⟩ := hg i
    have hSum : ContDiffOn ℝ ∞ (fun t => ∑ j, ((q j t).1 + (q j t).2)) I :=
      ContDiffOn.sum (s := Finset.univ) fun j _ => (hq j).fst.add (hq j).snd
    exact (hSum.const_smul (1 / 2 : ℝ)).congr (fun t ht => (hGiven t.1 t.2 ht).2.2.1)
  have hExp : ContDiff ℝ ∞ (NormedSpace.exp : FrameOp → FrameOp) :=
    contDiff_iff_contDiffAt.mpr fun T => (NormedSpace.exp_analytic (𝕂 := ℝ) T).contDiffAt
  have hInverse (l : List (Fin n)) :
      ContDiffOn ℝ ∞ (fun t : Time =>
        flightFrameInverse (pilotGrazingLogOp (p t)) (l.map fun i => g i t.1 t.2)) I := by
    induction l with
    | nil => exact hExp.comp_contDiffOn hLog.neg
    | cons i l ih =>
      simp only [List.map_cons, flightFrameInverse]
      exact ih.clm_comp (hExp.comp_contDiffOn (hPart i).neg)
  have hW : ContDiffOn ℝ ∞ W I := by
    simpa only [W, pilotGrazingCorrections, List.map_map, Function.comp_def] using
      hInverse (List.finRange n).reverse
  refine ⟨hW, ?_⟩
  intro K hK hKI
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := W) (hW.continuousOn.mono hKI)
  exact ⟨max 1 C, le_max_left _ _, fun t ht => (hC t ht).trans (le_max_right _ _)⟩

end QG.Scalar.Fields
