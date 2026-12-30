import QG.Scalar.Measurements.Stations.Cells.StationCellPhysicalSource
import QG.Scalar.Measurements.Stations.Cells.StationCellSlice

/-! Simultaneous strong time jets of the radial source path. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationCellSourcePath {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {b : ℝ} {d : ℕ}
    (hz : ∀ j < d, ∀ x, iteratedDeriv j (fun t => g (t,x)) b = 0) :
    ∃ U : ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ), ∀ j < d,
      Continuous (U j) ∧ HasCompactSupport (U j) ∧ MemLp (U j) 2 volume ∧
      (∀ s, ⇑(U j s) =ᵐ[volume] fun x =>
        if s+x < b then iteratedDeriv j (fun t => g (t,x)) (s+x) else 0) ∧
      (∀ s, (∀ x, (s+x,x) ∉ tsupport g) → U j s = 0) ∧
      (j+1 < d → ∀ t, HasDerivAt (U j) (U (j+1) t) t) := by
  let G (j : ℕ) (z : ℝ × ℝ) := iteratedDeriv j (fun t => stationCellPhysicalSource b g (t,z.2)) z.1
  have hJet := stationCellPhysicalSource_jet hg hc hz
  have hSlices (j : Fin d) :=
    stationCellSlice (hJet j j.isLt).2.1 (hJet j j.isLt).2.2.2.1
  choose P hP using hSlices
  let U (j : ℕ) : ℝ → Lp ℝ 2 (volume : Measure ℝ) :=
    if hj : j < d then P ⟨j,hj⟩ else 0
  have hU (j : ℕ) (hj : j < d) : U j = P ⟨j,hj⟩ := dite_eq_left hj
  refine ⟨U, fun j hj => ?_⟩
  rw [hU j hj]
  obtain ⟨hCont, hCompact, hRepresentative, hDerivative⟩ := hP ⟨j,hj⟩
  obtain ⟨hFormula, _, hSupport, _, _, hPointwise⟩ := hJet j hj
  refine ⟨hCont, hCompact, hCont.memLp_of_hasCompactSupport hCompact, ?_, ?_, ?_⟩
  · intro s
    exact (hRepresentative s).trans (Eventually.of_forall (hFormula s))
  · intro s hs
    have hZero : (fun x => G j (s,x)) =ᵐ[volume] (fun _ => 0) :=
      Eventually.of_forall fun x => image_eq_zero_of_notMem_tsupport fun hx =>
        hs x (hSupport hx).1
    exact Lp.ext ((hRepresentative s).trans (hZero.trans (Lp.coeFn_zero ℝ 2 volume).symm))
  · intro hNext t
    rw [hU (j+1) hNext]
    obtain ⟨_, hNextCont, _, hNextCompact, _, _⟩ := hJet (j+1) hNext
    have hNextRepresentative := (hP ⟨j+1,hNext⟩).2.2.1
    exact hDerivative (G (j+1)) (P ⟨j+1,hNext⟩)
      hNextCont hNextCompact hNextRepresentative (hPointwise hNext) t


end QG.Scalar.Measurements.Stations
