import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftInstalled
import QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
import QG.Scalar.Scattering.Radial.RadialTranslateComposition

/-! The signed fixed-count rate on the identified shift is uniform
under every lab free conjugation. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical
namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical Recognition

open private lowerClock_free_finiteCount lowerClock_free_boundedEnergy
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private free_cancel from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private fock_graph_bounded from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

variable {c : Constants} {x : Realized c} {B : ℝ}

/-- Both signed registered shift maps, with the prescribed hard-shift
data, have the same low-energy price uniformly in the free time. -/
theorem rareReturn_hardShift_installed_translate {p : Packets x} {A : CollisionData}
    {ϑ : LogMass.Cutoff} {bands : ActiveBands.Data} (R : LowerClock.Data p A ϑ bands B)
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hR : R.shifts = hardShiftData c hB hsmall)
    {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D t : ℝ}, 0 < D → 2*D ≤ c.mass → |t| ≤ 1 →
      ∀ (s : ℝ) {u : x.H.E}, boundedEnergy x D u → finiteCount x N u →
      let d := x.F.free (-s) (R.shift.run t (x.F.free s u)) - u
      ‖d‖ ≤ C * D * (1 + |Real.log (D/c.mass)|) * ‖u‖ ∧
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) d z ∧
        ‖z‖ ≤ D^q * (C * D * (1 + |Real.log (D/c.mass)|) * ‖u‖) := by
  obtain ⟨C,hC,hFlow⟩ := rareReturn_hardShift_flow_homogeneous (x := x) hB hsmall hq N
  refine ⟨C,hC,?_⟩
  intro D t hD hDc ht s u hu hN d
  obtain ⟨hn,z,hz,hzn⟩ := hFlow hD hDc ht
    (lowerClock_free_boundedEnergy s hu) (lowerClock_free_finiteCount s hN)
  have he : x.F.free (-s) (x.F.free s u) = u := by
    simpa only [neg_neg] using free_cancel x (-s) u
  have hd : d = x.F.free (-s)
      ((hardShiftGatedFlow hB hsmall).run t (x.F.free s u) - x.F.free s u) := by
    dsimp only [d]
    rw [map_sub, he, rareReturn_hardShift_flow_eq_of_data R hB hsmall hR]
  rw [hd]
  refine ⟨?_,x.F.free (-s) z,?_,?_⟩
  · simpa only [free_norm] using hn
  · exact fock_graph_bounded x.F (radialFockEnergySymbol_measurable 0 q) (forwardBB c.hbar (-s)) hz
  · simpa only [free_norm] using hzn

end QG.Scalar.Fields
