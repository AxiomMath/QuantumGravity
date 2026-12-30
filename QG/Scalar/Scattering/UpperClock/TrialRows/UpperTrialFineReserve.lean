import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

/-! Exact fine-cell decision on the inactive four-particle occupation. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Boson
open scoped Classical

namespace QG.Scalar.Scattering

open RadialDelay UpperClock
open private active_kills_fourOccupation from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
open private CellReserve.Data.fourClosed from QG.Canonical.CellReserve

variable {c : Constants} {x : Realized c} {M : UpperMesh}
variable {W : Windows} {a : ℝ} {m : ℕ}

/-- A fine joint decision agrees with the free decision on the entire four-particle
occupation once its Borel resolution agrees off the active trial region. The clipping
by the norm of the conserved momentum is exact on the physical free cone. -/
theorem fittedCell_fourOccupation_of_outside (A : CellRegion.Data x W a m)
    (S : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      S.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active)) (j : ℕ) :
    fittedCell S M j * x.F.number.P {(4 : ℝ)} =
      cellProjection x M j * x.F.number.P {(4 : ℝ)} := by
  let D : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  let B : Set Four := Prod.fst ⁻¹' cellEvent c M j
  have hD : MeasurableSet D :=
    ((measurable_fst.max (measurable_snd.norm)).div_const c.mass) measurableSet_Ico
  have hB : MeasurableSet B := measurable_fst (cellEvent_measurable c M j)
  have hN : (1 - A.active) * x.F.number.P {(4 : ℝ)} = x.F.number.P {(4 : ℝ)} := by
    rw [sub_mul, one_mul, active_kills_fourOccupation x A, sub_zero]
  have hFree : x.F.charge.P D = cellProjection x M j := by
    change x.F.charge.P D = x.F.energy.P (cellEvent c M j)
    rw [x.F.totalEnergy _ (cellEvent_measurable c M j)]
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [x.F.particles D hD n v, x.F.particles B hB n v] with k hd hb
    have he : freeTotal c.hbar k ∈ D ↔ freeTotal c.hbar k ∈ B := by
      change (max (freeTotal c.hbar k).1 ‖(freeTotal c.hbar k).2‖) / c.mass ∈ M.cell j ↔
        (freeTotal c.hbar k).1 / c.mass ∈ M.cell j
      rw [max_eq_left (freeTotal_mem_cone c.quantum.le k)]
    rw [hd, hb, if_congr he rfl rfl]
  have hs := congrArg (· * x.F.number.P {(4 : ℝ)}) (hOutside D hD)
  change S.P D * x.F.number.P {(4 : ℝ)} = _
  simpa only [mul_assoc, hN, hFree] using hs

/-- The installed four-particle reserve has the same fine-cell decision on the
trial and free sides, with no hypothesis on the active part of `S`. -/
theorem fittedCell_fourReserve_of_outside {ϑ : LogMass.Cutoff}
    (A : CellRegion.Data x W a m) (V : CellReserve.Data x M ϑ)
    (S : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      S.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active)) (j : ℕ) :
    fittedCell S M j * V.R4 j = V.R4 j := by
  let := (CellReserve.Data.fourClosed V j).completeSpace_coe
  apply ContinuousLinearMap.ext
  intro v
  let u := V.R4 j v
  have hu : u ∈ V.fourSpace j := (V.fourSpace j).starProjection_apply_mem v
  change fittedCell S M j u = u
  rw [CellReserve.Data.fourSpace] at hu
  split at hu
  next hj =>
    have hw := ((V.four j hj).lane.exactRange u).mp hu
    have hCount : x.F.number.P {(4 : ℝ)} u = u := by
      apply wave_extensionality x.F
      intro n
      by_cases hn : n = 4
      · subst n
        filter_upwards [x.F.count {(4 : ℝ)} (measurableSet_singleton _) 4 u] with k hk
        simpa only [Nat.cast_ofNat, mem_singleton_iff, ite_true] using hk
      · filter_upwards [x.F.count {(4 : ℝ)} (measurableSet_singleton _) n u, hw.1 n hn]
          with k hk hz
        have hne : (n : ℝ) ∉ ({4} : Set ℝ) := by
          intro he
          exact hn (by exact_mod_cast (show (n : ℝ) = 4 from he))
        rw [hk, ite_eq_right hne, hz, Pi.zero_apply]
    have he := DFunLike.congr_fun (fittedCell_fourOccupation_of_outside (M := M) A S hOutside j) u
    change fittedCell S M j (x.F.number.P {(4 : ℝ)} u) =
      cellProjection x M j (x.F.number.P {(4 : ℝ)} u) at he
    rw [hCount] at he
    exact he.trans ((V.four j hj).lane.inCell u hu)
  next _ => rw [(Submodule.mem_bot ℂ).mp hu, map_zero]

end QG.Scalar.Scattering
