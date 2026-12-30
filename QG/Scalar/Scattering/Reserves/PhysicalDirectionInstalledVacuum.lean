import QG.Scalar.Scattering.Reserves.FittedReserveClassFields

/-! The installed trial and free fitted count cuts kill the physical vacuum. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open RadialDelay CellReserve UpperClock
open QG.Scalar.Integration (upperCountClass free_fittedCell_eq)
open private active_kills_vacuum from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
open private fittedCellEvent fittedCellEvent_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreReserve

private theorem freeFittedCell_kills_vacuum {c : Constants} (x : Realized c) (M : UpperMesh) (j : ℕ) :
    cellProjection x M j * x.F.number.P {(0 : ℝ)} = 0 := by
  rw [← free_fittedCell_eq x M j]
  let D := fittedCellEvent c M j
  let N := x.F.number.P {(0 : ℝ)}
  have hD := fittedCellEvent_measurable c M j
  have hEdge : 0 < M.edge j := by
    have h := M.ordered.monotone (Nat.zero_le j)
    rw [M.first] at h
    exact M.low.trans_le h
  apply ContinuousLinearMap.ext
  intro v
  change x.F.charge.P D (N v) = 0
  apply wave_extensionality x.F
  intro n
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hzero : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul, S] using S.wave_smul n 0 (0 : x.H.E)
  filter_upwards [x.F.particles D hD n (N v),
    x.F.count {(0 : ℝ)} (measurableSet_singleton _) n v, hzero] with k hCharge hCount hZero
  rw [hCharge, hCount, hZero]
  by_cases hn : n = 0
  · subst n
    have hk : freeTotal c.hbar k ∉ D := by
      change ¬ (max (freeTotal c.hbar k).1 ‖(freeTotal c.hbar k).2‖ / c.mass ∈ M.cell j)
      intro h
      exact hEdge.not_ge (by simpa [freeTotal] using h.1)
    simp only [ite_eq_right hk, Pi.zero_apply]
  · have hk : (n : ℝ) ∉ ({0} : Set ℝ) := by
      intro h
      apply hn
      exact_mod_cast (show (n : ℝ) = 0 from h)
    simp only [hk, ite_false, ite_self, Pi.zero_apply]

/-- The exterior agreement determines the installed cell on the vacuum.
Every free upper cell has positive lower edge, so both fitted count cuts
annihilate the number-zero spectral projection on the right. -/
theorem fittedCountCuts_kill_vacuum
    {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (J : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (j : ℕ) (m : Option ℕ) :
    let N := x.F.number.P {(0 : ℝ)}
    let T := fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell J M j
    let U := fittedProjection d V A * upperCountClass x V.blocks j m * cellProjection x M j
    T * N = 0 ∧ U * N = 0 := by
  let N := x.F.number.P {(0 : ℝ)}
  have hQN : (1 - A.active) * N = N := by
    rw [sub_mul, one_mul, active_kills_vacuum x A, sub_zero]
  have hCell : fittedCell J M j * N = fittedCell x.F.charge M j * N := by
    change J.P (fittedCellEvent c M j) * N = x.F.charge.P (fittedCellEvent c M j) * N
    have he := congrArg (· * N) (hOutside _ (fittedCellEvent_measurable c M j))
    simpa only [mul_assoc, hQN] using he
  dsimp only
  rw [mul_assoc _ _ N, hCell, free_fittedCell_eq x M j, freeFittedCell_kills_vacuum x M j, mul_zero,
    mul_assoc _ _ N, freeFittedCell_kills_vacuum x M j, mul_zero]
  exact ⟨rfl, rfl⟩

end QG.Scalar.Scattering
