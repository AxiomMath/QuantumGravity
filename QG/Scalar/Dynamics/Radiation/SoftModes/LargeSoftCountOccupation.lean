import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighNumber
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix

/-! Inverse occupation from a closed physical energy floor and a one-leg cap. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private markedEnergyOccupation_cut_support from QG.Scalar.Fields.Operators.MarkedNumberSaving
open private energy_bounded_wave from QG.Boson.JointFlight

variable {c : Constants} {x : Realized c}

/-- The closed energy floor forces occupation at least `L^α`, including
at the floor itself. This controls the actual bounded inverse number
multiplier on the full one-leg cap. -/
theorem softCount_inverseNumber (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L α h : ℝ} (hL : 0 < L) (hh : 0 < h) (m : ℕ) {v : x.H.E}
    (hSoft : RareReturnLegCap x h v) (hFloor : x.F.energy.P (Ici (L^α*h)) v = v) :
    ‖closingInverseNumber S c.hbar m v‖ ≤ L^(-α*(m : ℝ)) * ‖v‖ := by
  let A := markedEnergyOccupation c.hbar
  let M := A.spectral S
  let B : Set ℝ := Ici (L^α*h)
  let Q : Set (ℝ × ℝ) := Prod.fst ⁻¹' B
  have hB : MeasurableSet B := measurableSet_Ici
  have hQ : MeasurableSet Q := hB.preimage measurable_fst
  have hFix : M.P Q v = v := by
    apply S.ext
    intro n
    have hw := energy_bounded_wave S (h := c.hbar) (indBB hB) n v
    rw [boundedInd _ hB, ← hF, hFloor] at hw
    filter_upwards [A.spectral_event S Q hQ n v, hw] with k hk he
    rw [hk]
    change (if (freeTotal c.hbar k).1 ∈ B then S.wave n v k else 0) = S.wave n v k
    by_cases hCut : (freeTotal c.hbar k).1 ∈ B
    · rw [ite_eq_left hCut]
    · simpa only [ite_eq_right hCut, ind, indicator_of_notMem hCut, zero_smul] using he.symm
  have hLaw : ∀ᵐ q ∂M.law v, q ∈ Q := by
    conv in M.law v => rw [← hFix, projLaw M hQ]
    exact ae_restrict_mem hQ
  have hWave : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, h < c.hbar * ‖k i‖) →
      S.wave n v k = 0 := by
    unfold RareReturnLegCap at hSoft
    rwa [hF] at hSoft
  let g (q : ℝ × ℝ) := closingInverseNumberSymbol m q.2
  have hMeas : Measurable g := (closingInverseNumberSymbol_borel m).1.comp measurable_snd
  have hg : Graph (M.mult g) v (closingInverseNumber S c.hbar m v) :=
    (A.spectral_graph S hMeas _ _).mpr fun n =>
      (S.number_graph (hbar := c.hbar) (closingInverseNumberSymbol_borel m).1 _ _).mp
        (graphBounded _ (closingInverseNumberSymbol_borel m) _) n
  have hDom : ∀ᵐ q ∂M.law v, ‖g q‖ ≤ L^(-α*(m : ℝ)) * ‖(1 : ℂ)‖ := by
    filter_upwards [hLaw, markedEnergyOccupation_cut_support S c.quantum.le hWave] with
      q hq ⟨_, hn, hEnergy⟩
    have hAtLeast : L^α ≤ q.2 := (mul_le_mul_iff_left₀ hh).mp (show L^α*h ≤ q.2*h by
      simpa only [mul_comm q.2 h] using (show L^α*h ≤ q.1 from hq).trans hEnergy)
    have hBase : 0 < L^α := Real.rpow_pos_of_pos hL _
    have hInv : (1+q.2)⁻¹ ≤ (L^α)⁻¹ := (inv_le_inv₀ (by positivity) hBase).mpr
      (hAtLeast.trans (by linarith))
    dsimp only [g]
    rw [closingInverseNumberSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      abs_of_nonneg hn, norm_one, mul_one, ← inv_pow]
    calc
      _ ≤ ((L^α)⁻¹)^m := pow_le_pow_left₀ (by positivity) hInv m
      _ = _ := by
        rw [← Real.rpow_neg hL.le, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  obtain ⟨z, hz, hNorm⟩ :=
    graphOfDomination hMeas measurable_const (graphOne M v) (Real.rpow_nonneg hL.le _) hDom
  rwa [graphUnique hz hg] at hNorm

end QG.Scalar.Dynamics.Radiation
