import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadDiagonal
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSpectral
import QG.Scalar.Fields.Transfers.MovingAdditiveGraphPrice

/-! The additive Newton insertion at the two near-dyad radii. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields QG.Spectral

set_option autoImplicit false

/-- At either near-dyad radius the additive insertion costs one free-energy
order with the same price at every output order. -/
theorem broad_profile_additive {H : Hilbert} (S : Sectors H) (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ {s j : ℝ}, l^(98/100 : ℝ) ≤ s → s ≤ l^(102/100 : ℝ) →
      3 ≤ j → j ≤ 1 + Real.log (1 + s) →
      ∀ t, (t = 1 / s ∨ t = j^32 / s) →
      ∀ {B f} (T : NewtonProfileInsertion S c l B t f) (m : ℕ),
        movingCoreBound T.additive m (m+1) (l^(21/1000 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), broad_near_diagonal c] with l hl hDiag
  intro s j hsMin hsMax hj hjMax t ht B f T m
  have hCap : l*t = l / s ∨ l*t = j^32 * l / s := by
    rcases ht with h | h
    · left
      rw [h, ← mul_div_assoc, mul_one]
    · right
      rw [h, ← mul_div_assoc, mul_comm l (j^32)]
  have hPrice : 0 ≤ l^(21/1000 : ℝ) := Real.rpow_nonneg hl _
  have hWeight (k : Space3) :
      |newtonChargeWeight c l B t k| ≤ l^(21/1000 : ℝ) * (c.hbar * ‖k‖) := by
    have hOne : min (frequency c k ^ 2) ((l*t)^2) ≤
        l^(21/1000 : ℝ) * (c.hbar * ‖k‖) := by
      simpa only [freeTotal_time, Fin.sum_univ_one] using
        (hDiag hsMin hsMax hj hjMax (l*t) hCap (fun _ : Fin 1 => k)).2
    unfold newtonChargeWeight
    split
    · rwa [abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    · rw [abs_zero]
      exact mul_nonneg hPrice (mul_nonneg c.quantum.le (norm_nonneg k))
  intro v
  let E := (S.fock c.hbar).energy
  have hv : Graph (E.power ((m : ℝ)+1)) v.1 (movingCorePower E (m+1) v) := by
    simpa only [Nat.cast_add, Nat.cast_one] using movingCorePower_graph E (m+1) v
  obtain ⟨y, hy, z, hz, hNorm⟩ :=
    moving_additive_energy_graph S c.quantum (newtonChargeWeight_measurable c l B t)
      hPrice hWeight m hv
  have hAdd : (T.additive v).1 = y := graphUnique (T.additive_graph v) hy
  have hGraph := movingCorePower_graph E m (T.additive v)
  rw [hAdd] at hGraph
  rw [graphUnique hGraph hz]
  exact hNorm

end QG.Scalar.Dynamics.Radiation
