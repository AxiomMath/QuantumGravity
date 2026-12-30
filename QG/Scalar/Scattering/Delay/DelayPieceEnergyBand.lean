import QG.Scalar.Scattering.Delay.DelayPieceProjection
import QG.Scalar.Scattering.Delay.DelayGraphLimits

/-! The exact physical energy interval of each logarithmic piece. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay
variable {c : Constants}

/-- The lower endpoint of the physical energy in a logarithmic piece. -/
def delayPieceEnergyFloor (c : Constants) (W : Windows) (n : ℕ) (a : ℤ) : ℝ :=
  c.mass * Real.sqrt ((n : ℝ) *
    Real.exp (((a : ℝ) + n * Real.sqrt 2) * (2 * Real.log (1 + W.δ))))

theorem delayPieceEnergyFloor_pos (c : Constants) (W : Windows) {n : ℕ} (hn : 0 < n)
    (a : ℤ) : 0 < delayPieceEnergyFloor c W n a :=
  mul_pos (delayMass_pos c) (Real.sqrt_pos_of_pos (mul_pos (by exact_mod_cast hn) (Real.exp_pos _)))

/-- The ratio of the two endpoints is exactly the prescribed mesh ratio. -/
theorem delayPieceEnergyCap_eq_ratio (c : Constants) (W : Windows) (n : ℕ) (a : ℤ) :
    delayPieceEnergyCap c W n a = (1 + W.δ) * delayPieceEnergyFloor c W n a := by
  have hδ : 0 < 1 + W.δ := by linarith [W.ratio.1]
  have he : ((a : ℝ) + 1 + n * Real.sqrt 2) * (2 * Real.log (1 + W.δ)) =
      ((a : ℝ) + n * Real.sqrt 2) * (2 * Real.log (1 + W.δ)) + 2 * Real.log (1 + W.δ) := by ring
  have hsq : Real.exp (2 * Real.log (1 + W.δ)) = (1 + W.δ)^2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hδ, pow_two]
  rw [delayPieceEnergyCap, delayPieceEnergyFloor, he, Real.exp_add, hsq,
    ← mul_assoc, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le),
    Real.sqrt_sq hδ.le]
  ring

theorem delayPieceEnergyFloor_le {c : Constants} {W : Windows} {n : ℕ} {a : ℤ}
    {k : Shell n} (hk : k ∈ pieceSet c W n a) :
    delayPieceEnergyFloor c W n a ≤ (freeTotal c.hbar k).1 := by
  have hn : 5 ≤ n := hk.1.1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hE : 0 < energy c k := W.positive.trans_le hk.1.2.1
  have hδ : 0 < 2 * Real.log (1 + W.δ) :=
    mul_pos (by norm_num) (Real.log_pos (by linarith [W.ratio.1]))
  have hl : (a : ℝ) ≤ Real.log ((energy c k)^2 / n) / (2 * Real.log (1 + W.δ)) -
      n * Real.sqrt 2 := hk.2.1
  have hlog := (le_div_iff₀ hδ).mp (le_sub_iff_add_le.mp hl)
  have hsq := (le_div_iff₀ hn0).mp
    ((Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (div_pos (sq_pos_of_pos hE) hn0)))
  have hroot : Real.sqrt ((n : ℝ) *
      Real.exp (((a : ℝ) + n * Real.sqrt 2) * (2 * Real.log (1 + W.δ)))) ≤ energy c k := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hE.le, by simpa only [mul_comm (Real.exp _) (n : ℝ)] using hsq⟩
  rw [delayPieceEnergyFloor, mul_comm]
  exact (le_div_iff₀ (delayMass_pos c)).mp hroot

/-- The momentum-piece projection is supported in the closed physical
spectral interval between its actual mesh endpoints. -/
theorem delayPna_energyBand (x : Realized c) {M : UpperMesh} (d : Design c M)
    (n : ℕ) (a : ℤ) (v : x.H.E) :
    x.F.energy.P
      (Icc (delayPieceEnergyFloor c d.windows n a) (delayPieceEnergyCap c d.windows n a))
      (Pna x d n a v) = Pna x d n a v := by
  let S := Icc (delayPieceEnergyFloor c d.windows n a) (delayPieceEnergyCap c d.windows n a)
  have hS : MeasurableSet S := measurableSet_Icc
  change x.F.energy.P S (Pna x d n a v) = Pna x d n a v
  refine ext_inner_left ℂ fun u => ?_
  have hAdj : (x.F.energy.P S).adjoint = x.F.energy.P S := x.F.energy.symm S hS
  rw [← ContinuousLinearMap.adjoint_inner_left, hAdj, delayPna_inner, delayPna_inner]
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  filter_upwards [fock_energy_bounded_wave x.F (indBB hS) n u] with k hu
  rw [boundedInd x.F.energy hS] at hu
  rw [hu, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k ∈ pieceSet c d.windows n a
  · have he : (freeTotal c.hbar k).1 ∈ S := ⟨delayPieceEnergyFloor_le hk, delayPieceEnergy_le hk⟩
    simp [ind, hk, he]
  · simp [ind, hk]

end QG.Scalar.Scattering
