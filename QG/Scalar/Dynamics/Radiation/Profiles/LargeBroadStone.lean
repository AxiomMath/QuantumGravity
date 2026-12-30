import QG.Scalar.Fields.Newton.Cubic.NewtonCubicNormal
import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadScaleCore

/-! The ordinary velocity Stone operator on the rescaled free-energy core. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A velocity with all label weights acts on the common free-energy core.
The half-order incident price at each output order gives the square-root
scale factor after dilation. -/
theorem broad_velocity_stone (c : Constants) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ {g : Amp}, Amplitude g → (∀ k, Amplitude (weightAmp (labelWeight k) g)) →
        let E := (completedSectors.fock c.hbar).energy
        ∃ (G : Spectrum completedHilbert) (T : Module.End ℂ (movingEnergyCore E)),
          Stone G (fun t => completedSectors.displacement (t • g)) ∧
          (∀ v, Graph G.operator v.val (T v).val) ∧
          ∀ {L R : ℝ}, 1 ≤ L → ∀ hR : 1 ≤ R, ∀ m,
            movingCoreBound ((broadCoreScale c hR).conj (newtonCubicLine c L T)) m (m+2)
              (K m*normAmp (weightAmp (labelWeight m) g)/L * R^(1/2 : ℝ)) := by
  choose A hA hLift using fun m : ℕ => response_ordinary_half_energy_lift (c := c) completedSectors m
  refine ⟨fun m => c.hbar * 2^(m+1) * A m,
    fun m => mul_nonneg (mul_nonneg c.quantum.le (by positivity)) (hA m).le, ?_⟩
  intro g hg hw E
  obtain ⟨G, hG⟩ := stone_exists _ (ordinary_line completedSectors hg) (ordinary_continuous completedSectors hg)
  let cost (m : ℕ) := A m * normAmp (weightAmp (labelWeight m) g)
  have hCost (m : ℕ) : 0 ≤ cost m := mul_nonneg (hA m).le (Real.sqrt_nonneg _)
  have hE : E.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
  have hCore (m : ℕ) (v : movingEnergyCore E) :
      ∃ y, Graph G.operator v.val y ∧
        E.graphBound m y (cost m * ‖movingCorePower E (m+2) v‖) := by
    have hOrder : (m : ℝ)+1/2 ≤ ((m+2 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith
    obtain ⟨z, hz, hzNorm⟩ := powerMono hE hOrder (movingCorePower_graph E (m+2) v)
    obtain ⟨y, hy, u, hu, huNorm⟩ := hLift m m (Nat.cast_nonneg m) le_rfl hg (hw m) hG hz
    exact ⟨y, hy, u, hu, huNorm.trans (mul_le_mul_of_nonneg_left hzNorm (hCost m))⟩
  obtain ⟨T, hT, _⟩ := movingCore_lift G.operator 2 cost hCore
  refine ⟨G, T, hG, hT, ?_⟩
  intro L R hL hR m
  have hScaled := broad_scaled_bound c hR (show (1/2 : ℝ) ∈ Icc 0 2 by norm_num)
    (hCost m) m T (by
      intro i hi v z hz
      obtain ⟨y, hy, u, hu, huNorm⟩ := hLift m i (Nat.cast_nonneg i) (Nat.cast_le.mpr hi)
        hg (hw m) hG hz
      rw [graphUnique hy (hT v)] at hu
      rw [graphUnique (movingCorePower_graph E i (T v)) hu]
      exact huNorm)
  unfold newtonCubicLine
  rw [map_smul]
  convert movingCoreBound_smul ((-c.hbar/L : ℝ) : ℂ) hScaled using 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos c.quantum,
    abs_of_pos (zero_lt_one.trans_le hL)]
  dsimp only [cost]
  ring

end QG.Scalar.Dynamics.Radiation
