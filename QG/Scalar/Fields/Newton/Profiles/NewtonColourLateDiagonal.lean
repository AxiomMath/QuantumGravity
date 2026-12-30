import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows
import QG.Scalar.Fields.Newton.Profiles.NewtonColourSpectatorEnergy
import QG.Scalar.Fields.Newton.Profiles.NewtonColourDiagonal
import QG.Scalar.Integration.Operations.DyadicClockMesh

/-! Sufficiently late projected windows diagonalize the selected visible blocks. -/

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℝ → ℕ → Op completedHilbert}

/-- On a fixed middle compression, every sufficiently late shell preserves
all the active visible-energy cuts. -/
theorem NewtonColourWindows.late_diagonal (hU : NewtonColourWindows C R ρ w U)
    (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ) (hFirst : visible + 7 ≤ j)
    (hSelect : ∀ v : completedHilbert.E,
      let z := middle c visible stage j v
      ∑ t ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible t stage z = z)
    {D : ℝ} (hD : 0 ≤ D) :
    let M := middle c visible stage j
    let I := Finset.Icc (j - 7) (j + 4)
    let P (t : ℕ) := outerVisibleCarrierProjection completedSectors c visible t stage
    let S := w.datedShell completedSectors (U D)
    ∀ᶠ i in atTop, M * S i * M = M * (∑ t ∈ I, P t * S i * P t) * M := by
  intro M I P S
  have hGrow : Tendsto (fun i : ℕ => r (w.d + i)) atTop atTop := by
    simpa only [Function.comp_def, Nat.add_comm] using
      radialDyad_tendsto.comp (tendsto_add_atTop_nat w.d)
  filter_upwards [hGrow.eventually_gt_atTop (c.length * 6 * r (j + 4) ^ 4)] with i hi
  let s := r (w.d + i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  have hs : 0 < s := radialDyad_pos (w.d + i)
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
  have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
  have hUpper : c.length * (6 / s) < (r (j + 4) ^ 4)⁻¹ := by
    rw [← mul_div_assoc, inv_eq_one_div,
      div_lt_div_iff₀ hs (pow_pos (radialDyad_pos (j + 4)) 4), one_mul]
    exact hi
  apply newton_colour_diagonal c visible stage j (S i) hFirst hSelect
  intro t ht
  have hPow : r t ^ 4 ≤ r (j + 4) ^ 4 :=
    pow_le_pow_left₀ (radialDyad_pos t).le
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp ht).2) 4
  have hCut : (r (j + 4) ^ 4)⁻¹ ≤ (r t ^ 4)⁻¹ := inv_anti₀ (pow_pos (radialDyad_pos t) 4) hPow
  exact newton_colour_spectator_energy C c R ρ hs hℓ (w.I i) (w.meets i) completedSectors
    (w.cap i) (w.F i) D (w.C₁ / s) (w.C₂ / s ^ 2) (U D i) (hU D hD i)
    (r t ^ 4)⁻¹ (fun _ hk => (mul_le_mul_of_nonneg_left hk.2 hLength).trans_lt
      (hUpper.trans_le hCut)) measurableSet_Ici

end QG.Scalar.Fields
