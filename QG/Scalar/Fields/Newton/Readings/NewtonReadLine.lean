import QG.Scalar.Fields.Newton.Readings.NewtonReadLow
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! Realization of the first reading layer by an ordinary Stone generator. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The direction given by the first derivatives of the reading. -/
def newtonReadDirection {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (u : Fin d → Amp) : Amp :=
  ∑ j, (fderiv ℝ g x (Pi.single j 1)) • u j

private theorem readSum_amplitude {d : ℕ} (I : Finset (Fin d)) (p : Fin d → Amp)
    (hp : ∀ j, Amplitude (p j)) : Amplitude (∑ j ∈ I, p j) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_amplitude
  | insert j J hj ih =>
      rw [Finset.sum_insert hj]
      exact amplitude_add (hp j) ih

theorem newton_read_direction_amplitude {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (u : Fin d → Amp) (hu : ∀ j, Amplitude (u j)) :
    Amplitude (newtonReadDirection g x u) :=
  readSum_amplitude Finset.univ _ (fun j => line_valid (hu j) _)

/-- Any Stone generator of the direction acts by the first reading layer on the common core. -/
theorem newton_read_line {H : Hilbert} {E : Spectrum H} {d : ℕ}
    (S : Sectors H) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (u : Fin d → Amp)
    (B : Fin d → Module.End ℂ (movingEnergyCore E)) (X : Fin d → Spectrum H)
    (hX : ∀ j, Stone (X j) (fun s => S.displacement (s • u j)))
    (hGraph : ∀ j (v : movingEnergyCore E), Graph (X j).operator v.val (B j v).val)
    (hu : ∀ j, Amplitude (u j)) :
    ∀ Y : Spectrum H, Stone Y (fun s => S.displacement (s • newtonReadDirection g x u)) →
      ∀ v : movingEnergyCore E, Graph Y.operator v.val (newtonReadLayer g x B 1 v).val := by
  intro Y hY v
  let c (j : Fin d) : ℝ := fderiv ℝ g x (Pi.single j 1)
  let p (j : Fin d) : Amp := c j • u j
  have hp (j : Fin d) : Amplitude (p j) := line_valid (hu j) (c j)
  have hSum (I : Finset (Fin d)) (Z : Spectrum H)
      (hZ : Stone Z (fun s => S.displacement (s • ∑ j ∈ I, p j))) :
      Graph Z.operator v.val (∑ j ∈ I, c j • (B j v).val) := by
    induction I using Finset.induction_on generalizing Z with
    | empty =>
        simp only [Finset.sum_empty] at hZ ⊢
        exact (hZ.2 _ _).mp (by
          simpa only [smul_zero, S.displacement_zero] using hasDerivAt_const (0 : ℝ) v.val)
    | insert j J hj ih =>
        simp only [Finset.sum_insert hj] at hZ ⊢
        obtain ⟨P, hP⟩ := ordinaryStone_exists S (hp j)
        have hRest := readSum_amplitude J p hp
        obtain ⟨Q, hQ⟩ := ordinaryStone_exists S hRest
        exact ordinary_graph_add S (hp j) hRest hP hQ hZ
          (ordinary_graph_real_smul S (c j) (hX j) hP (hGraph j v)) (ih Q hQ)
  simpa only [newton_read_layer_one, LinearMap.sum_apply, Submodule.coe_sum, LinearMap.smul_apply,
    Submodule.coe_smul, ← Complex.coe_smul, c] using hSum Finset.univ Y hY

end QG.Scalar.Fields
