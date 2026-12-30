import QG.Scalar.Laboratory.Resets.CylinderNumberTransport
import QG.Scalar.Laboratory.Resets.FiniteResetPhase
import QG.Spectral.Cuts

/-! Closed first-number form sublevels and the actual projected cubic gauge. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open ScalarModel Boson Recognition Spectral

open private resetGaussianCoeff resetGaussianCoeff_symm from QG.Scalar.Laboratory.Resets.FiniteResetPhase
open private cubicSum cubicSum_eq from QG.Scalar.Laboratory.Resets.CubicGaussianExhaustion

variable {H : Hilbert}

private theorem firstNumberForm_root_bound {N : Spectrum H} {v : H.E} {E C : ℝ}
    (hC : 0 ≤ C) (hE : E ≤ C) (hf : N.form v v (E : ℂ)) :
    ∃ y, Graph N.root v y ∧ ‖y‖ ≤ Real.sqrt C := by
  obtain ⟨y, z, hy, hz, hp⟩ := hf
  have he : ‖y‖ ^ 2 = E := by
    have hinner : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm
    rw [graphUnique hz hy, hinner] at hp
    exact Complex.ofReal_injective hp
  refine ⟨y, hy, (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_⟩
  rw [he, Real.sq_sqrt hC]
  exact hE

/-- The first spectral form retains its uniform bound under a strong Hilbert-space limit. -/
theorem firstNumberForm_le_of_tendsto {N : Spectrum H} {v : ℕ → H.E} {w : H.E}
    {E : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hl : Tendsto v atTop (𝓝 w))
    (hf : ∀ n, N.form (v n) (v n) (E n : ℂ)) (hb : ∀ n, E n ≤ C) :
    ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ C ∧ N.form w w (Q : ℂ) := by
  have hcut (k : ℕ) (j : ℕ) : ‖N.bounded (cut rad k) (v j)‖ ≤ Real.sqrt C :=
    (sharpCutBound N radMeas (v j) (Real.sqrt C)).mp
      (firstNumberForm_root_bound hC (hb j) (hf j)) k
  have hlim (k : ℕ) : ‖N.bounded (cut rad k) w‖ ≤ Real.sqrt C :=
    le_of_tendsto ((((N.bounded (cut rad k)).continuous.tendsto w).comp hl).norm)
      (Eventually.of_forall (hcut k))
  obtain ⟨z, hz, hn⟩ := (sharpCutBound N radMeas w (Real.sqrt C)).mpr hlim
  refine ⟨‖z‖ ^ 2, sq_nonneg _, ?_, ⟨z, z, hz, hz, ?_⟩⟩
  · rw [← Real.sq_sqrt hC]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  · exact (inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm

private theorem cylinder_congr (S : Sectors H) (b : WhiteBasis) {n : ℕ}
    {p q : (Fin n → ℝ) → ℝ} (hp : Measurable p) (hq : Measurable q) (he : p = q) (t : ℝ) :
    S.cylinder b hp t = S.cylinder b hq t := by
  subst q
  rfl

variable {c : Constants} (A : Shear c) (b : WhiteBasis) (m : ℕ)

private theorem physicalPrefix_mass_le (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, resetGaussianCoeff A b m i.val j.val k.val ^ 2) ≤
      3 * (m : ℝ) * (contractionCost A.C / 2 ^ A.cut.first) := by
  let F : ℕ × ℕ × ℕ → ℝ := fun i => finiteResetCubicEntry A b m i ^ 2
  change cubicSum F n ≤ _
  rw [cubicSum_eq]
  exact ((finiteResetCubic_square A b m).1.sum_le_tsum _
    (fun u _ => sq_nonneg (finiteResetCubicEntry A b m u))).trans
      (finiteResetCubic_square A b m).2

/-- The actual strong reset gauge sends the Fock vacuum to the first-number
form domain, with the bound from the projected cubic coefficient mass. -/
theorem resetGauge_number_form_bound (S : Sectors H) (hbar t : ℝ) :
    let v := resetGauge A b m S (finiteResetCubic_convergence A b m) t S.vac
    ∃ Q : ℝ, 0 ≤ Q ∧
      Q ≤ 54 * t ^ 2 * (m : ℝ) * (contractionCost A.C / 2 ^ A.cut.first) ∧
      (S.fock hbar).number.form v v (Q : ℂ) := by
  let C := 3 * (m : ℝ) * (contractionCost A.C / 2 ^ A.cut.first)
  have hC : 0 ≤ C := (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg (resetGaussianCoeff A b m (i : Fin 1).val
      (j : Fin 1).val (k : Fin 1).val)).trans (physicalPrefix_mass_le A b m 1)
  let B (n : ℕ) (i j k : Fin n) := resetGaussianCoeff A b m i.val j.val k.val
  let E (n : ℕ) := 18 * t ^ 2 * ∑ i, ∑ j, ∑ k, B n i j k ^ 2
  let v (n : ℕ) := S.cylinder b (finiteResetCubic_measurable A b (n := n) m) t S.vac
  have hnorm (n : ℕ) : (S.fock hbar).number.form (v n) (v n) (E n : ℂ) := by
    have hB := resetGaussianCoeff_symm A b m
    have hb : CubicSymmetric (B n) := ⟨fun i j k => hB.1 i.val j.val k.val,
      fun i j k => hB.2 i.val j.val k.val⟩
    have he : finiteResetCubic A b (n := n) m = wickCubic (B n) := funext (finiteResetCubic_eq_wick A b m)
    have hv : v n = S.cylinder b (wickCubic_measurable (B n)) t S.vac :=
      congrArg (fun U : Unitary H H => U S.vac)
        (cylinder_congr S b (finiteResetCubic_measurable A b (n := n) m)
          (wickCubic_measurable (B n)) he t)
    rw [hv]
    exact fockCubicPhase_number_form S b hbar (B n) hb t
  have hb (n : ℕ) : E n ≤ 18 * t ^ 2 * C :=
    mul_le_mul_of_nonneg_left (physicalPrefix_mass_le A b m n) (by positivity)
  have hlim := resetGauge_tendsto A b m S (finiteResetCubic_convergence A b m) t S.vac
  obtain ⟨Q, hQ, hQ', hform⟩ := firstNumberForm_le_of_tendsto
    (mul_nonneg (show 0 ≤ 18 * t ^ 2 by positivity) hC) hlim hnorm hb
  refine ⟨Q, hQ, hQ'.trans_eq ?_, hform⟩
  unfold C
  ring

end QG.Scalar.Laboratory
