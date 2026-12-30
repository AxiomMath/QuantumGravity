import QG.Scalar.Laboratory.Resets.CylinderEnergy
import QG.Scalar.Laboratory.Resets.CylinderNumberLimit

/-! Uniform physical free-energy form bounds for the strong reset gauge
follow from a uniform bound on the full finite-prefix Gram contractions. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral
open private resetGaussianCoeff resetGaussianCoeff_symm from QG.Scalar.Laboratory.Resets.FiniteResetPhase
open private cylinder_congr from QG.Scalar.Laboratory.Resets.CylinderNumberLimit

private theorem form_diag_eq_real {H : Hilbert} {E : Spectrum H} {v : H.E} {z : ℂ}
    (h : E.form v v z) : (z.re : ℂ) = z := by
  obtain ⟨u, w, hu, hw, hp⟩ := h
  rw [graphUnique hw hu] at hp
  have hreal : ((‖u‖ ^ 2 : ℝ) : ℂ) = z := by
    calc
      _ = ⟪u, u⟫_ℂ := ((inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm).symm
      _ = z := hp
  rw [← hreal, Complex.ofReal_re]

/-- A uniform weighted bound for the finite phase prefixes estimates the
physical energy form of the reached reset gauge on the vacuum. -/
theorem resetGauge_energy_form_bound {c : Constants} (A : Shear c) (b : WhiteBasis) (m : ℕ)
    {H : Hilbert} (S : Sectors H) {hbar : ℝ} (hh : 0 ≤ hbar) (t : ℝ)
    (he : ∀ (n : ℕ) (i : Fin n), MemLp (energyMode b hbar i) 2 (Removal.dm 1))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ,
      (∑ i : Fin n, ∑ j : Fin n, cylinderEnergyGram b hbar i j *
        ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n,
          resetGaussianCoeff A b m i.val a.val d.val *
            resetGaussianCoeff A b m j.val a.val d.val : ℝ) : ℂ)).re ≤ C) :
    let v := resetGauge A b m S (finiteResetCubic_convergence A b m) t S.vac
    ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ C ∧ (S.fock hbar).energy.form v v (Q : ℂ) := by
  let B (n : ℕ) (i j k : Fin n) := resetGaussianCoeff A b m i.val j.val k.val
  let E (n : ℕ) : ℂ := ∑ i : Fin n, ∑ j : Fin n, cylinderEnergyGram b hbar i j *
    ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n, B n i a d * B n j a d : ℝ) : ℂ)
  let v (n : ℕ) := S.cylinder b (finiteResetCubic_measurable A b (n := n) m) t S.vac
  have hnorm (n : ℕ) : (S.fock hbar).energy.form (v n) (v n) (E n) := by
    have hB := resetGaussianCoeff_symm A b m
    have hsymm : CubicSymmetric (B n) := ⟨fun i j k => hB.1 i.val j.val k.val,
      fun i j k => hB.2 i.val j.val k.val⟩
    have hwick : finiteResetCubic A b (n := n) m = wickCubic (B n) :=
      funext (finiteResetCubic_eq_wick A b m)
    have hv : v n = S.cylinder b (wickCubic_measurable (B n)) t S.vac :=
      congrArg (fun U : Unitary H H => U S.vac)
        (cylinder_congr S b (finiteResetCubic_measurable A b (n := n) m)
          (wickCubic_measurable (B n)) hwick t)
    rw [hv]
    exact fockCubicPhase_energy_form S b hh (he n) (B n) hsymm t
  have hn (n : ℕ) : (S.fock hbar).energy.form (v n) (v n) ((E n).re : ℂ) := by
    rw [form_diag_eq_real (hnorm n)]
    exact hnorm n
  exact firstNumberForm_le_of_tendsto hC
    (resetGauge_tendsto A b m S (finiteResetCubic_convergence A b m) t S.vac)
    hn hb

end QG.Scalar.Laboratory
