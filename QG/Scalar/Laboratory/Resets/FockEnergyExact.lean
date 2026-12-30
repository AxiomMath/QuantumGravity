import QG.Scalar.Laboratory.Resets.FockEnergyRows

/-! The full sum of weighted removal rows gives the diagonal free-energy form. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Removal Recognition Spectral

private theorem fockRoot_norm_sq {H : Hilbert} (S : Sectors H) {hbar : ℝ}
    (hh : 0 ≤ hbar) {v u : H.E} (hu : Graph (S.fock hbar).energy.root v u) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∑' n, ∫⁻ p : Modes 1 × Modes n,
        ENNReal.ofReal (hbar * ‖p.1.1 0‖) *
          ENNReal.ofReal (‖raw (S.wave (1 + n) v) p.1 p.2‖ ^ 2) ∂(dm 1).prod (dm n) := by
  let mass (n : ℕ) := ∫ p : Modes n, ‖S.wave n u p.1 p.2‖ ^ 2 ∂dm n
  have hsum : HasSum mass (‖u‖ ^ 2) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (Complex.hasSum_re (S.inner u u)).congr_fun fun n => sector_integral_sq (S.valid n u)
  have hmass (n : ℕ) : ENNReal.ofReal (mass n) =
      ∫⁻ p : Modes n, (∑ j, ENNReal.ofReal (hbar * ‖p.1 j‖)) *
        ENNReal.ofReal (‖S.wave n v p.1 p.2‖ ^ 2) ∂dm n := by
    unfold mass
    rw [ofReal_integral_eq_lintegral_ofReal
      ((sector_memLp (S.valid n u)).integrable_norm_pow (by decide))
      (ae_of_all _ fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    have h := (S.energy_graph radMeas v u).mp hu n
    have h' : ∀ᵐ p : Modes n ∂dm n, S.wave n u p.1 =
        rad (freeTotal hbar p.1).1 • S.wave n v p.1 := Measure.quasiMeasurePreserving_fst.ae h
    filter_upwards [h'] with p hp
    have henergy : 0 ≤ (freeTotal hbar p.1).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg hh (norm_nonneg _)
    rw [show S.wave n u p.1 p.2 =
      rad (freeTotal hbar p.1).1 * S.wave n v p.1 p.2 from congrFun hp p.2,
      norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), radSq henergy,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hh (norm_nonneg _)), freeTotal_time]
  have hz : ENNReal.ofReal (mass 0) = 0 := by
    rw [hmass]
    simp
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => sq_nonneg _)
    hsum.summable, tsum_eq_zero_add' ENNReal.summable]
  change ENNReal.ofReal (mass 0) + (∑' n, ENNReal.ofReal (mass (n + 1))) = _
  rw [hz, zero_add]
  apply tsum_congr
  intro n
  rw [Nat.add_comm n 1, hmass]
  have hw : Measurable (fun k : Space3 => ENNReal.ofReal (hbar * ‖k‖)) := by fun_prop
  exact weighted_removed_row_lintegral hw (S.valid (1 + n) v)

/-- The finite value of the sum of removed-row squares computes the exact
diagonal energy form on the physical spectrum. -/
theorem fockEnergy_form_of_row_sum {H : Hilbert} (S : Sectors H) {hbar : ℝ}
    (hh : 0 ≤ hbar) (v : H.E) {C : ℝ} (hC : 0 ≤ C)
    (hb : (∑' n, ∫⁻ p : Modes 1 × Modes n, ENNReal.ofReal (hbar * ‖p.1.1 0‖) *
      ENNReal.ofReal (‖raw (S.wave (1 + n) v) p.1 p.2‖ ^ 2) ∂(dm 1).prod (dm n)) =
        ENNReal.ofReal C) :
    (S.fock hbar).energy.form v v (C : ℂ) := by
  obtain ⟨_, _, _, z, _, hz, _⟩ := fockEnergy_form_of_row_bound S hh v hC hb.le
  have he : ‖z‖ ^ 2 = C := by
    have h := fockRoot_norm_sq S hh hz
    rw [hb] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) hC).mp h
  refine ⟨z, z, hz, hz, ?_⟩
  calc
    ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm
    _ = (C : ℂ) := congrArg Complex.ofReal he

end QG.Scalar.Laboratory
