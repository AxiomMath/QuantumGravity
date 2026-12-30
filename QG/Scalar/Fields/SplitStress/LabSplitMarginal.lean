import QG.Boson.Removal.Modes
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Integrate a centre profile in one momentum coordinate of a mode marginal. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

set_option autoImplicit false

/-- Integrating the centre factor in a designated slot contributes the
three-dimensional scaling power. The remaining slots contribute the
product of their envelope masses. -/
theorem labSplit_marginal (n : ℕ) {F G : Space3 → ℝ} (hmF : Measurable F) (hmG : Measurable G)
    (hF : Integrable F) (hG : Integrable G) (hF₀ : ∀ k, 0 ≤ F k) (hG₀ : ∀ k, 0 ≤ G k) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin n) (ρ : ℝ), 0 < ρ → ∀ (k : Space3) (forward : Bool),
      let P (a : Modes n) := F (ρ • (if forward then k - ∑ j, a.1 j else (∑ j, a.1 j) - k)) *
        ∏ j ∈ Finset.univ.erase i, G (a.1 j)
      Integrable P (dm n) ∧ (∫ a, P a ∂dm n) ≤ C * ρ^(-3 : ℤ) := by
  cases n with
  | zero =>
    exact ⟨0, le_rfl, fun i => Fin.elim0 i⟩
  | succ n =>
    let V (q : Shell n) := ∏ j, G (q j)
    let S := ∫ s : Spins (n + 1), (1 : ℝ) ∂Measure.count
    let C := (∫ z, F z) * (∫ z, G z)^n * S
    have hC : 0 ≤ C := mul_nonneg
      (mul_nonneg (integral_nonneg hF₀) (pow_nonneg (integral_nonneg hG₀) _))
      (integral_nonneg fun _ => zero_le_one)
    refine ⟨C, hC, ?_⟩
    intro i ρ hρ k forward P
    let E (p : Space3) := F (ρ • p)
    have hE : Integrable E volume := hF.comp_smul hρ.ne'
    have hmE : Measurable E := hmF.comp (measurable_const_smul ρ)
    have hEMass : (∫ p, E p) = ρ^(-3 : ℤ) * ∫ p, F p := by
      change (∫ p, F (ρ • p)) = _
      rw [Measure.integral_comp_smul_of_nonneg volume F ρ (hR := hρ.le),
        show Module.finrank ℝ Space3 = 3 from finrank_euclideanSpace_fin, smul_eq_mul]
      rfl
    have hV : Integrable V volume := Integrable.fin_nat_prod (fun _ : Fin n => hG)
    have hmV : Measurable V := Finset.measurable_fun_prod _ fun j _ => hmG.comp (measurable_pi_apply j)
    have hVMass : (∫ q, V q) = (∫ p, G p)^n := by
      change (∫ q : Shell n, ∏ j, G (q j)) = _
      rw [integral_fintype_prod_volume_eq_pow, Fintype.card_fin]
    let total (p : Space3 × Shell n) := p.1 + ∑ j, p.2 j
    let R (p : Space3 × Shell n) := E (if forward then k - total p else total p - k) * V p.2
    have hmSum : Measurable (fun q : Shell n => ∑ j, q j) :=
      Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j
    have hmTotal : Measurable total := measurable_fst.add (hmSum.comp measurable_snd)
    have hmR : Measurable R := by
      have hArg : Measurable (fun p => if forward then k - total p else total p - k) := by
        cases forward
        · exact hmTotal.sub measurable_const
        · exact measurable_const.sub hmTotal
      exact (hmE.comp hArg).mul (hmV.comp measurable_snd)
    have hR₀ (p : Space3 × Shell n) : 0 ≤ R p :=
      mul_nonneg (hF₀ _) (Finset.prod_nonneg fun j _ => hG₀ (p.2 j))
    have hSlice (q : Shell n) : Integrable (fun p => R (p, q)) volume ∧
        (∫ p, R (p, q)) = (∫ p, E p) * V q := by
      let m := k - ∑ j, q j
      have hArg (p : Space3) :
          (if forward then k - total (p,q) else total (p,q) - k) =
            if forward then m - p else p - m := by
        cases forward <;> dsimp [total, m] <;> abel
      simp_rw [R, hArg]
      rw [integral_mul_const]
      cases forward
      · exact ⟨(hE.comp_sub_right m).mul_const _,
          congrArg (· * V q) (integral_sub_right_eq_self E m)⟩
      · exact ⟨(hE.comp_sub_left m).mul_const _,
          congrArg (· * V q) (integral_sub_left_eq_self E volume m)⟩
    have hR : Integrable R ((volume : Measure Space3).prod (volume : Measure (Shell n))) := by
      refine (integrable_prod_iff' hmR.aestronglyMeasurable).2
        ⟨ae_of_all _ fun q => (hSlice q).1, ?_⟩
      have hNorm (q : Shell n) : (∫ p, ‖R (p,q)‖) = (∫ p, E p) * V q :=
        (integral_congr_ae (ae_of_all _ fun p => Real.norm_of_nonneg (hR₀ (p,q)))).trans (hSlice q).2
      simp_rw [hNorm]
      exact hV.const_mul _
    let Q (p : Shell (n + 1)) := E (if forward then k - ∑ j, p j else (∑ j, p j) - k) *
      ∏ j ∈ Finset.univ.erase i, G (p j)
    let chart := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Space3) i).symm
    have hChart : MeasurePreserving chart ((volume : Measure Space3).prod (volume : Measure (Shell n)))
        (volume : Measure (Shell (n + 1))) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Space3) i).symm _
    have hChartForm : Q ∘ chart = R := by
      have hErase : Finset.univ.erase i = Finset.univ.image i.succAbove := by
        rw [Fin.image_succAbove_univ]
        ext j
        simp
      funext p
      simp only [Q, Function.comp_apply, R, total, V, hErase,
        Finset.prod_image (Fin.succAbove_right_injective (p := i)).injOn]
      rw [Fin.sum_univ_succAbove (chart p) i]
      simp only [chart, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hQ : Integrable Q volume := (hChart.integrable_comp_emb chart.measurableEmbedding).mp
      (by rwa [hChartForm])
    have hQMass : (∫ p, Q p) = (∫ p, E p) * ∫ q, V q := by
      rw [← hChart.integral_comp' Q]
      change (∫ p, (Q ∘ chart) p ∂(volume : Measure Space3).prod volume) = _
      rw [hChartForm, integral_prod_symm R hR]
      simp_rw [fun q => (hSlice q).2]
      exact integral_const_mul _ _
    have hOne : Integrable (fun _ : Spins (n + 1) => (1 : ℝ)) Measure.count :=
      integrable_count_iff.2 (hasSum_fintype _).summable
    refine ⟨?_, le_of_eq ?_⟩
    · change Integrable (fun a : Modes (n + 1) => Q a.1) (dm (n + 1))
      simpa only [dm, mul_one] using hQ.mul_prod hOne
    · change (∫ a : Modes (n + 1), Q a.1 ∂dm (n + 1)) = C * ρ^(-3 : ℤ)
      calc
        _ = (∫ p, Q p) * S := by
          simpa only [dm, S, mul_one] using
            (integral_prod_mul (μ := volume) (ν := Measure.count) Q (fun _ : Spins (n + 1) => (1 : ℝ)))
        _ = _ := by rw [hQMass, hEMass, hVMass]; dsimp only [C]; ring

end QG.Scalar.Fields
