import QG.Boson.Removal
import QG.Boson.Free
import QG.Boson.Cone
import QG.Spectral.Cuts

/-! The physical free-energy density is the square of the row obtained by
removing a single particle and weighting its momentum. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Removal Recognition Spectral

open private permModes permModes_apply permModes_preserving from QG.Boson.Removal

variable {n : ℕ}

private def weightedSlot (w : Space3 → ℝ≥0∞) (v : Sector n) (j : Fin n) (p : Modes n) : ℝ≥0∞ :=
  w (p.1 j) * ENNReal.ofReal (‖v p.1 p.2‖ ^ 2)

private theorem weightedSlot_measurable {w : Space3 → ℝ≥0∞} (hw : Measurable w)
    {v : Sector n} (hv : SymmetricSector v) (j : Fin n) :
    AEMeasurable (weightedSlot w v j) (dm n) :=
  (hw.comp ((measurable_pi_apply j).comp measurable_fst)).aemeasurable.mul
    (((sector_memLp hv).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal)

private theorem weightedSlot_lintegral_eq {w : Space3 → ℝ≥0∞} {v : Sector n}
    (hv : SymmetricSector v) (i j : Fin n) :
    (∫⁻ p, weightedSlot w v i p ∂dm n) = ∫⁻ p, weightedSlot w v j p ∂dm n := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  calc
    _ = ∫⁻ p, weightedSlot w v i (permModes σ p) ∂dm n :=
      ((permModes_preserving σ).lintegral_comp_emb (permModes σ).measurableEmbedding _).symm
    _ = _ := by
      apply lintegral_congr_ae
      have hae : ∀ᵐ p : Modes n ∂dm n, ∀ a, v (p.1 ∘ σ) (a ∘ σ) = v p.1 a :=
        Measure.quasiMeasurePreserving_fst.ae (hv.2.1 σ)
      filter_upwards [hae] with p hp
      rw [weightedSlot, permModes_apply]
      simp only [Function.comp_apply, σ, Equiv.swap_apply_left, hp p.2, weightedSlot]

/-- The exact positive shell integral of the full one-body sum, with no
integrability hypothesis or cutoff loss, is the square of the removed row. -/
theorem weighted_removed_row_lintegral {w : Space3 → ℝ≥0∞} (hw : Measurable w)
    {v : Sector (1 + n)} (hv : SymmetricSector v) :
    (∫⁻ p : Modes (1 + n),
      (∑ j, w (p.1 j)) * ENNReal.ofReal (‖v p.1 p.2‖ ^ 2) ∂dm (1 + n)) =
      ∫⁻ p : Modes 1 × Modes n,
        w (p.1.1 0) * ENNReal.ofReal (‖raw v p.1 p.2‖ ^ 2) ∂(dm 1).prod (dm n) := by
  let i : Fin (1 + n) := Fin.castAdd n (0 : Fin 1)
  have hfactor : (((1 + n).factorial : ℝ) / n.factorial) = (1 + n : ℝ) := by
    rw [Nat.add_comm 1 n, Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity)]
    push_cast
    ring
  have hraw (p : Modes 1 × Modes n) :
      ‖raw v p.1 p.2‖ ^ 2 = (1 + n : ℝ) * ‖v (join p.1 p.2).1 (join p.1 p.2).2‖ ^ 2 := by
    rw [raw, hfactor, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  calc
    _ = ∑ j : Fin (1 + n), ∫⁻ p, weightedSlot w v j p ∂dm (1 + n) := by
      simp_rw [Finset.sum_mul]
      exact lintegral_finsetSum' _ (fun j _ => weightedSlot_measurable hw hv j)
    _ = (1 + n : ℝ≥0∞) * ∫⁻ p, weightedSlot w v i p ∂dm (1 + n) := by
      simp_rw [weightedSlot_lintegral_eq hv _ i]
      simp [nsmul_eq_mul]
    _ = _ := by
      have hj : MeasurableEmbedding (Function.uncurry (@join 1 n)) := by
        simpa only [funext (joinEquiv_apply (d := 1) (n := n)), Function.uncurry_def] using
          (joinEquiv 1 n).measurableEmbedding
      rw [← (join_preserving 1 n).lintegral_comp_emb hj (weightedSlot w v i),
        ← lintegral_const_mul' _ _ (by finiteness)]
      apply lintegral_congr
      intro p
      rw [hraw, ENNReal.ofReal_mul (by positivity)]
      have hcast : ENNReal.ofReal (1 + (n : ℝ)) = (1 + n : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (by norm_num) (Nat.cast_nonneg n),
          ENNReal.ofReal_one, ENNReal.ofReal_natCast]
      have hp : (Removal.join p.1 p.2).1 i = p.1.1 0 := by
        change Fin.append p.1.1 p.2.1 (Fin.castAdd n (0 : Fin 1)) = p.1.1 0
        exact Fin.append_left p.1.1 p.2.1 0
      change (1 + n : ℝ≥0∞) * (w ((Removal.join p.1 p.2).1 i) * _) =
        w (p.1.1 0) * (ENNReal.ofReal (1 + (n : ℝ)) * _)
      rw [hp, hcast]
      ac_rfl


private theorem fockRootCut_norm_sq {H : Hilbert} (S : Sectors H) {hbar : ℝ}
    (hh : 0 ≤ hbar) (v : H.E) (L : ℕ) :
    ENNReal.ofReal (‖(S.fock hbar).energy.bounded (cut rad L) v‖ ^ 2) ≤
      ∑' n, ∫⁻ p : Modes 1 × Modes n,
        ENNReal.ofReal (hbar * ‖p.1.1 0‖) *
          ENNReal.ofReal (‖raw (S.wave (1 + n) v) p.1 p.2‖ ^ 2) ∂(dm 1).prod (dm n) := by
  let E := (S.fock hbar).energy
  let u := E.bounded (cut rad L) v
  let mass (n : ℕ) := ∫ p : Modes n, ‖S.wave n u p.1 p.2‖ ^ 2 ∂dm n
  have hsum : HasSum mass (‖u‖ ^ 2) := by
    have h := Complex.hasSum_re (S.inner u u)
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact h.congr_fun fun n => sector_integral_sq (S.valid n u)
  have hu (n : ℕ) : ∀ᵐ p : Modes n ∂dm n, S.wave n u p.1 p.2 =
      cut rad L (freeTotal hbar p.1).1 * S.wave n v p.1 p.2 := by
    have h := (S.energy_graph (cutBB radMeas L).1 v u).mp
      (graphBounded E (cutBB radMeas L) v) n
    have h' : ∀ᵐ p : Modes n ∂dm n, S.wave n u p.1 =
        cut rad L (freeTotal hbar p.1).1 • S.wave n v p.1 :=
      Measure.quasiMeasurePreserving_fst.ae h
    exact h'.mono fun p hp => congrFun hp p.2
  have hmass (n : ℕ) : ENNReal.ofReal (mass n) ≤
      ∫⁻ p : Modes n, (∑ j, ENNReal.ofReal (hbar * ‖p.1 j‖)) *
        ENNReal.ofReal (‖S.wave n v p.1 p.2‖ ^ 2) ∂dm n := by
    unfold mass
    rw [ofReal_integral_eq_lintegral_ofReal
      ((sector_memLp (S.valid n u)).integrable_norm_pow (by decide))
      (ae_of_all _ fun _ => sq_nonneg _)]
    apply lintegral_mono_ae
    filter_upwards [hu n] with p hp
    rw [hp, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hh (norm_nonneg _))]
    have he : 0 ≤ (freeTotal hbar p.1).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg hh (norm_nonneg _)
    have hc : ‖cut rad L (freeTotal hbar p.1).1‖ ^ 2 ≤ (freeTotal hbar p.1).1 := by
      by_cases hm : (freeTotal hbar p.1).1 ∈ band rad L
      · rw [cut, Set.indicator_of_mem hm, radSq he]
      · simpa only [cut, Set.indicator_of_notMem hm, norm_zero, zero_pow (by decide : 2 ≠ 0)] using he
    rw [← freeTotal_time]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl
  have hz : mass 0 = 0 := by
    have hn := hmass 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, lintegral_zero,
      nonpos_iff_eq_zero] at hn
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hn) (integral_nonneg fun _ => sq_nonneg _)
  change ENNReal.ofReal (‖u‖ ^ 2) ≤ _
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => sq_nonneg _) hsum.summable,
    tsum_eq_zero_add' ENNReal.summable]
  change ENNReal.ofReal (mass 0) + (∑' n, ENNReal.ofReal (mass (n + 1))) ≤ _
  rw [hz, ENNReal.ofReal_zero, zero_add]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [Nat.add_comm n 1]
  have hw : Measurable (fun k : Space3 => ENNReal.ofReal (hbar * ‖k‖)) := by fun_prop
  exact (hmass (1 + n)).trans_eq (weighted_removed_row_lintegral hw (S.valid (1 + n) v))

/-- Summed weighted row bounds control the actual physical free-energy form.
The statement uses the full phase-space shell coordinates of the vector. -/
theorem fockEnergy_form_of_row_bound {H : Hilbert} (S : Sectors H) {hbar : ℝ}
    (hh : 0 ≤ hbar) (v : H.E) {C : ℝ} (hC : 0 ≤ C)
    (hb : (∑' n, ∫⁻ p : Modes 1 × Modes n, ENNReal.ofReal (hbar * ‖p.1.1 0‖) *
      ENNReal.ofReal (‖raw (S.wave (1 + n) v) p.1 p.2‖ ^ 2) ∂(dm 1).prod (dm n)) ≤
        ENNReal.ofReal C) :
    ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ C ∧ (S.fock hbar).energy.form v v (Q : ℂ) := by
  let E := (S.fock hbar).energy
  have hcut (L : ℕ) : ‖E.bounded (cut rad L) v‖ ≤ Real.sqrt C := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hC]
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp ((fockRootCut_norm_sq S hh v L).trans hb)
  obtain ⟨z, hz, hn⟩ := (sharpCutBound E radMeas v (Real.sqrt C)).mpr hcut
  refine ⟨‖z‖ ^ 2, sq_nonneg _, ?_, ⟨z, z, hz, hz, ?_⟩⟩
  · rw [← Real.sq_sqrt hC]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  · exact (inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm

end QG.Scalar.Laboratory
