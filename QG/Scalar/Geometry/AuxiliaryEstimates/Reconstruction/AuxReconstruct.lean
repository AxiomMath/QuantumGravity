import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxWeights
import QG.Scalar.Geometry.Dirichlet.PerturbKernel

/-! Reconstruction from a finite canonical mode price and conjugate-symmetric
Lebesgue Fourier densities, including the potentially singular zero mode. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private theorem one_le_weight (s : ℕ) (l : ℤ) (k : Space3) :
    1 ≤ auxModeWeight s l k := by
  have hs (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) := by
    have h : (1 : ℝ) ≤ 1 + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (hs (l : ℝ)) (hs ‖k‖))

theorem mass_le_modeCost {s : ℕ} {Q : ℝ} {b : ℤ → Space3 → ℂ}
    (hb : ∀ l, AEStronglyMeasurable (b l) volume) :
    (∑' l, eLpNorm (b l) 1 volume) ≤ auxModeCost s Q b := by
  apply ENNReal.tsum_le_tsum
  intro l
  refine (eLpNorm_mono (hb l) (g := weightedMode s b l) fun k => ?_).trans (le_add_of_nonneg_right bot_le)
  rw [norm_weightedMode]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_weight s l k)

private theorem star_cis (a : ℝ) : star (cis a) = cis (-a) := by
  simp [cis, ← Complex.exp_conj]

theorem conjugate_auxFourierMode {Q : ℝ} {b : ℤ → Space3 → ℂ}
    (h : ∀ l, ∀ᵐ k ∂volume, b (-l) (-k) = star (b l k))
    (t : ℝ) (x : Space3) (l : ℤ) :
    auxFourierMode Q b t x (-l) = star (auxFourierMode Q b t x l) := by
  unfold auxFourierMode
  rw [← integral_neg_eq_self (μ := (volume : Measure Space3))
    (fun k => cis (((-l : ℤ) : ℝ) * (t + Q * x 2) + ⟪k, x⟫_ℝ) * b (-l) k)]
  simp only [Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [h l] with k hk
  rw [hk, Int.cast_neg, neg_mul, inner_neg_left, ← neg_add, ← star_cis]
  exact (map_mul (starRingEnd ℂ) _ _).symm

theorem conjugate_auxFourierSum {Q : ℝ} {b : ℤ → Space3 → ℂ}
    (h : ∀ l, ∀ᵐ k ∂volume, b (-l) (-k) = star (b l k))
    (t : ℝ) (x : Space3) :
    star (∑' l, auxFourierMode Q b t x l) = ∑' l, auxFourierMode Q b t x l := by
  rw [tsum_star]
  simpa only [← conjugate_auxFourierMode h t x, Equiv.neg_apply] using
    (Equiv.neg ℤ).tsum_eq (auxFourierMode Q b t x)

def reconstructedModeField (Q : ℝ) (b : ℤ → Space3 → ℂ) (t : ℝ) (x : Space3) : ℝ :=
  auxFourierNormalization * (∑' l, auxFourierMode Q b t x l).re

/-- Finite canonical price and the real symmetry give representation of
the reconstructed field at every phase and spatial position. -/
theorem represents_reconstructedModeField {s : ℕ} {Q : ℝ} {b : ℤ → Space3 → ℂ}
    (hb : ∀ l, AEStronglyMeasurable (b l) volume)
    (hsym : ∀ l, ∀ᵐ k ∂volume, b (-l) (-k) = star (b l k))
    (hc : auxModeCost s Q b < ∞) :
    AuxModeRepresents Q b (reconstructedModeField Q b) := by
  have hsum := (mass_le_modeCost hb).trans_lt hc
  have hi (l : ℤ) : Integrable (b l) volume :=
    memLp_one_iff_integrable.mp ((ENNReal.le_tsum (f := fun j => eLpNorm (b j) 1 volume) l).trans_lt hsum)
  have he (l : ℤ) : (eLpNorm (b l) 1 volume).toReal = ∫ k, ‖b l k‖ := by
    rw [eLpNorm_one_eq_lintegral_enorm (hb l), integral_norm_eq_lintegral_enorm (hb l)]
  refine ⟨hb, hsym, fun l => (hi l).2, ?_, ?_⟩
  · simpa only [he] using ENNReal.summable_toReal hsum.ne
  · intro t x
    have hreal : (↑(∑' l, auxFourierMode Q b t x l).re : ℂ) = ∑' l, auxFourierMode Q b t x l :=
      Complex.conj_eq_iff_re.mp (conjugate_auxFourierSum hsym t x)
    rw [reconstructedModeField, Complex.ofReal_mul, hreal]

def reconstructedAux (Q : ℝ) (b : AuxiliarySlot → ℤ → Space3 → ℂ) (t : ℝ) : Aux :=
  ((reconstructedModeField Q (b (false, none)) t,
    fun i => reconstructedModeField Q (b (false, some i)) t),
    reconstructedModeField Q (b (true, none)) t,
    fun i => reconstructedModeField Q (b (true, some i)) t)

private def auxIndexSlot : Fin 8 → AuxiliarySlot :=
  ![(false, none), (true, none), (false, some 0), (false, some 1), (false, some 2),
    (true, some 0), (true, some 1), (true, some 2)]

private theorem reconstructedAux_getElem (Q : ℝ) (b : AuxiliarySlot → ℤ → Space3 → ℂ)
    (t : ℝ) (j : Fin 8) :
    (auxFields (reconstructedAux Q b t))[j.val]? =
      some (reconstructedModeField Q (b (auxIndexSlot j)) t) := by
  fin_cases j <;> rfl

/-- The eight reconstructed entries meet the canonical price once the
solver supplies measurable, conjugate-symmetric densities at that cost. -/
theorem auxPrice_reconstructedAux {s : ℕ} {Q δ : ℝ} {b : AuxiliarySlot → ℤ → Space3 → ℂ}
    (hb : ∀ j l, AEStronglyMeasurable (b j l) volume)
    (hsym : ∀ j l, ∀ᵐ k ∂volume, b j (-l) (-k) = star (b j l k))
    (hc : ∀ j, auxModeCost s Q (b j) ≤ ENNReal.ofReal δ) :
    auxPrice Q s (reconstructedAux Q b) δ := by
  intro j hj
  let slot := auxIndexSlot ⟨j, hj⟩
  refine ⟨reconstructedModeField Q (b slot), ?_, b slot,
    represents_reconstructedModeField (hb slot) (hsym slot)
      ((hc slot).trans_lt ENNReal.ofReal_lt_top), hc slot⟩
  intro t
  exact reconstructedAux_getElem Q b t ⟨j, hj⟩

end QG.Scalar.Geometry.AuxiliaryPrice
