import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNormHigh
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

/-! The labelled high slots of a Bose-symmetric column under a bound on
the total high occupation. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.Boson QG.Boson.Removal

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private permModes permModes_apply permModes_preserving from QG.Boson.Removal
open private hardModePermutation hardModePermutation_ae from QG.Scalar.Fields.Transfers.MovingHardSpectatorBose

variable {n h : ℕ}

/-- A labelled active read requires every specified slot to be high. -/
def positionHighSlots (V : Set Space3) (e : Fin h ↪ Fin n) : Set (Modes n) :=
  {p | ∀ i, p.1 (e i) ∈ V}

theorem positionHighSlots_measurable {V : Set Space3} (hV : MeasurableSet V) (e : Fin h ↪ Fin n) :
    MeasurableSet (positionHighSlots V e) := by
  rw [show positionHighSlots V e = ⋂ i : Fin h, (fun p : Modes n => p.1 (e i)) ⁻¹' V from by
    ext p; simp [positionHighSlots]]
  exact MeasurableSet.iInter fun i => hV.preimage ((measurable_pi_apply (e i)).comp measurable_fst)

/-- Count of high legs in an ordered shell. -/
def positionHighLabels (V : Set Space3) (k : Shell n) : Finset (Fin n) :=
  Finset.univ.filter fun i => k i ∈ V

private theorem position_high_slots_card (V : Set Space3) (p : Modes n) :
    (Finset.univ.filter (fun e : Fin h ↪ Fin n => p ∈ positionHighSlots V e)).card ≤
      (positionHighLabels V p.1).card ^ h := by
  classical
  let J := positionHighLabels V p.1
  let S := (Finset.univ : Finset (Fin h ↪ Fin n)).filter (fun e => p ∈ positionHighSlots V e)
  let f : S → (Fin h → J) := fun e i => ⟨e.val i, by
    have he : p ∈ positionHighSlots V e.val := (Finset.mem_filter.mp e.property).2
    simp [J, positionHighLabels, he i]⟩
  have hf : Function.Injective f := by
    intro e e' he
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrArg (fun x => (x i).val) he
  simpa only [S, J, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

private theorem position_high_slots_equiv_norm {V : Set Space3} (hV : MeasurableSet V)
    (e f : Fin h ↪ Fin n) {u : Lp ℂ 2 (dm n)} (hu : hardBoseSymmetrizer n u = u) :
    ‖hardModeCut (positionHighSlots_measurable hV e) u‖ =
      ‖hardModeCut (positionHighSlots_measurable hV f) u‖ := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  let A := positionHighSlots_measurable hV e
  let B := positionHighSlots_measurable hV f
  have hSym := Lp.ext_iff.mp ((hardBoseSymmetrizer_eq_self_iff u).mp hu σ)
  have hMap : hardModePermutation σ (hardModeCut A u) = hardModeCut B u := by
    apply Lp.ext
    filter_upwards [hardModePermutation_ae σ (hardModeCut A u),
      (permModes_preserving σ).quasiMeasurePreserving.ae (hardModeCut_ae A u),
      hardModeCut_ae B u, hardModePermutation_ae σ u, hSym] with p h₁ h₂ h₃ h₄ h₅
    rw [h₁, Function.comp_apply, h₂, h₃]
    have hMem : permModes σ p ∈ positionHighSlots V e ↔ p ∈ positionHighSlots V f := by
      simp only [positionHighSlots, mem_ofPred_eq, permModes_apply, Function.comp_apply, hσ]
    rw [h₄, Function.comp_apply] at h₅
    by_cases hp : p ∈ positionHighSlots V f
    · rw [indicator_of_mem (hMem.mpr hp), indicator_of_mem hp, h₅]
    · rw [indicator_of_notMem (mt hMem.mp hp), indicator_of_notMem hp]
  rw [← hMap, LinearIsometry.norm_map]

private theorem position_high_lp_sq (u : Lp ℂ 2 (dm n)) :
    ‖u‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 ∂dm n := by
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [L2.inner_def] at hi
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have hc : (∫ p, ((‖u p‖ ^ 2 : ℝ) : ℂ) ∂dm n) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact hi
  rw [integral_complex_ofReal] at hc
  exact (Complex.ofReal_injective hc).symm

/-- Exchangeability bounds the mass with specified slots high by the
count-cap power divided by the number of distinct choices of labelled slots. -/
theorem position_high_slots_sq_le {V : Set Space3} (hV : MeasurableSet V)
    (e : Fin h ↪ Fin n) (u : Lp ℂ 2 (dm n)) (hu : hardBoseSymmetrizer n u = u)
    {m : ℝ} (hCap : ∀ᵐ p ∂dm n, m < (positionHighLabels V p.1).card → u p = 0) :
    (n.descFactorial h : ℝ) * ‖hardModeCut (positionHighSlots_measurable hV e) u‖ ^ 2 ≤
      m ^ h * ‖u‖ ^ 2 := by
  classical
  let cut (f : Fin h ↪ Fin n) := hardModeCut (positionHighSlots_measurable hV f) u
  have hInt (f : Fin h ↪ Fin n) : Integrable (fun p => ‖cut f p‖ ^ 2) (dm n) :=
    (Lp.memLp (cut f)).integrable_norm_pow (by decide)
  calc
    _ = ∑ f : Fin h ↪ Fin n, ‖cut f‖ ^ 2 := by
      simp only [cut, position_high_slots_equiv_norm hV _ e hu, Finset.sum_const, Finset.card_univ,
        Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]
    _ = ∫ p, ∑ f : Fin h ↪ Fin n, ‖cut f p‖ ^ 2 ∂dm n := by
      simp_rw [position_high_lp_sq]
      exact (integral_finsetSum _ (fun f _ => hInt f)).symm
    _ ≤ ∫ p, m ^ h * ‖u p‖ ^ 2 ∂dm n := by
      apply integral_mono_ae (integrable_finsetSum _ (fun f _ => hInt f))
        (((Lp.memLp u).integrable_norm_pow (by decide)).const_mul _)
      filter_upwards [ae_all_iff.mpr fun f : Fin h ↪ Fin n => hardModeCut_ae (positionHighSlots_measurable hV f) u,
        hCap] with p hCut hU
      have hAt (f : Fin h ↪ Fin n) :
          ‖cut f p‖ ^ 2 = if p ∈ positionHighSlots V f then ‖u p‖ ^ 2 else 0 := by
        change ‖hardModeCut (positionHighSlots_measurable hV f) u p‖ ^ 2 = _
        rw [hCut f]
        by_cases hp : p ∈ positionHighSlots V f <;> simp [hp]
      simp_rw [hAt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hp : (positionHighLabels V p.1).card ≤ m
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have h₁ := position_high_slots_card (h := h) V p
        exact (by exact_mod_cast h₁ :
          ((Finset.univ.filter (fun e : Fin h ↪ Fin n => p ∈ positionHighSlots V e)).card : ℝ) ≤
              ((positionHighLabels V p.1).card : ℝ)^h).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hp h)
      · simp only [hU (lt_of_not_ge hp), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, le_refl]
    _ = _ := by rw [integral_const_mul, position_high_lp_sq]

end QG.Scalar.Dynamics.Radiation
