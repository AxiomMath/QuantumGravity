import QG.Scalar.Measurements.Survey.Apparatus.PilotPlaneWaveNormalForm
import QG.Scalar.Measurements.Survey.Apparatus.PilotSeparatedSymbol

/-! Uniform whole-synthesis bound for the actual terms below cubic
order on the original aperture. -/

noncomputable section

open MeasureTheory Set WithLp
open scoped ENNReal

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
set_option autoImplicit false

private theorem monomial_bound (t : GrazingPlaneWaveTerm) (ξ : Space3)
    {L : ℝ} (hL : 0 ≤ L) (hξ : ‖ξ‖ ≤ L) :
    ‖t.multiplier ξ‖ ≤ L ^ t.word.length := by
  unfold GrazingPlaneWaveTerm.multiplier
  induction t.word with
  | nil => simp
  | cons i word ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real]
    have hi := (PiLp.norm_apply_le ξ i).trans hξ
    exact (mul_le_mul hi ih (norm_nonneg _) hL).trans_eq (mul_comm _ _)

/-- On any fixed compact set, the finite normal form of degree at most
two gives a separated budget bounded by a constant times (K^2).
The constant depends only on the fixed list, compact set and carrier
upper bound. -/
theorem grazingPlaneWavePolynomial_budget
    (s : List GrazingPlaneWaveTerm) (hs : ∀ t ∈ s, t.word.length < 3)
    {H : Set Space3} (hH : IsCompact H) (V : ℝ) :
    ∃ C ≥ 0, ∀ {I : Type} (μ : Measure Space3) (_hμ : ∀ᵐ x ∂μ, x ∈ H)
      (ξ : I → Space3) {K : ℝ}, 1 ≤ K → (∀ l, ‖ξ l‖ ≤ V * K) →
      GrazingSeparatedBound μ (fun x l => grazingPlaneWavePolynomial s x (ξ l)) (C * K ^ 2) := by
  induction s with
  | nil =>
    refine ⟨0, le_rfl, ?_⟩
    intro I μ _ ξ K _ _
    simpa [grazingPlaneWavePolynomial] using GrazingSeparatedBound.of_spectral (μ := μ)
      (fun _ : I => (0 : ℂ)) (show (0 : ℝ) ≤ 0 from le_rfl) (fun _ => by simp)
  | cons t s ih =>
    obtain ⟨C, hC, hLower⟩ := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    obtain ⟨A, hA⟩ := hH.bddAbove_image (t.smooth.continuous.norm.continuousOn)
    let M := max 0 A
    let U := max 1 V
    have hM : 0 ≤ M := le_max_left _ _
    have hU : 1 ≤ U := le_max_left _ _
    refine ⟨M * U ^ 2 + C, by positivity, ?_⟩
    intro I μ hμ ξ K hK hξ
    have hNorm : ∀ l, ‖ξ l‖ ≤ U * K := fun l =>
      (hξ l).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
    have hMon (l : I) : ‖t.multiplier (ξ l)‖ ≤ U ^ 2 * K ^ 2 := by
      have hUK : 1 ≤ U * K := one_le_mul_of_one_le_of_one_le hU hK
      have hLen : t.word.length ≤ 2 := Nat.le_of_lt_succ (hs t (List.mem_cons_self))
      exact (monomial_bound t (ξ l) (by linarith) (hNorm l)).trans
        ((pow_le_pow_right₀ hUK hLen).trans_eq (mul_pow U K 2))
    have hTop : GrazingSeparatedBound μ (fun x l => t.coefficient x * t.multiplier (ξ l))
        (M * (U ^ 2 * K ^ 2)) := by
      refine GrazingSeparatedBound.single t.coefficient (t.multiplier ∘ ξ) hM (by positivity)
        t.smooth.continuous.aestronglyMeasurable ?_ hMon
      filter_upwards [hμ] with x hx
      exact (hA (mem_image_of_mem _ hx)).trans (le_max_right _ _)
    have h := hTop.add (hLower μ hμ ξ hK hξ)
    change GrazingSeparatedBound μ (fun x l => t.coefficient x * t.multiplier (ξ l) +
      grazingPlaneWavePolynomial s x (ξ l)) _
    apply h.mono
    apply le_of_eq
    ring


end QG.Scalar.Laboratory.NativePilotAdmission
