import QG.Approximation.Regulators.PairOrder
import QG.Approximation.Regulators.Observed

/-! Realize the unwalled jet on the full Hermite graph by the positive finite-section form. Its domain is exactly the highest number power used for its strict floor. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n k w : ℕ} {hbar c C : ℝ}
    {b : HilbertBasis (Occupation n) ℂ H.E} {T : QG.Oscillator.Entries n}

theorem bare_law (b : HilbertBasis (Occupation n) ℂ H.E)
    (hk : 1 ≤ k) (hc : 0 < c) (hC : 0 ≤ C)
    (h : WeightedOrder w c C (occupationPower n k) (translateEntries T 1))
    (ht : ∀ i j, conj (T i j) = T j i)
    (hp : ∀ s f, 0 ≤ (finiteMatrixForm s T f f).re) :
    ∃ A : Spectrum H, MatrixLaw b T A ∧
      A.operator.domain = ((weightSpectrum b (occupationPower n k)).power 1).domain := by
  have hd := power_weight n hk
  obtain ⟨L,hL,hr⟩ := hd.step w
  have hw : WeightRange w k 1 L (occupationPower n k) :=
    ⟨hd.lower,fun _ => by rw [one_mul]; rfl,hr⟩
  have he := h.coercive hw hc hC hL (translateEntries_hermitian 1 ht)
  obtain ⟨S,hS,hcompact,_,_⟩ := he.realize b (tendsto_atTop_mono hd.lower shiftLevel_cofinite)
  have hpos : (operatorScale S).nonnegative := by
    apply hS.scaleNonnegative
    intro s f
    rw [finiteMatrixForm_translateEntries_re,one_mul]
    exact le_add_of_nonneg_left (hp s f)
  obtain ⟨R,hR⟩ := uniformPowerRegularThrough ((2*w+1)^n) 1 k hc hC (Nat.cast_nonneg w)
  have hs := hR he shiftLevel_one hd.lower shiftLevel_cofinite
    (fun i j hij => number_variation (h.width i j hij)) (M := max 1 R ^ k)
    (fun i hi => pow_le_pow_left₀ (shiftLevel_pos _).le (hi.le.trans (le_max_right _ _)) _)
  obtain ⟨_,_,hdom,hcore⟩ := he.comparePowers hS hpos hs zero_le_one (by norm_num)
  rw [powerOneDomain] at hdom
  rw [operatorScale_one] at hcore
  have hcore' := addSpectrum_core (-1) hcore
  have hcol := translateEntries_columns (-1) hS.columns
  rw [translateEntries_cancel] at hcol
  have hi : InverseAt (operatorScale S).operator (Complex.I - 1)
      (S.bounded (Recognition.inverseShift id)) := by
    intro x y
    rw [← powerOne,operatorScale_one,inverseAtI S,sub_smul,one_smul]
    rw [show y + x - Complex.I • x = y - (Complex.I • x - x) by abel]
  exact ⟨_,⟨MatrixRealization.ofOperatorCore hpos hcol hcore',hcore',
    hi.compact (inverseAtI _) hcompact,S,hS,rfl⟩,hdom⟩

theorem bare_minimum {A : Spectrum H} (h : MatrixLaw b T A)
    {u : H.E} (hu : u ≠ 0) : ∃ e E, Minimum A.operator e E := by
  have hp := h.form.nonnegative
  have hi : InverseAt A.operator (-((1:ℝ):ℂ)) (inversePower A 1) := by
    intro x y
    rw [← powerOne, inversePowerGraph hp zero_le_one, Complex.ofReal_one, neg_smul,
      one_smul, sub_neg_eq_add]
  exact minimum_of_compact hu (A.real id measurable_id) (fun _ _ hg =>
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)).trans
      (spectrum_positive_form hp hg)) hi ((inverseAtI A).compact hi h.compact)

theorem occupation_steps (n k : ℕ) : ∃ L, 0 ≤ L ∧ LogSteps (occupationPower n k) L := by
  obtain ⟨L,hL,hs⟩ := shift_steps n
  refine ⟨k*L,by positivity,fun m i => ?_⟩
  rw [occupationPower,occupationPower,Real.log_pow,Real.log_pow,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs m i) (Nat.cast_nonneg k)

theorem bare_displacement {g s : ℕ} (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    {A : Spectrum H} (hk : 1 ≤ k)
    (he : A.operator.domain =
      ((weightSpectrum (occupationBasis hh U) (occupationPower (g+s) k)).power 1).domain)
    (D : Resolution g s) (z : Label) (x : H.E) (hx : x ∈ A.operator.domain) :
    disp hh D U z x ∈ A.operator.domain := by
  rw [he] at hx ⊢
  obtain ⟨y,hy⟩ := graphExists.mp hx
  obtain ⟨L,hL,hs⟩ := occupation_steps (g+s) k
  obtain ⟨_,_,hdp⟩ := field_displacement_bound hh U
    (‖D.project z.1‖ + ‖D.project z.2‖) L 1 (by positivity) hL zero_le_one
  have hd := (power_weight (g+s) hk).lower
  obtain ⟨_,hg,_⟩ := hdp D _ (fun i => (shiftLevel_one _).trans (hd i)) hs
    (tendsto_atTop_mono hd shiftLevel_cofinite) z le_rfl x y hy
  exact hg.choose

end QG.Approximation
