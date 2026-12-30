import QG.Oscillator.Guarded
import QG.Oscillator.Absorption
import QG.Oscillator.Translation

/-! Coercivity and graph estimates for the guarded Weyl matrix.
Every estimate first applies on unrestricted finite occupation sections. -/
noncomputable section
open scoped ComplexConjugate
namespace QG.Oscillator
open ScalarModel Spectral

variable {n r w h : ℕ} {b₀ c B a G L δ : ℝ} {σ : Fin n → ℂ} {T V K : Entries n}
  {d : Occupation n → ℝ}

structure BandBounds (σ : Fin n → ℂ) (r : ℕ) (c B b₀ : ℝ) (K : Entries n) : Prop where
  matrix : BandMatrix σ r K
  positive : ∀ u, 0 ≤ (finiteMatrixForm (lowBand n r) K u u).re
  slope : c ≤ b₀
  slope_le : b₀ ≤ B
  bounded : ∀ i j, ‖K i j‖ ≤ B

structure FittedEntries (r w : ℕ) (δ : ℝ) (T V : Entries n) (d : Occupation n → ℝ) : Prop where
  hermitian : ∀ i j, conj (T i j) = T j i
  shift : ∀ i j, T i j - V i j ≠ 0 → Shift w i j
  exact_on : ∀ i j, level j ≤ r → T i j = V i j
  relative : RelativeEntries δ T V d

theorem diagEntry_hermitian (d : Occupation n → ℝ) (i j : Occupation n) :
    conj (diagEntry d i j) = diagEntry d j i := by
  by_cases hi : i = j
  · subst i; simp
  rw [diagEntry_ne _ hi,diagEntry_ne _ (Ne.symm hi),map_zero]

theorem BandMatrix.reference_hermitian (h : BandMatrix σ r K) (b₀ : ℝ)
    (i j : Occupation n) : conj (reference b₀ K i j) = reference b₀ K j i := by
  simp only [reference,Pi.add_apply,map_add,h.hermitian,diagEntry_hermitian]

theorem FittedEntries.reference_fit (h : BandMatrix σ r K) :
    FittedEntries r w δ (reference b₀ K) (reference b₀ K) shiftLevel := by
  refine ⟨h.reference_hermitian b₀,by simp,fun _ _ _ => rfl,fun i j => ?_⟩
  simp [signedError,diagEntry]

theorem FittedEntries.support (hf : FittedEntries r w δ T (reference b₀ K) d)
    (hm : BandMatrix σ r K) (hw : r ≤ w) (i j : Occupation n) (hij : T i j ≠ 0) :
    Shift w i j := by
  by_cases h : i = j
  · subst i; exact Shift.refl _ _
  by_cases he : T i j = reference b₀ K i j
  · rw [he,reference,Pi.add_apply,Pi.add_apply,diagEntry_ne _ h,zero_add] at hij
    exact (Shift.band (hm.band i j hij).1 (hm.band i j hij).2).mono hw
  exact hf.shift i j (sub_ne_zero.mpr he)

theorem FittedEntries.off_band (hf : FittedEntries r w δ T (reference b₀ K) d)
    (hm : BandMatrix σ r K) (hδ : 0 ≤ δ) (i j : Occupation n) (hne : i ≠ j)
    (hj : r < level j) : ‖translateEntries T 1 i j‖ ≤ δ * d j := by
  have hk : K i j = 0 := by
    by_contra h
    exact hj.not_ge (hm.band i j h).2
  have he := hf.relative i j
  simp only [signedError,Pi.sub_apply,reference,Pi.add_apply,diagEntry_ne _ hne,hk,add_zero,
    sub_zero] at he
  rw [translateEntries_ne _ _ hne]
  exact he.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (shiftLevel_pos j).le) hδ)

theorem diagEntry_bound (hd : ∀ j, 0 ≤ d j) (i j : Occupation n) :
    ‖diagEntry d i j‖ ≤ d j := by
  by_cases h : i = j
  · subst i; rw [diagEntry_self,Complex.norm_real,Real.norm_of_nonneg (hd _)]
  rw [diagEntry_ne _ h,norm_zero]
  exact hd _

theorem BandBounds.reference_entry (hb : BandBounds σ r c B b₀ K) (hc : 0 < c) (i j) :
    ‖reference b₀ K i j‖ ≤ B * shiftLevel j := by
  have h := diagEntry_bound (d := fun j : Occupation n => b₀ * level j)
    (fun _ => mul_nonneg (hc.le.trans hb.slope) (Nat.cast_nonneg _)) i j
  rw [reference,Pi.add_apply,Pi.add_apply,show shiftLevel j = 1 + (level j : ℝ) from rfl,
    mul_add,mul_one,add_comm B]
  exact (norm_add_le _ _).trans (add_le_add
    (h.trans (mul_le_mul_of_nonneg_right hb.slope_le (Nat.cast_nonneg _))) (hb.bounded i j))

theorem FittedEntries.bound (hf : FittedEntries r w δ T V d)
    (hd : ∀ j, shiftLevel j ≤ d j) (hB : 0 ≤ B) (hδ : δ ≤ 1)
    (hv : ∀ i j, ‖V i j‖ ≤ B * shiftLevel j) (i j : Occupation n) :
    ‖T i j‖ ≤ (B+2) * d j := by
  have hg (j) : 0 ≤ d j - shiftLevel j := sub_nonneg.mpr (hd j)
  have hE := (hf.relative i j).trans (mul_le_of_le_one_left (hg j) hδ)
  have he : T i j = signedError T V d i j + diagEntry (d-shiftLevel) i j + V i j := by
    simp [signedError]
  rw [he]
  have hu := (norm_add_le (signedError T V d i j) _).trans
    (add_le_add hE (diagEntry_bound (d := d-shiftLevel) hg i j))
  refine (norm_add_le _ _).trans ((add_le_add hu (hv i j)).trans ?_)
  simp only [Pi.sub_apply]
  linarith [mul_le_mul_of_nonneg_left (hd j) hB,shiftLevel_pos j]

theorem FittedEntries.error_hermitian (hf : FittedEntries r w δ T V d)
    (hV : ∀ i j, conj (V i j) = V j i) (i j : Occupation n) :
    conj (signedError T V d i j) = signedError T V d j i := by
  simp only [signedError,Pi.sub_apply,map_sub,hf.hermitian,hV,diagEntry_hermitian]

theorem FittedEntries.error_shift (hf : FittedEntries r w δ T V d)
    (i j : Occupation n) (he : signedError T V d i j ≠ 0) : Shift w i j := by
  by_cases h : i = j
  · subst i; exact Shift.refl _ _
  apply hf.shift
  simpa only [signedError,Pi.sub_apply,diagEntry_ne _ h,sub_zero] using he

theorem finiteMatrixForm_signedError (s : Finset (Occupation n)) (u : Occupation n → ℂ)
    (T V : Entries n) (d : Occupation n → ℝ) :
    (finiteMatrixForm s (signedError T V d) u u).re =
      (finiteMatrixForm s T u u).re - (finiteMatrixForm s V u u).re -
        ∑ j ∈ s, (d j - shiftLevel j) * ‖u j‖^2 := by
  have h : finiteMatrixForm s (signedError T V d) u u =
      finiteMatrixForm s T u u - finiteMatrixForm s V u u -
        finiteMatrixForm s (diagEntry (d-shiftLevel)) u u := by
    simp only [finiteMatrixForm,signedError,Pi.sub_apply,mul_sub,sub_mul,
      Finset.sum_sub_distrib]
  rw [h,Complex.sub_re,Complex.sub_re,finiteMatrixForm_diagEntry_re]
  rfl

structure SectionControl (r w h : ℕ) (c B L : ℝ)
    (T V : Entries n) (d : Occupation n → ℝ) : Prop where
  shift : ∀ i j, T i j ≠ 0 → Shift w i j
  entry : ∀ i j, ‖T i j‖ ≤ (B+2) * d j
  exact_on : ∀ i j, level j ≤ r → T i j = V i j
  dominates : ∀ s u, (finiteMatrixForm s V u u).re ≤ (finiteMatrixForm s T u u).re
  coercive : CoerciveMatrix (translateEntries T 1) d ((2*w+1)^n) c (B+3) (Real.exp (2*w*L))
  regular : RegularThrough (translateEntries T 1) d d c (1+r) h

theorem BandBounds.floor (hb : BandBounds σ r c B b₀ K)
    (s : Finset (Occupation n)) (u : Occupation n → ℂ) :
    ∑ j ∈ s, b₀ * (level j : ℝ) * ‖u j‖^2 ≤
      (finiteMatrixForm s (reference b₀ K) u u).re := by
  rw [finiteMatrixForm_reference_re]
  exact le_add_of_nonneg_right (hb.matrix.form_nonnegative hb.positive s u)

private theorem section_lower (hhalf : c ≤ 1/2) (hb : BandBounds σ r c B b₀ K)
    (hd : ∀ j, shiftLevel j ≤ d j) (s : Finset (Occupation n)) (u : Occupation n → ℂ)
    (he : |(finiteMatrixForm s (signedError T (reference b₀ K) d) u u).re| ≤
      1 / 2 * ∑ j ∈ s, (d j - shiftLevel j) * ‖u j‖^2) :
    (finiteMatrixForm s (reference b₀ K) u u).re ≤ (finiteMatrixForm s T u u).re ∧
      c * (∑ j ∈ s, d j * ‖u j‖^2) ≤ (finiteMatrixForm s (translateEntries T 1) u u).re := by
  rw [finiteMatrixForm_signedError] at he
  have hl := (abs_le.mp he).1
  constructor
  · have hn := Finset.sum_nonneg (s := s) fun j _ =>
      mul_nonneg (sub_nonneg.mpr (hd j)) (sq_nonneg ‖u j‖)
    linarith only [hl,hn]
  rw [finiteMatrixForm_translateEntries_re,one_mul]
  have hi : c * (∑ j ∈ s, d j * ‖u j‖^2) ≤
      (∑ j ∈ s, b₀ * (level j : ℝ) * ‖u j‖^2) +
        (1/2 * ∑ j ∈ s, (d j - shiftLevel j) * ‖u j‖^2) + ∑ j ∈ s, ‖u j‖^2 := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : c * d j ≤ b₀ * (level j : ℝ) + 1/2 * (d j - shiftLevel j) + 1 := by
      have h₁ := mul_le_mul_of_nonneg_right hb.slope (Nat.cast_nonneg (α := ℝ) (level j))
      have h₂ := mul_le_mul_of_nonneg_right hhalf (sub_nonneg.mpr (hd j))
      unfold shiftLevel at *
      linarith only [h₁,h₂,hhalf]
    linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg ‖u j‖)]
  linarith only [hi,hl,hb.floor s u]

/-- One relative smallness threshold ensures both uniform graph estimates
and the full finite-section form inequality. -/
theorem section_criterion (n r w h : ℕ) (hw : r ≤ w) (hL : 0 ≤ L)
    (hc : 0 < c) (hhalf : c ≤ 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {σ : Fin n → ℂ} {B b₀ a G : ℝ} {K T : Entries n}
      {d : Occupation n → ℝ}, BandBounds σ r c B b₀ K → WeightControl r a L G d →
      FittedEntries r w δ T (reference b₀ K) d →
      SectionControl r w h c B L T (reference b₀ K) d := by
  obtain ⟨δ,hδ,hab⟩ := finiteMatrixForm_absorb n w
  obtain ⟨t,ht,hreg⟩ := regularThrough_of_small_entries n r w h hL hc
  let e := min 1 (min δ t)
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨e,he,?_⟩
  intro σ B b₀ a G K T d hb hd hf
  have hB := (hc.le.trans hb.slope).trans hb.slope_le
  have hs := hf.support hb.matrix hw
  have hs' := translateEntries_shift 1 hs
  have hentry := hf.bound hd.lower hB (min_le_left _ _) (hb.reference_entry hc)
  have hlower (s : Finset (Occupation n)) (u : Occupation n → ℂ) :=
    section_lower (T := T) hhalf hb hd.lower s u
      (hab (d-shiftLevel) (fun j => sub_nonneg.mpr (hd.lower j)) _
        (hf.error_hermitian (hb.matrix.reference_hermitian b₀)) hf.error_shift
        (fun i j => (hf.relative i j).trans (mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans (min_le_left _ _)) (sub_nonneg.mpr (hd.lower j)))) s u)
  refine ⟨hs,hentry,hf.exact_on,fun s u => (hlower s u).1,
    ⟨translateEntries_hermitian 1 hf.hermitian,(sparse_of_shift hs').col,hd.one,hc,by positivity,
      Real.exp_nonneg _,?_,fun i j hij => (hs' i j hij).ratio hd.one hd.steps hL,
      fun s u => (hlower s u).2⟩,hreg d hd.one hd.steps _ ?_ _ hs' ?_⟩
  · have hh := translateEntries_bound 1 hentry hd.one
    rwa [abs_one,show B+2+1 = B+3 by ring] at hh
  · intro j hj
    rw [hd.band j hj,show shiftLevel j = 1 + (level j : ℝ) from rfl]
    exact add_le_add le_rfl (Nat.cast_le.mpr hj)
  · intro i j hij hj
    exact (hf.off_band hb.matrix he.le i j hij hj).trans
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (zero_le_one.trans (hd.one j)))

end QG.Oscillator
