import QG.Approximation.Symbols.Centers

/-! A polygon supplies both the phase probes and the directions at which the data are read. Separation concerns the whole assignment of tags to slots, repetitions included. -/

noncomputable section
open Set Finset NormedSpace
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

variable {n g s a b : ℕ}

def Identifies (B : ℝ) (p : Momenta n) :=
  ∀ k : Momenta n, gram k = gram p → ∀ σ : Fin n → Fin n,
    (∀ i, ComparableRadii B (p (σ i)) (k i)) →
    (∀ i, OverLine (k i) (p (σ i))) → σ = id

structure Arrangement (a b n : ℕ) where
  center : Momenta n
  probe : Fin n → Fin n
  power : Fin n → ℕ
  sum_zero : ∑ i, center i = 0
  nonzero : ∀ i, center i ≠ 0
  transverse : ∀ i, ¬OverLine (center (probe i)) (center i)
  unique : Identifies (2 * outerSpan a b) center

theorem gram_norm {k p : Momenta n} (h : gram k = gram p) (i : Fin n) :
    ‖k i‖ = ‖p i‖ := by
  have he := congrFun h (i,i)
  simp only [gram,real_inner_self_eq_norm_sq,neg_inj] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem line_sign {x y : Space3} (hy : y ≠ 0) (hne : ‖x‖ = ‖y‖) (h : OverLine x y) :
    x = y ∨ x = -y := by
  obtain ⟨r,rfl⟩ := h
  rw [norm_smul,Real.norm_eq_abs] at hne
  have hr : |r| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hy)
    (hne.trans (one_mul _).symm)
  rcases eq_or_eq_neg_of_abs_eq hr with h|h <;> simp [h]

namespace Arrangement
variable (P : Arrangement a b n) (D : Direction) (c : Constants) (A : ℕ)
  (z : Grid n g s)

def tag (i : Fin n) :=
  baseTag a b (P.nonzero i) (P.power i) (z i) (P.center (P.probe i))

def narrowTag (δ : ℝ) (i : Fin n) : Columns g s :=
  ((Profile.radial (P.power i) ‖P.center i‖).narrow δ (P.center i)).column
    (spans_pos a b) (P.nonzero i) (P.center (P.probe i)) (z i).column

def additions (δ : ℝ) := ∑ i, P.narrowTag z δ i

theorem tag_annular (i : Fin n) : Annular (P.tag z i) :=
  Profile.annular _ _ _ _ (z i)

theorem additions_annular (δ : ℝ) : Annular (P.additions z δ) :=
  Annular.sum _ fun i => Profile.annular _ _ _ _ (z i)

def constant := ∏ i, centralFactor c A (z i).field (P.center i) (P.center (P.probe i))

theorem constant_ne : P.constant c A z ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => central_nonzero _ _ _ (P.nonzero i) (P.transverse i))

def output (y : Grid n g s) (θ : Box a b) (k : Momenta n) : ℂ :=
  ∏ i, amplitude c (z i).field (k i) (k (P.probe i))
    (ideal D A (P.tag z i) (z i).field (y i) (θ,k i))

def represents (u : C(Box a b,ℝ)) :=
  ∀ θ, u θ = ∏ i, reading D (z i).field (P.center i) θ ^ P.power i

theorem output_center {u : C(Box a b,ℝ)} (hu : P.represents D z u)
    (y : Grid n g s) (θ : Box a b) (k : Momenta n)
    (hk : ∀ i, k i = P.center i ∨ k i = -P.center i) :
    P.output D c A z y θ k = ↑(P.constant c A z * datum z u y θ) := by
  have he (i : Fin n) := amplitude_center D c A (P.nonzero i) (P.power i) (z i) (y i) θ
    (P.center (P.probe i)) (k i) (k (P.probe i)) (hk i) (hk (P.probe i))
  unfold output tag
  simp_rw [he]
  by_cases hy : y = z
  · subst y
    simp only [ite_true,datum_same,hu θ,constant,prod_mul_distrib,Complex.ofReal_mul,
      Complex.ofReal_prod]
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ z i := Function.ne_iff.mp hy
  rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),datum_other hy,ContinuousMap.zero_apply,
    mul_zero,Complex.ofReal_zero]

theorem output_continuous (y : Grid n g s) :
    Continuous fun x : Box a b × Momenta n => P.output D c A z y x.1 x.2 := by
  refine continuous_finsetProd _ fun i _ => continuous_amplitude c (z i).field
    ((continuous_apply i).comp continuous_snd)
    ((continuous_apply (P.probe i)).comp continuous_snd) ?_
  have h := ((P.tag_annular z i).continuous (a := a) (b := b) D A (z i).field (y i)).comp
    ((continuous_fst (Y := Momenta n)).prodMk ((continuous_apply i).comp continuous_snd))
  simpa only [Function.comp_def] using h

end Arrangement
end QG.Approximation
