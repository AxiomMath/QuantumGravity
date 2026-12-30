import QG.Scalar.Laboratory.Controls.WorkingSpecies
import QG.Boson.AmpSpace

/-! Symplectic elimination in the actual one-particle plane. The
projection preserves scalar versus tensor species and the two
opposite reflection parities separately. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory.WorkingPlane

open ScalarModel Boson
open private QG.Scalar.Laboratory.pair_zero_scalar_tensor from QG.Scalar.Laboratory.Controls.WorkingSpecies
open private QG.Scalar.Laboratory.amplitude_finset_sum QG.Scalar.Laboratory.pair_finset_sum QG.Scalar.Laboratory.self_pair_im_zero
  from QG.Scalar.Laboratory.Controls.WorkingCorrection

set_option autoImplicit false

/-- True denotes a tensor slot, false a scalar slot. -/
def species (t : Bool) : Submodule ℂ Amp where
  carrier := {f | if t then TensorOnly f else ScalarOnly f}
  zero_mem' := by cases t <;> simp [TensorOnly, ScalarOnly]
  add_mem' := by
    intro f g hf hg
    cases t
    · change ScalarOnly f at hf
      change ScalarOnly g at hg
      change ScalarOnly (f + g)
      filter_upwards [hf, hg] with k h₁ h₂ i j
      simp [h₁, h₂]
    · change TensorOnly f at hf
      change TensorOnly g at hg
      change TensorOnly (f + g)
      filter_upwards [hf, hg] with k h₁ h₂
      simp [h₁, h₂]
  smul_mem' := by
    intro a f hf
    cases t
    · change ScalarOnly f at hf
      change ScalarOnly (a • f)
      filter_upwards [hf] with k h i j
      simp [h]
    · change TensorOnly f at hf
      change TensorOnly (a • f)
      filter_upwards [hf] with k h
      simp [h]

def skew (f g : Amp) : ℝ := 2 * (pairAmp f g).im

variable {f g u : Amp}

theorem skew_swap (f g : Amp) : skew f g = -skew g f := by
  rw [skew, skew, ← pair_conj, Complex.conj_im]
  ring

theorem skew_smul (r : ℝ) (f g : Amp) : skew f (r • g) = r * skew f g := by
  rw [skew, ← Complex.coe_smul, pair_smul_right, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, skew]
  ring

theorem skew_sub (hf : Amplitude f) (hg : Amplitude g) (hu : Amplitude u) :
    skew f (g - u) = skew f g - skew f u := by
  rw [sub_eq_add_neg, skew, pair_add_right hg (amplitude_neg hu) hf, ← neg_one_smul ℂ u,
    pair_smul_right, neg_one_mul, Complex.add_im, Complex.neg_im, skew, skew]
  ring

theorem skew_opposite {s t : Bool} (hs : s ≠ t) (hf : f ∈ species s) (hg : g ∈ species t) :
    skew f g = 0 := by
  cases s <;> cases t
  · exact (hs rfl).elim
  · rw [skew, QG.Scalar.Laboratory.pair_zero_scalar_tensor hf hg]; simp
  · rw [skew_swap, skew, QG.Scalar.Laboratory.pair_zero_scalar_tensor hg hf]; simp
  · exact (hs rfl).elim

def reflection : Amp →ₗ[ℝ] Amp where
  toFun := realMate
  map_add' := mate_add_apply
  map_smul' r v := by
    change realMate (r • v) = r • realMate v
    rw [← Complex.coe_smul, mate_smul_apply, Complex.conj_ofReal, Complex.coe_smul]

theorem reflection_I (f : Amp) :
    reflection (Complex.I • f) = -(Complex.I • reflection f) := by
  change realMate _ = -(Complex.I • realMate f)
  rw [mate_smul_apply, Complex.conj_I, neg_smul]

structure Axes (ι : Type) [Fintype ι] where
  q : ι → Amp
  p : ι → Amp
  pairs : Shift q p
  kind : ∀ i, ∃ t, q i ∈ species t ∧ p i ∈ species t
  negative : ∀ i, reflection (q i) = -q i
  positive : ∀ i, reflection (p i) = p i

variable {ι : Type} [Fintype ι] (P : Axes ι)

namespace Axes

def plane : Submodule ℝ Amp := Submodule.span ℝ (Set.range P.q ∪ Set.range P.p)

theorem q_mem (i : ι) : P.q i ∈ P.plane := Submodule.subset_span (Or.inl ⟨i, rfl⟩)
theorem p_mem (i : ι) : P.p i ∈ P.plane := Submodule.subset_span (Or.inr ⟨i, rfl⟩)

def project (f : Amp) : Amp :=
  ∑ i, (skew f (P.p i) • P.q i + skew (P.q i) f • P.p i)

theorem project_mem (f : Amp) : P.project f ∈ P.plane :=
  P.plane.sum_mem fun i _ => P.plane.add_mem (P.plane.smul_mem _ (P.q_mem i))
    (P.plane.smul_mem _ (P.p_mem i))

private theorem term_valid (f : Amp) (i : ι) :
    Amplitude (skew f (P.p i) • P.q i + skew (P.q i) f • P.p i) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  exact amplitude_add (amplitude_smul _ (P.pairs.1 i).1) (amplitude_smul _ (P.pairs.1 i).2)

theorem project_valid (f : Amp) : Amplitude (P.project f) :=
  QG.Scalar.Laboratory.amplitude_finset_sum _ _ fun i _ => P.term_valid f i

theorem project_kind {t : Bool} (hf : f ∈ species t) : P.project f ∈ species t := by
  apply Submodule.sum_mem
  intro i _
  obtain ⟨s, hq, hp⟩ := P.kind i
  by_cases e : t = s
  · subst s
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    exact (species t).add_mem ((species t).smul_mem _ hq) ((species t).smul_mem _ hp)
  rw [skew_opposite e hf hp, skew_opposite (Ne.symm e) hq hf, zero_smul, zero_smul, zero_add]
  exact (species t).zero_mem

theorem project_negative (h : reflection f = -f) : reflection (P.project f) = -P.project f := by
  rw [project, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h₀ := QG.Scalar.Laboratory.self_pair_im_zero (-1) (Or.inr rfl) (a := P.q i) (b := f)
    (by rw [neg_one_smul]; exact P.negative i) (by rw [neg_one_smul]; exact h)
  have he : skew (P.q i) f = 0 := by rw [skew, h₀, mul_zero]
  rw [he, zero_smul, add_zero, map_smul, P.negative, smul_neg]

theorem project_positive (h : reflection f = f) : reflection (P.project f) = P.project f := by
  rw [project, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h₀ := QG.Scalar.Laboratory.self_pair_im_zero 1 (Or.inl rfl) (a := f) (b := P.p i)
    (by rw [one_smul]; exact h) (by rw [one_smul]; exact P.positive i)
  have he : skew f (P.p i) = 0 := by rw [skew, h₀, mul_zero]
  rw [he, zero_smul, zero_add, map_smul, P.positive]

theorem skew_project (hf : Amplitude f) (g : Amp) :
    skew f (P.project g) = ∑ i, (skew g (P.p i) * skew f (P.q i) +
      skew (P.q i) g * skew f (P.p i)) := by
  rw [skew, project, QG.Scalar.Laboratory.pair_finset_sum _ _ hf (fun i _ => P.term_valid g i),
    Complex.im_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.coe_smul, ← Complex.coe_smul,
    pair_add_right (amplitude_smul _ (P.pairs.1 i).1) (amplitude_smul _ (P.pairs.1 i).2) hf,
    pair_smul_right, pair_smul_right, Complex.add_im]
  simp only [skew, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

def residual (f : Amp) : Amp := f - P.project f

theorem residual_valid (hf : Amplitude f) : Amplitude (P.residual f) :=
  amplitude_sub hf (P.project_valid f)

def orthogonal (f : Amp) : Prop := ∀ i, skew f (P.q i) = 0 ∧ skew f (P.p i) = 0

theorem residual_orthogonal (hf : Amplitude f) : P.orthogonal (P.residual f) := by
  intro i
  have hqp (i j : ι) : skew (P.q i) (P.p j) = if i = j then 1 else 0 :=
    (P.pairs.2 i j).2.2
  have hqq (j : ι) : skew (P.q i) (P.q j) = 0 := by rw [skew, (P.pairs.2 i j).1, mul_zero]
  have hpp (j : ι) : skew (P.p i) (P.p j) = 0 := by rw [skew, (P.pairs.2 i j).2.1, mul_zero]
  have hpq (j : ι) : skew (P.p i) (P.q j) = -(if j = i then 1 else 0) := by
    rw [skew_swap, hqp]
  constructor
  · rw [skew_swap, residual, skew_sub (P.pairs.1 i).1 hf (P.project_valid f),
      P.skew_project (P.pairs.1 i).1]
    simp [hqq, hqp]
  · rw [skew_swap, residual, skew_sub (P.pairs.1 i).2 hf (P.project_valid f),
      P.skew_project (P.pairs.1 i).2, skew_swap (P.p i) f]
    simp [hpp, hpq]

theorem skew_residual (hf : Amplitude f) (h : P.orthogonal f) (hg : Amplitude g) :
    skew f (P.residual g) = skew f g := by
  rw [residual, skew_sub hf hg (P.project_valid _), P.skew_project hf]
  simp [fun i => (h i).1, fun i => (h i).2]

end Axes
end QG.Scalar.Measurements.Laboratory.WorkingPlane
