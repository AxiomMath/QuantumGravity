import QG.Scalar.Scattering.Products.OrderedTensor
import QG.Scalar.Scattering.Products.OrderedGram
import QG.Scalar.Scattering.Products.SingleOperator

/-! Stability of time-uniform Gram bounds for ordered columns. -/

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

/-- The finite Gram bound for a family of columns on a subset of its inputs. -/
def OrderedBound {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Finset ι) (d : ℝ → (ι → Amp) → E) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ) (k : ℕ) (g : Fin k → ι → Amp) (z : Fin k → ℂ),
    (∀ i j, Amplitude (g i j)) →
    ‖∑ i, z i • d t (g i)‖ ^ 2 ≤ B ^ 2 *
      orderedForm (fun i l => ∏ j ∈ A, pairAmp (g i j) (g l j)) z

private theorem orderedForm_scale {κ : Type} [Fintype κ]
    (a : ℝ) (M : κ → κ → ℂ) (z : κ → ℂ) :
    orderedForm (fun i l => (a : ℂ) * M i l) z = a * orderedForm M z := by
  unfold orderedForm
  rw [← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

private theorem amplitudeGram_nonneg {ι κ : Type} [Fintype κ] (A : Finset ι)
    (g : κ → ι → Amp) (z : κ → ℂ) (hg : ∀ i j, Amplitude (g i j)) :
    0 ≤ orderedForm (fun i l => ∏ j ∈ A, pairAmp (g i j) (g l j)) z := by
  simpa only [ampLp_inner (hg _ _) (hg _ _)] using
    orderedForm_nonneg (V := fun _ => RealFrameAmbient) A (fun j i => ampLp (g i j)) z

private theorem norm_sq_le_iff {E : Type} [NormedAddCommGroup E] (v : E)
    {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) :
    ‖v‖ ^ 2 ≤ b ^ 2 * a ↔ ‖v‖ ≤ b * Real.sqrt a := by
  simpa only [mul_pow, Real.sq_sqrt ha] using
    sq_le_sq₀ (norm_nonneg v) (mul_nonneg hb (Real.sqrt_nonneg a))

namespace OrderedBound

variable {ι E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Tensoring columns on disjoint input sets preserves the Gram bound. -/
theorem tensor [DecidableEq ι] {A B : Finset ι} {d : ℝ → (ι → Amp) → E}
    {d' : ℝ → (ι → Amp) → F} (h : OrderedBound A d) (h' : OrderedBound B d')
    (hd : Disjoint A B) :
    OrderedBound (A ∪ B) (fun t g => orderedPure (d t g) (d' t g)) := by
  obtain ⟨C, hC, hA⟩ := h
  obtain ⟨D, hD, hB⟩ := h'
  refine ⟨C * D, mul_nonneg hC hD, fun t k g z hg => ?_⟩
  let M (i l : Fin k) := ∏ j ∈ A, pairAmp (g i j) (g l j)
  let N (i l : Fin k) := ∏ j ∈ B, pairAmp (g i j) (g l j)
  let p (i : Fin k) := d t (g i)
  let q (i : Fin k) := d' t (g i)
  have hp : OrderedGramLE (fun i l => ⟪p i, p l⟫_ℂ)
      (fun i l => ((C ^ 2 : ℝ) : ℂ) * M i l) := by
    intro a
    rw [orderedForm_inner, orderedForm_scale]
    exact hA t k g a hg
  have hq : OrderedGramLE (fun i l => ⟪q i, q l⟫_ℂ)
      (fun i l => ((D ^ 2 : ℝ) : ℂ) * N i l) := by
    intro a
    rw [orderedForm_inner, orderedForm_scale]
    exact hB t k g a hg
  have hqM : OrderedGramLE (fun i l => ⟪q i, q l⟫_ℂ * M i l)
      (fun i l => ((D ^ 2 : ℝ) : ℂ) * N i l * M i l) := by
    simpa only [M, ampLp_inner (hg _ _) (hg _ _)] using
      hq.mul_prod_inner (V := fun _ => RealFrameAmbient) A (fun j i => ampLp (g i j))
  change ‖∑ i, z i • orderedPure (p i) (q i)‖ ^ 2 ≤ _
  rw [← orderedForm_inner]
  simp only [orderedPure_inner]
  calc
    _ ≤ orderedForm (fun i l => ((C ^ 2 : ℝ) : ℂ) * M i l * ⟪q i, q l⟫_ℂ) z :=
      hp.mul_inner q z
    _ = C ^ 2 * orderedForm (fun i l => ⟪q i, q l⟫_ℂ * M i l) z := by
      rw [← orderedForm_scale]
      apply congrArg (fun K => orderedForm K z)
      funext i l
      ring
    _ ≤ C ^ 2 * orderedForm (fun i l => ((D ^ 2 : ℝ) : ℂ) * N i l * M i l) z :=
      mul_le_mul_of_nonneg_left (hqM z) (sq_nonneg C)
    _ = _ := by
      have hUnion (i l : Fin k) :
          N i l * M i l = ∏ j ∈ A ∪ B, pairAmp (g i j) (g l j) := by
        rw [Finset.prod_union hd, mul_comm]
      simp_rw [mul_assoc, hUnion, orderedForm_scale, mul_pow]
      ring

/-- Applying a fixed bounded operator preserves the uniform Gram bound. -/
theorem map {A : Finset ι} {d : ℝ → (ι → Amp) → E} (h : OrderedBound A d) (T : E →L[ℂ] F) :
    OrderedBound A (fun t g => T (d t g)) := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨‖T‖ * B, mul_nonneg (norm_nonneg _) hB, fun t k g z hg => ?_⟩
  have hSum : (∑ i, z i • T (d t (g i))) = T (∑ i, z i • d t (g i)) := by
    rw [map_sum]
    simp only [map_smul]
  rw [hSum]
  calc
    _ ≤ (‖T‖ * ‖∑ i, z i • d t (g i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
    _ = ‖T‖ ^ 2 * ‖∑ i, z i • d t (g i)‖ ^ 2 := mul_pow _ _ _
    _ ≤ ‖T‖ ^ 2 * (B ^ 2 * orderedForm (fun i l => ∏ j ∈ A, pairAmp (g i j) (g l j)) z) :=
      mul_le_mul_of_nonneg_left (h t k g z hg) (sq_nonneg _)
    _ = _ := by rw [mul_pow, mul_assoc]

/-- Two columns on the same input set can be added. -/
theorem add {A : Finset ι} {d d' : ℝ → (ι → Amp) → E}
    (h : OrderedBound A d) (h' : OrderedBound A d') :
    OrderedBound A (fun t g => d t g + d' t g) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C + D, add_nonneg hC hD, fun t k g z hg => ?_⟩
  let a := orderedForm (fun i l => ∏ j ∈ A, pairAmp (g i j) (g l j)) z
  let u := ∑ i, z i • d t (g i)
  let v := ∑ i, z i • d' t (g i)
  have ha : 0 ≤ a := amplitudeGram_nonneg A g z hg
  have hu := (norm_sq_le_iff u hC ha).mp (h t k g z hg)
  have hv := (norm_sq_le_iff v hD ha).mp (h' t k g z hg)
  simp only [smul_add, Finset.sum_add_distrib]
  exact (norm_sq_le_iff (u + v) (add_nonneg hC hD) ha).mpr
    ((norm_add_le u v).trans ((add_le_add hu hv).trans_eq (add_mul _ _ _).symm))

/-- Agreement on physical inputs preserves the bound. -/
theorem congr {A : Finset ι} {d d' : ℝ → (ι → Amp) → E} (h : OrderedBound A d)
    (he : ∀ t g, (∀ i, Amplitude (g i)) → d t g = d' t g) : OrderedBound A d' := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun t k g z hg => ?_⟩
  have hSum : (∑ i, z i • d t (g i)) = ∑ i, z i • d' t (g i) :=
    Finset.sum_congr rfl fun i _ => congrArg (z i • ·) (he t (g i) (hg i))
  rw [← hSum]
  exact h t k g z hg

/-- A finite sum of columns on the same input set has a uniform bound. -/
theorem sum {κ : Type} {A : Finset ι} {d : κ → ℝ → (ι → Amp) → E}
    (I : Finset κ) (h : ∀ a ∈ I, OrderedBound A (d a)) :
    OrderedBound A (fun t g => ∑ a ∈ I, d a t g) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩
  | @insert a I ha ih =>
      have hRest := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      exact ((h a (Finset.mem_insert_self _ _)).add hRest).congr fun t g _ => by
        rw [Finset.sum_insert ha]

/-- A uniformly bounded operator on the injected single gives the single-input bound. -/
theorem single {c : Constants} {x : Realized c} (p : Packets x) (i : ι)
    (U : ℝ → Op x.H) {B : ℝ} (hb : ∀ t, ‖U t‖ ≤ B) :
    OrderedBound {i} (fun t g => U t (p.single (g i))) := by
  refine ⟨B, (norm_nonneg (U 0)).trans (hb 0), fun t k g z hg => ?_⟩
  let u (a : Fin k) := p.single (g a i)
  have hInput : ‖∑ a, z a • u a‖ ^ 2 =
      orderedForm (fun a b => ∏ j ∈ ({i} : Finset ι), pairAmp (g a j) (g b j)) z := by
    rw [← orderedForm_inner]
    simp only [u, Finset.prod_singleton, single_inner p (hg _ _) (hg _ _)]
  change ‖∑ a, z a • U t (u a)‖ ^ 2 ≤ _
  have hSum : (∑ a, z a • U t (u a)) = U t (∑ a, z a • u a) := by
    rw [map_sum]
    simp only [map_smul]
  rw [hSum, ← hInput, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((U t).le_of_opNorm_le (hb t) _) 2

/-- A constant column has the bound for the empty product. -/
theorem empty (v : E) : OrderedBound (∅ : Finset ι) (fun _ _ => v) := by
  refine ⟨‖v‖, norm_nonneg _, fun _ k _ z _ => ?_⟩
  rw [← orderedForm_inner (fun _ : Fin k => v) z, ← orderedForm_scale]
  simp only [Finset.prod_empty, mul_one, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  exact le_rfl

end OrderedBound

end QG.Scalar.Scattering
