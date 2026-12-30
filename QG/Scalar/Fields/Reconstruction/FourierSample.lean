import QG.ScalarModel.MetricRead
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Uniform approximation of continuous functions of the finite samples. -/

noncomputable section
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel

variable {n : ℕ} {a : Sampling n}

private def samplePhase (v u : SampleSpace a) : ℝ :=
  ∑ j, ∑ k, v j k * u j k

private def sampleTerm (p : ℂ × SampleSpace a) (u : SampleSpace a) : ℂ :=
  p.1 * cis (samplePhase p.2 u)

private theorem samplePhase_add (v w u : SampleSpace a) :
    samplePhase (v + w) u = samplePhase v u + samplePhase w u := by
  simp only [samplePhase, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem samplePhase_neg (v u : SampleSpace a) :
    samplePhase (-v) u = -samplePhase v u := by
  simp only [samplePhase, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem sampleTerm_mul (p q : ℂ × SampleSpace a) (u : SampleSpace a) :
    sampleTerm (p.1 * q.1, p.2 + q.2) u = sampleTerm p u * sampleTerm q u := by
  simp only [sampleTerm, samplePhase_add, cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem sampleTerm_star (p : ℂ × SampleSpace a) (u : SampleSpace a) :
    sampleTerm (conj p.1, -p.2) u = conj (sampleTerm p u) := by
  simp only [sampleTerm, samplePhase_neg, cis, map_mul, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]

private theorem read_cons (p : ℂ × SampleSpace a) (P : PolynomialRead a) (u : SampleSpace a) :
    FourierRead (p :: P) u = sampleTerm p u + FourierRead P u := rfl

private theorem read_append (P Q : PolynomialRead a) (u : SampleSpace a) :
    FourierRead (P ++ Q) u = FourierRead P u + FourierRead Q u := by
  simp only [FourierRead, List.map_append, List.sum_append]

private theorem read_const (c : ℂ) (u : SampleSpace a) :
    FourierRead [(c, 0)] u = c := by
  simp [FourierRead, cis]

private theorem read_mul_term (p : ℂ × SampleSpace a) (Q : PolynomialRead a) (u : SampleSpace a) :
    FourierRead (Q.map fun q => (p.1 * q.1, p.2 + q.2)) u =
      sampleTerm p u * FourierRead Q u := by
  induction Q with
  | nil => simp [FourierRead]
  | cons q Q ih => simp only [List.map_cons, read_cons, sampleTerm_mul, ih, mul_add]

private theorem read_mul (P Q : PolynomialRead a) (u : SampleSpace a) :
    FourierRead (P.flatMap fun p => Q.map fun q => (p.1 * q.1, p.2 + q.2)) u =
      FourierRead P u * FourierRead Q u := by
  induction P with
  | nil => simp [FourierRead]
  | cons p P ih => simp only [List.flatMap_cons, read_append, read_mul_term, read_cons, ih, add_mul]

private theorem read_star (P : PolynomialRead a) (u : SampleSpace a) :
    FourierRead (P.map fun p => (conj p.1, -p.2)) u = conj (FourierRead P u) := by
  induction P with
  | nil => simp [FourierRead]
  | cons p P ih => simp only [List.map_cons, read_cons, sampleTerm_star, ih, map_add]

private def sampleAlgebra (K : Set (SampleSpace a)) : StarSubalgebra ℂ C(K, ℂ) where
  carrier := {f | ∃ P : PolynomialRead a, ∀ u : K, FourierRead (a := a) P u = f u}
  zero_mem' := ⟨[], fun u => by simp [FourierRead]⟩
  one_mem' := ⟨[(1, 0)], fun u => by
    rw [ContinuousMap.one_apply]
    exact read_const (a := a) 1 u.val⟩
  add_mem' := by
    rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P ++ Q, fun u => by rw [read_append, hP u, hQ u]; rfl⟩
  mul_mem' := by
    rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P.flatMap (fun p => Q.map fun q => (p.1 * q.1, p.2 + q.2)),
      fun u => by rw [read_mul, hP u, hQ u]; rfl⟩
  algebraMap_mem' c := ⟨[(c, 0)], fun u => by
    rw [algebraMap_apply, smul_eq_mul, mul_one]
    exact read_const (a := a) c u.val⟩
  star_mem' := by
    rintro f ⟨P, hP⟩
    exact ⟨P.map (fun p => (conj p.1, -p.2)), fun u => by rw [read_star, hP u]; rfl⟩

private theorem sampleAlgebra_separates (K : Set (SampleSpace a)) :
    (sampleAlgebra K).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨j, k, hij⟩ : ∃ j k, x.val j k ≠ y.val j k := by
    by_contra! h
    exact hxy (Subtype.ext (funext fun j => funext (h j)))
  let t := Real.pi / (x.val j k - y.val j k)
  let v : SampleSpace a := fun i l => if i = j then if l = k then t else 0 else 0
  have hv (u : SampleSpace a) : samplePhase v u = t * u j k := by
    simp [samplePhase, v, ite_mul, Finset.sum_ite_irrel]
  have hcoord : Continuous (fun u : K => u.val j k) :=
    (continuous_apply k).comp ((continuous_apply j).comp continuous_subtype_val)
  let f : C(K, ℂ) := ⟨fun u => cis (t * u.val j k), Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hcoord)))⟩
  refine ⟨f, ⟨f, ?_, rfl⟩, ?_⟩
  · exact ⟨[(1, v)], fun u => by
      change FourierRead (a := a) [(1, v)] u.val = cis (t * u.val j k)
      simp only [read_cons, sampleTerm, hv, one_mul]
      simp [FourierRead]⟩
  · have h : t * x.val j k = t * y.val j k + Real.pi := by
      have ht : t * (x.val j k - y.val j k) = Real.pi :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hij)
      linarith only [ht]
    change cis (t * x.val j k) ≠ cis (t * y.val j k)
    rw [h]
    simp only [cis, Complex.ofReal_add, mul_add, mul_comm Complex.I (↑Real.pi : ℂ),
      Complex.exp_add_pi_mul_I]
    exact fun he => Complex.exp_ne_zero _ (CharZero.neg_eq_self_iff.mp he)

theorem fourier_sample_approx {K : Set (SampleSpace a)} (hK : IsCompact K)
    (F : SampleSpace a → ℝ) (hF : ContinuousOn F K) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : PolynomialRead a, ∀ u ∈ K, ‖FourierRead P u - F u‖ ≤ ε := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : C(K, ℂ) :=
    ⟨fun u => ↑(F u), Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp hF)⟩
  have hd := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (sampleAlgebra K) (sampleAlgebra_separates K)
  have hf : f ∈ closure (sampleAlgebra K : Set C(K, ℂ)) := by
    change f ∈ (sampleAlgebra K).topologicalClosure
    rw [hd]
    trivial
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨P, hP⟩ := hg
  refine ⟨P, fun u hu => ?_⟩
  have hpoint := (ContinuousMap.dist_apply_le_dist (f := f) (g := g) ⟨u, hu⟩).trans hdist.le
  rw [dist_comm, dist_eq_norm, ← hP ⟨u, hu⟩] at hpoint
  exact hpoint

end QG.Scalar.Fields
