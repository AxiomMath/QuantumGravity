import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteWave
import QG.Scalar.Geometry.Spacetime.HarmonicScalarCauchy
import QG.Scalar.Geometry.Spacetime.ADMDerivatives

/-! Ordered coordinate differentiation on the exterior spacetime slab. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge Fields

open private d4_eventuallyEq_of_germ from QG.Scalar.Geometry.Spacetime.HarmonicScalarCauchy

/-- Apply a coordinate word with its first index on the outside. -/
def exteriorD4Word : List Index → Function4 → Function4
  | [], f => f
  | k :: L, f => d4 (exteriorD4Word L f) k

theorem exteriorD4Word_contDiffOn {O : Set Four} (hO : IsOpen O) {f : Function4}
    (L : List Index) (m : ℕ)
    (hf : ContDiffOn ℝ ((m + L.length : ℕ) : ℕ∞ω) f O) :
    ContDiffOn ℝ m (exteriorD4Word L f) O := by
  induction L generalizing m with
  | nil => simpa [exteriorD4Word] using hf
  | cons k L ih =>
    have ht : ContDiffOn ℝ (((m+1) + L.length : ℕ) : ℕ∞ω) f O := by
      rw [show m + 1 + L.length = m + (k :: L).length by simp only [List.length_cons]; omega]
      exact hf
    have hs := ih (m+1) ht
    have hs' : ContDiffOn ℝ ((m : ℕ∞ω) + 1) (exteriorD4Word L f) O := by
      exact_mod_cast hs
    exact contDiffOn_d4_of_succ hO hs' k

theorem exteriorD4Word_eventuallyEq {f g : Function4} {p : Four}
    (h : f =ᶠ[𝓝 p] g) (L : List Index) : exteriorD4Word L f =ᶠ[𝓝 p] exteriorD4Word L g := by
  induction L with
  | nil => exact h
  | cons k L ih => exact d4_eventuallyEq_of_germ ih k

/-- A coordinate derivative commutes to the front of any ordered word
through the differentiability order of that word. -/
theorem exteriorD4Word_d4_comm {O : Set Four} (hO : IsOpen O) {f : Function4}
    (L : List Index) (k : Index) (hf : ContDiffOn ℝ ((L.length + 1 : ℕ) : ℕ∞ω) f O)
    {p : Four} (hp : p ∈ O) :
    exteriorD4Word L (d4 f k) p = d4 (exteriorD4Word L f) k p := by
  induction L generalizing p with
  | nil => rfl
  | cons i L ih =>
    have hLow : ContDiffOn ℝ ((L.length + 1 : ℕ) : ℕ∞ω) f O := by
      apply hf.of_le
      exact_mod_cast (Nat.succ_le_succ (Nat.le_succ L.length))
    have he : exteriorD4Word L (d4 f k) =ᶠ[𝓝 p] d4 (exteriorD4Word L f) k :=
      (show ∀ᶠ q in 𝓝 p, q ∈ O from hO.mem_nhds hp).mono fun q hq => ih hLow hq
    have hTwo := exteriorD4Word_contDiffOn hO L 2
      (by
        rw [show 2 + L.length = (i :: L).length + 1 by simp only [List.length_cons]; omega]
        exact hf)
    exact ((d4_eventuallyEq_of_germ he i).eq_of_nhds).trans
      (ADM.d4_comm_at (hTwo.contDiffAt (hO.mem_nhds hp)) k i)

/-- The Leibniz list keeps multiplicities and preserves the order of
derivatives within either factor. -/
def exteriorDerivativeSplits : List Index → List (List Index × List Index)
  | [] => [([], [])]
  | k :: L => (exteriorDerivativeSplits L).map (fun p => (k :: p.1,p.2)) ++
      (exteriorDerivativeSplits L).map (fun p => (p.1,k :: p.2))

theorem exteriorDerivativeSplits_length {L : List Index} {p : List Index × List Index}
    (hp : p ∈ exteriorDerivativeSplits L) : p.1.length + p.2.length = L.length := by
  induction L generalizing p with
  | nil =>
    simp only [exteriorDerivativeSplits, List.mem_singleton] at hp
    subst p
    rfl
  | cons k L ih =>
    simp only [exteriorDerivativeSplits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩ <;> have he := ih hq <;>
      simp only [List.length_cons] <;> omega

private theorem d4_list_sum {α : Type*} (l : List α) {f : α → Function4} {p : Four}
    (h : ∀ i ∈ l, DifferentiableAt ℝ (f i) p) (k : Index) :
    d4 (fun q => (l.map fun i => f i q).sum) k p = (l.map fun i => d4 (f i) k p).sum := by
  induction l with
  | nil => simp [d4]
  | cons i l ih =>
    have hs (l : List α) (h : ∀ i ∈ l, DifferentiableAt ℝ (f i) p) :
        DifferentiableAt ℝ (fun q => (l.map fun i => f i q).sum) p := by
      induction l with
      | nil => exact differentiableAt_const _
      | cons j L ih =>
        simpa only [List.map_cons,List.sum_cons] using
          (h j List.mem_cons_self).fun_add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.sum_cons]
    have hF := (fun j hj => h j (List.mem_cons_of_mem i hj))
    unfold d4 at *
    rw [fderiv_fun_add (h i List.mem_cons_self) (hs l hF), add_apply]
    rw [ih hF]

/-- Leibniz' formula for the actual spacetime derivative, with no
unavailable regularity beyond the length of the word. -/
theorem exteriorD4Word_mul {O : Set Four} (hO : IsOpen O) {f g : Function4}
    (L : List Index) (hf : ContDiffOn ℝ (L.length : ℕ∞ω) f O)
    (hg : ContDiffOn ℝ (L.length : ℕ∞ω) g O) {p : Four} (hp : p ∈ O) :
    exteriorD4Word L (fun q => f q * g q) p =
      ((exteriorDerivativeSplits L).map fun w =>
        exteriorD4Word w.1 f p * exteriorD4Word w.2 g p).sum := by
  induction L generalizing p with
  | nil => simp [exteriorD4Word,exteriorDerivativeSplits]
  | cons k L ih =>
    have hfL : ContDiffOn ℝ (L.length : ℕ∞ω) f O :=
      hf.of_le (by exact_mod_cast (Nat.le_succ L.length))
    have hgL : ContDiffOn ℝ (L.length : ℕ∞ω) g O :=
      hg.of_le (by exact_mod_cast (Nat.le_succ L.length))
    have hGerm : exteriorD4Word L (fun q => f q * g q) =ᶠ[𝓝 p]
        fun q => ((exteriorDerivativeSplits L).map fun w =>
          exteriorD4Word w.1 f q * exteriorD4Word w.2 g q).sum :=
      (show ∀ᶠ q in 𝓝 p, q ∈ O from hO.mem_nhds hp).mono fun q hq => ih hfL hgL hq
    have hF (w : List Index × List Index) (hw : w ∈ exteriorDerivativeSplits L) :
        DifferentiableAt ℝ (exteriorD4Word w.1 f) p := by
      have hn := exteriorDerivativeSplits_length hw
      have ht : ContDiffOn ℝ ((1 + w.1.length : ℕ) : ℕ∞ω) f O := by
        apply hf.of_le
        exact_mod_cast (show 1 + w.1.length ≤ (k :: L).length by simp only [List.length_cons]; omega)
      exact ((exteriorD4Word_contDiffOn hO w.1 1 ht).contDiffAt
        (hO.mem_nhds hp)).differentiableAt one_ne_zero
    have hH (w : List Index × List Index) (hw : w ∈ exteriorDerivativeSplits L) :
        DifferentiableAt ℝ (exteriorD4Word w.2 g) p := by
      have hn := exteriorDerivativeSplits_length hw
      have ht : ContDiffOn ℝ ((1 + w.2.length : ℕ) : ℕ∞ω) g O := by
        apply hg.of_le
        exact_mod_cast (show 1 + w.2.length ≤ (k :: L).length by simp only [List.length_cons]; omega)
      exact ((exteriorD4Word_contDiffOn hO w.2 1 ht).contDiffAt
        (hO.mem_nhds hp)).differentiableAt one_ne_zero
    change d4 (exteriorD4Word L (fun q => f q * g q)) k p = _
    rw [(d4_eventuallyEq_of_germ hGerm k).eq_of_nhds]
    rw [d4_list_sum _ (f := fun w q => exteriorD4Word w.1 f q * exteriorD4Word w.2 g q)
      (fun w hw => (hF w hw).mul (hH w hw)) k]
    simp only [exteriorDerivativeSplits,List.map_append,List.map_map,List.sum_append]
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro w hw
    exact d4_mul (hF w hw) (hH w hw) k

end QG.Scalar.Geometry.AuxiliaryPrice
