import QG.Scalar.Scattering.Trees.Expansion.FastTreeCons
import QG.Scalar.Scattering.DatedPackets.DatedFlightMark

/-! Restore a free or marked label removed in the ordered recursion.
The order on the remaining labels can be chosen independently at
each step. -/

noncomputable section
open Finset Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

variable {c : Constants} {D : RareGapCut} {ι : Type} {n m r d : ℕ}

theorem FastTreeWalk.prepend {u : ℕ → ι → Sector n} {v : ℕ → ι → Sector m}
    {w : ℕ → ι → Sector r} (h : FastTreeWalk c D v d w) (g : FastTreeWalk c D u 0 v) :
    FastTreeWalk c D u d w := by
  induction h with
  | start => exact g
  | zero => exact .zero
  | add _ _ ih ih' => exact ih.add ih'
  | spin _ b ih => exact ih.spin b
  | perm _ σ ih => exact ih.perm σ
  | split _ V ih => exact ih.split V
  | join _ V ih => exact ih.join V
  | congr _ he ih => exact ih.congr he

/-- The source consists of precisely the labels in A. -/
def FastTreeLabels (c : Constants) (D : RareGapCut) (g : ℕ → ι → Fin n → Amp)
    (A : Finset (Fin n)) (d : ℕ) (v : ℕ → ι → Sector m) : Prop :=
  ∀ {r} (e : Fin r ≃ ↥A),
    FastTreeWalk c D (fun j a => productLabel (fun b => g j a (e b).val)) d v

namespace FastTreeLabels

variable {g : ℕ → ι → Fin n → Amp} {A : Finset (Fin n)} {i : Fin n}
  {v : ℕ → ι → Sector m}

/-- Prepend a chosen element to any enumeration of the erased set. -/
private def enumerated (hi : i ∈ A) (e : Fin r ≃ ↥(A.erase i)) :
    Fin (r+1) ≃ ↥A :=
  let f : Fin (r+1) → ↥A := Fin.cons ⟨i,hi⟩ fun b => ⟨(e b).val,mem_of_mem_erase (e b).property⟩
  Equiv.ofBijective f (by
    apply (Fintype.bijective_iff_surjective_and_card f).mpr
    constructor
    · rintro ⟨l,hl⟩
      by_cases h : l = i
      · subst l
        exact ⟨0,rfl⟩
      · let b := e.symm ⟨l,mem_erase.mpr ⟨h,hl⟩⟩
        exact ⟨b.succ,Subtype.ext (by simp [f,b])⟩
    · have h := Fintype.card_congr e
      simp only [Fintype.card_fin,Fintype.card_coe,card_erase_of_mem hi] at h ⊢
      have := card_pos.mpr ⟨_,hi⟩
      omega)

/-- The mark at the removed slot acts by a fixed spin multiplier. -/
theorem cons (h : FastTreeLabels c D g (A.erase i) d v) (hi : i ∈ A)
    (b : Component → ℂ) {f : ℕ → ι → Amp}
    (he : ∀ j a, (fun k l => b l * g j a i k l) =ᵐ[volume] f j a) :
    FastTreeLabels c D g A d (fun j a => fastTreeCons (f j a) (v j a)) := by
  intro r σ
  have hr := Fintype.card_congr σ
  simp only [Fintype.card_fin,Fintype.card_coe] at hr
  cases r with
  | zero => exact (card_pos.mpr ⟨_,hi⟩).ne hr |>.elim
  | succ r =>
    let e : Fin r ≃ ↥(A.erase i) := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_coe,card_erase_of_mem hi]; omega)
    let p := σ.trans (enumerated hi e).symm
    let U (j : ℕ) (a : ι) := productLabel fun l => g j a (σ l).val
    have hu : FastTreeWalk c D U 0 U := .start
    refine ((h e).cons f).prepend (((hu.perm p).spin (fun s => b (s 0))).congr ?_)
    intro j a
    have ht : ∀ᵐ k : Shell (r+1) ∂volume, (fun l => b l * g j a i (k 0) l) = f j a (k 0) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (r+1) =>
        (volume : Measure Space3)) 0).ae (he j a)
    filter_upwards [ht] with k hk
    funext s
    have ep : (∏ l, g j a (σ l).val ((k ∘ p) l) ((s ∘ p) l)) =
        ∏ l, g j a (enumerated hi e l).val (k l) (s l) := by
      rw [← Equiv.prod_comp p.symm (fun l => g j a (σ l).val ((k ∘ p) l) ((s ∘ p) l))]
      simp [p]
    simp only [fastTreeSpin,fastTreePerm,U,productLabel,ep,fastTreeCons,
      Fin.prod_univ_succ,enumerated,Equiv.ofBijective_apply,Fin.cons_zero,Fin.cons_succ]
    rw [← mul_assoc,congrFun hk (s 0)]
    rfl

theorem univ (h : FastTreeLabels c D g Finset.univ d v) :
    FastTreeWalk c D (fun j a => productLabel (g j a)) d v :=
  h (r := n) ⟨(fun i => ⟨i,mem_univ i⟩), Subtype.val,fun _ => rfl,fun _ => rfl⟩

end FastTreeLabels

end QG.Scalar.Scattering
