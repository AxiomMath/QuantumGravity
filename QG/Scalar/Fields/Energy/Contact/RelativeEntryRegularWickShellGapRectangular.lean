import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellDerivativeAffine
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Replicate

/-! Fréchet derivative bounds supply the mixed derivatives on closed cubes. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

private abbrev SmoothCube (d : ℕ) :=
  {f : (Fin d → ℝ) → ℂ // ContDiff ℝ ∞ f}

private def wickShell_coord {d : ℕ} (i : Fin d) : Fin d → ℝ :=
  Pi.single i 1

private def wickShell_partial {d : ℕ} (i : Fin d) (f : SmoothCube d) : SmoothCube d :=
  ⟨fun x => fderiv ℝ f.val x (wickShell_coord i),
    (f.property.fderiv_right (by simp)).clm_apply contDiff_const⟩

private theorem wickShell_partial_fderiv {d : ℕ} (i : Fin d) (f : SmoothCube d)
    (x : Fin d → ℝ) :
    fderiv ℝ (wickShell_partial i f).val x =
      (fderiv ℝ (fderiv ℝ f.val) x).flip (wickShell_coord i) := by
  have h := ((f.property.fderiv_right (by simp : 1 + 1 ≤ (∞ : ℕ∞ω))).differentiable
    (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const (x := x) (wickShell_coord i))
  simpa [wickShell_partial] using h.fderiv

private instance {d : ℕ} : LeftCommutative (@wickShell_partial d) where
  left_comm i j f := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (wickShell_partial j f).val x (wickShell_coord i) =
      fderiv ℝ (wickShell_partial i f).val x (wickShell_coord j)
    rw [wickShell_partial_fderiv, wickShell_partial_fderiv]
    exact f.property.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private def wickShell_multi {d : ℕ} (a : Fin d → Fin 3) : Multiset (Fin d) :=
  ∑ i, Multiset.replicate (a i : ℕ) i

private theorem wickShell_multi_update {d : ℕ} (a : Fin d → Fin 3) (i : Fin d)
    (hi : (a i : ℕ) < 2) :
    wickShell_multi (Function.update a i ⟨(a i : ℕ)+1, by omega⟩) =
      i ::ₘ wickShell_multi a := by
  unfold wickShell_multi
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
  change (∑ j ∈ Finset.univ.erase i, Multiset.replicate
    (↑(Function.update a i ⟨(a i : ℕ)+1, by omega⟩ j)) j) +
    Multiset.replicate ((a i : ℕ)+1) i = _
  rw [Finset.sum_congr rfl (fun j hj =>
    congrArg (fun k : Fin 3 => Multiset.replicate (k : ℕ) j)
      (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)),
    Multiset.replicate_succ, Multiset.add_cons, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

private theorem wickShell_multi_card {d : ℕ} (a : Fin d → Fin 3) :
    (wickShell_multi a).card ≤ 2*d := by
  unfold wickShell_multi
  have hCard (t : Finset (Fin d)) :
      (∑ i ∈ t, Multiset.replicate (a i : ℕ) i).card = ∑ i ∈ t, (a i : ℕ) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => simp [Finset.sum_insert hi, ih]
  rw [hCard]
  calc
    _ ≤ ∑ _i : Fin d, (2 : ℕ) := Finset.sum_le_sum fun i _ => by omega
    _ = _ := by simp [Nat.mul_comm]

private theorem wickShell_fold_eq_fDeriv {d : ℕ} (f : SmoothCube d) (s : Multiset (Fin d)) :
    ∃ v : Fin s.card → (Fin d → ℝ), (∀ j, ‖v j‖ = 1) ∧
      (s.foldr wickShell_partial f).val = fun x => iteratedFDeriv ℝ s.card f.val x v := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    rfl
  | cons i s ih =>
    rw [Multiset.card_cons]
    obtain ⟨v, hv, heq⟩ := ih
    refine ⟨Fin.cons (wickShell_coord i) v, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [wickShell_coord, Pi.norm_single]
      · simpa only [Fin.cons_succ] using hv k
    · funext x
      rw [Multiset.foldr_cons]
      change fderiv ℝ (s.foldr wickShell_partial f).val x (wickShell_coord i) = _
      rw [heq, ((f.property.differentiable_iteratedFDeriv (m := s.card) (mod_cast ENat.natCast_lt_top s.card)) x).iteratedFDeriv_succ_apply_left']
      rw [Fin.tail_cons, Fin.cons_zero]

/-- Coordinate derivatives through twice per variable from a smooth
function on the cube chart. Mixed partials commute by (C^2) symmetry. -/
def relativeEntry_wickShell_rectangularOfSmooth {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) : WickShellRectangularDerivatives f := by
  let J (a : Fin d → Fin 3) := (wickShell_multi a).foldr wickShell_partial (⟨f,hf⟩ : SmoothCube d)
  refine ⟨fun a => (J a).val, ?_, fun a => (J a).property.continuous, ?_⟩
  · simp [J, wickShell_multi]
  · intro a i hi x t
    have hIndex : J (Function.update a i ⟨(a i : ℕ)+1, by omega⟩) =
        wickShell_partial i (J a) := by simp [J, wickShell_multi_update a i hi]
    rw [hIndex]
    exact (((J a).property.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_update x i t))

theorem relativeEntry_wickShell_rectangularOfSmooth_bound {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : Fin d → ℝ) (a : Fin d → Fin 3) {M : ℝ}
    (hM : ∀ i ≤ 2*d, ‖iteratedFDeriv ℝ i f x‖ ≤ M) :
    ‖(relativeEntry_wickShell_rectangularOfSmooth hf).jet a x‖ ≤ M := by
  obtain ⟨v,hv,hEq⟩ := wickShell_fold_eq_fDeriv ⟨f,hf⟩ (wickShell_multi a)
  change ‖((wickShell_multi a).foldr wickShell_partial ⟨f,hf⟩).val x‖ ≤ M
  rw [hEq]
  exact ((ContinuousMultilinearMap.le_opNorm _ v).trans_eq
    (by simp [hv])).trans (hM _ (wickShell_multi_card a))

theorem relativeEntry_wickShell_smoothCubeDecay {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ i ≤ 2*d, ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) →
      ‖iteratedFDeriv ℝ i f x‖ ≤ M)
    (n : Fin d → ℕ) :
    ‖relativeEntry_wickShellCubeCoeff f n‖ ≤
      (24 : ℝ)^d * M * ∏ j, relativeEntry_wickShellCosineWeight (n j) :=
  relativeEntry_wickShell_derivativeDecay (relativeEntry_wickShell_rectangularOfSmooth hf) hM
    (fun a x hx => relativeEntry_wickShell_rectangularOfSmooth_bound hf x a
      (fun i hi => hD i hi x hx)) n

end QG.Scalar.Fields
