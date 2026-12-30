import QG.Canonical.BlackHoles.CompactModes
import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.ScalarModel.BlackHoles.Listen

/-! The exact localized matrix units of a compact installation generate
the full number factor, retaining the original field multiplicity. -/

noncomputable section

open Filter
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records

namespace QG.Scalar.Evaporation.InstalledArrayFactor

private abbrev One := Hilbert.mk ℂ

abbrev Number (α : Type) [Countable α] := joint One α

def number {α : Type} [Countable α] (i : α) : (Number α).E := lp.single 2 i 1

theorem number_norm {α : Type} [Countable α] (i : α) : ‖number i‖ = 1 := by
  rw [number, lp.norm_single (p := 2) (by norm_num)]
  exact norm_one

private theorem number_inner {α : Type} [Countable α] (i j : α) :
    ⟪number i, number j⟫_ℂ = if i = j then 1 else 0 := by
  rw [number, number, lp.inner_single_left, lp.single_apply]
  by_cases h : i = j <;> simp [h]

private theorem splitNumberTotal {H X : Hilbert} {α : Type} [Countable α]
    (J : Split H (Number α) X) :
    Total (fun p : α × H.E => J.pair p.2 (number p.1)) := by
  let S := Submodule.span ℂ (Set.range fun p : α × H.E => J.pair p.2 (number p.1))
  apply (totalSpan _).mpr
  change Dense (S : Set X.E)
  rw [← dense_closure]
  apply (totalSpan _).mp (pairTotal J) |>.mono
  rw [← Submodule.topologicalClosure_coe]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u,z⟩,rfl⟩
  let D := pairWith (swapLegs J) u
  have h (i : α) : (lp.single 2 i (z i) : (Number α).E) = (z i) • number i := by
    apply lp.ext
    funext j
    by_cases e : j = i <;> simp [number, lp.single_apply, e]
  have hz := (lp.hasSum_single ENNReal.ofNat_ne_top z).map D D.continuous
  refine mem_closure_of_tendsto hz (.of_forall fun s => S.sum_mem fun i _ => ?_)
  simp only [Function.comp_apply, h, map_smul]
  exact S.smul_mem _ (Submodule.subset_span ⟨(i,u), rfl⟩)

variable {X : Hilbert} {α : Type} [Countable α] (F : Columns X α)

omit [Countable α] in
private theorem columnTotal : Total (fun p : α × F.rem.E => F.V p.1 p.2) := by
  apply (totalSpan _).mpr
  apply F.total.mono
  apply Submodule.span_mono
  intro u hu
  obtain ⟨i, v, rfl⟩ := Set.mem_iUnion.mp hu
  exact ⟨(i,v), rfl⟩

private theorem split_exists :
    ∃ J : Split F.rem (Number α) X, ∀ a v, J.pair v (number a) = F.V a v := by
  obtain ⟨L, ⟨J⟩⟩ := hasSplit F.rem (Number α)
  obtain ⟨U, hU⟩ := totalEquiv (splitNumberTotal J) (columnTotal F) (Matrix.ext fun a b => by
    rcases a with ⟨i,v⟩
    rcases b with ⟨j,w⟩
    rw [Matrix.gram_apply, Matrix.gram_apply, J.inner, number_inner]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, mul_one, (F.V i).inner_map_map]
    · rw [ite_eq_right h, mul_zero, F.orthogonal i j h])
  exact ⟨transportSplit J U.symm, fun a v => hU (a,v)⟩

/-- Countable number factor of the complete physical occupation columns. -/
def split : Split F.rem (Number α) X := (split_exists F).choose

theorem split_column (a : α) (v : F.rem.E) :
    (split F).pair v (number a) = F.V a v :=
  (split_exists F).choose_spec a v

theorem unit_matrix (a b : α) :
    (split F).right.pull (outer (number a) (number b)) =
      (F.V a).toContinuousLinearMap.comp (F.V b).toContinuousLinearMap.adjoint := by
  rw [right_outer]
  have h (i : α) : pairWith (split F) (number i) = (F.V i).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => split_column F i v
  rw [h, h]

private theorem left_of_matrix_commutes (z : α) (D : Op X)
    (hD : ∀ a b, Commute D ((split F).right.pull (outer (number a) (number b)))) :
    ∃ B : Op F.rem, D = (split F).left.pull B := by
  let J := split F
  let E := pairWith J (number z)
  refine ⟨sandwich E D, ?_⟩
  apply onTotal (splitNumberTotal J)
  rintro ⟨a,v⟩
  have he := DFunLike.congr_fun (hD a z).eq (J.pair v (number z))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, J.second, outer,
    InnerProductSpace.rankOne_apply, number_inner, ite_eq_left rfl, one_smul] at he
  rw [he, J.first, ← show outer (number a) (number z) =
    InnerProductSpace.rankOne ℂ (number a) (number z) from rfl, right_outer]
  rfl

/-- If every original installed matrix unit is in the shell algebra,
so is every bounded operator on the full occupation factor. -/
theorem accessible_of_matrices {c : Constants} {x : Realized c}
    (F : Columns x.H α) (z : α) (a b : ℝ)
    (localUnit : ∀ i j, (F.V i).toContinuousLinearMap.comp (F.V j).toContinuousLinearMap.adjoint ∈
      QG.ScalarModel.BH.IdleLaw.shell x a b) :
    Accessible (QG.ScalarModel.BH.IdleLaw.shell x a b) (split F).right.pull := by
  intro A D hD
  have hc (i j : α) : Commute D ((split F).right.pull (outer (number i) (number j))) := by
    rw [unit_matrix]
    exact (localUnit i j D hD).symm
  obtain ⟨B, rfl⟩ := left_of_matrix_commutes F z D hc
  exact (split_commute (split F) B A).symm

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι] {δ : ℝ}

theorem accessible_of_installed (C : QG.Canonical.CompactModes.Control x δ)
    (axes : ι → Amp) (F : Columns x.H (ι → ℕ)) (a b : ℝ)
    (installed : QG.Canonical.CompactModes.Installed C axes (QG.ScalarModel.BH.IdleLaw.shell x a b) F) :
    Accessible (QG.ScalarModel.BH.IdleLaw.shell x a b) (split F).right.pull :=
  accessible_of_matrices F 0 a b installed.localized

end QG.Scalar.Evaporation.InstalledArrayFactor
