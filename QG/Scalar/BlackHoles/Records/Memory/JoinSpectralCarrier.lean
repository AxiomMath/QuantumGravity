import QG.Scalar.BlackHoles.Records.Memory.JoinMountedMean

/-! A fixed total-number carrier for the spectral Gibbs test on the join. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

/-- Finite occupations of at most the stated total number. -/
abbrev CappedNumberString (ι : Type) [Fintype ι] (N : ℕ) :=
  {n : ι → Fin (N + 1) // ∑ j, (n j).val ≤ N}

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- The capped part of the charged carrier is the entire finite number
space on the join axes. Each additional charged row retains its own flag. -/
def joinNumberEquiv (V : Run Q r) :
    ↥(centralFinalCutLabels V (joinOnlyPart Q)) ≃
      CappedNumberString ↥(joinOnlyPart Q) V.oldReceipt.cap ⊕ ↥(joinCountOverflowLabels V) := by
  let S := joinOnlyPart Q
  let L := centralFinalCutLabels V S
  let N := V.oldReceipt.cap
  let includeCap (a : ↥L) (ha : cutNumber S a.val ≤ N) : CappedNumberString ↥S N :=
    ⟨fun j => ⟨(a.val j).val, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun k _ => Nat.zero_le (a.val k).val) (Finset.mem_univ j)).trans ha)⟩, ha⟩
  let fromCap (n : CappedNumberString ↥S N) : CutString S :=
    fun j => ⟨(n.val j).val,
      (Nat.le_of_lt_succ (n.val j).isLt).trans_lt (V.oldReceipt.capacity (joinOldIndex Q j))⟩
  let fromOrdinary (n : CappedNumberString ↥S N) : ↥L :=
    ⟨fromCap n, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      n.property.trans (Nat.le_add_right N Q.start)⟩)⟩
  let fromFlag (a : ↥(joinCountOverflowLabels V)) : ↥L :=
    ⟨a.val, (Finset.mem_filter.mp a.property).1⟩
  let split (a : ↥L) : CappedNumberString ↥S N ⊕ ↥(joinCountOverflowLabels V) :=
    if ha : cutNumber S a.val ≤ N then .inl (includeCap a ha)
    else .inr ⟨a.val, Finset.mem_filter.mpr ⟨a.property, lt_of_not_ge ha⟩⟩
  refine ⟨split, Sum.elim fromOrdinary fromFlag, ?_, ?_⟩
  · intro a
    by_cases ha : cutNumber S a.val ≤ N
    · dsimp only [split]
      rw [dite_eq_left ha]
      exact Subtype.ext (funext fun j => Fin.ext rfl)
    · dsimp only [split]
      rw [dite_eq_right ha]
      rfl
  · rintro (n | a)
    · have hn : cutNumber S (fromOrdinary n).val ≤ N := n.property
      dsimp only [Sum.elim_inl, split]
      rw [dite_eq_left hn]
    · have ha : ¬ cutNumber S (fromFlag a).val ≤ N := not_le_of_gt (Finset.mem_filter.mp a.property).2
      dsimp only [Sum.elim_inr, split]
      rw [dite_eq_right ha]

/-- Relabel an entire finite register by an equivalence. -/
def registerNumberRelabel {I K : Type} [Fintype I] [Fintype K]
    (e : I ≃ K) : Unitary (Register I) (Register K) :=
  LinearIsometryEquiv.ofSurjective (labelIso e.toEmbedding) (by
    have hspan : Submodule.span ℂ (Set.range fun j : K => ket j) = ⊤ :=
      (EuclideanSpace.basisFun K ℂ).toBasis.span_eq
    have hfull : (labelIso e.toEmbedding).toLinearMap.range = ⊤ := by
      rw [← top_le_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨ket (e.symm j), ?_⟩
      change labelIso e.toEmbedding (ket (e.symm j)) = ket j
      rw [labelIso_ket]
      exact congrArg ket (e.apply_symm_apply j)
    exact LinearMap.range_eq_top.mp hfull)

theorem registerNumberRelabel_ket {I K : Type} [Fintype I] [Fintype K]
    (e : I ≃ K) (j : I) : registerNumberRelabel e (ket j) = ket (e j) :=
  labelIso_ket e.toEmbedding j

end QG.Scalar.Records
