import QG.Scalar.Measurements.Stations.Writing.StationFlagLevels
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

/-! Countable basis coordinates and physical splits of the battery equipment. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Spectral
open QG.Scalar.Records (swapLegs transportSplit)
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

set_option autoImplicit false

abbrev StationCountRegister (α : Type) [Countable α] := joint (.mk ℂ) α

abbrev stationCountBasis (α : Type) [Countable α] :
    HilbertBasis α ℂ (StationCountRegister α).E :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

variable {H K L : Hilbert} {α β γ : Type}

private theorem stationBasisSplit_exists (B : HilbertBasis α ℂ H.E)
    (D : HilbertBasis β ℂ K.E) (E : HilbertBasis γ ℂ L.E) (f : α × β ≃ γ) :
    ∃ J : Split H K L, ∀ a b, J.pair (B a) (D b) = E (f (a, b)) := by
  obtain ⟨P, ⟨J⟩⟩ := hasSplit H K
  have ht := pair_total_of_total J (basisTotal B) (basisTotal D)
  have hs : Total (fun p => E (f p)) := by
    apply (totalSpan _).mpr
    have hr : Set.range (fun p => E (f p)) = Set.range E := f.surjective.range_comp E
    rw [hr]
    exact (totalSpan _).mp (basisTotal E)
  have hg : Matrix.gram ℂ (fun p : α × β => J.pair (B p.1) (D p.2)) =
      Matrix.gram ℂ (fun p => E (f p)) := by
    ext p q
    simp only [Matrix.gram_apply, J.inner, stationBasis_inner]
    by_cases ha : p.1 = q.1
    · by_cases hb : p.2 = q.2
      · have h : p = q := Prod.ext ha hb
        simp only [h, ite_true, mul_one]
      · have hf : f p ≠ f q := fun h => hb (congrArg Prod.snd (f.injective h))
        simp only [ha, hb, hf, ite_true, ite_false, mul_zero]
    · have hf : f p ≠ f q := fun h => ha (congrArg Prod.fst (f.injective h))
      simp only [ha, hf, ite_false, zero_mul]
  obtain ⟨U, hU⟩ := totalEquiv ht hs hg
  refine ⟨transportSplit J U.symm, fun a b => ?_⟩
  change U (J.pair (B a) (D b)) = _
  exact hU (a, b)

/-- Supply a split on a chosen carrier by pairing the prescribed bases. -/
def stationBasisSplit (B : HilbertBasis α ℂ H.E) (D : HilbertBasis β ℂ K.E)
    (E : HilbertBasis γ ℂ L.E) (f : α × β ≃ γ) : Split H K L :=
  (stationBasisSplit_exists B D E f).choose

theorem stationBasisSplit_pair (B : HilbertBasis α ℂ H.E) (D : HilbertBasis β ℂ K.E)
    (E : HilbertBasis γ ℂ L.E) (f : α × β ≃ γ) (a : α) (b : β) :
    (stationBasisSplit B D E f).pair (B a) (D b) = E (f (a, b)) :=
  (stationBasisSplit_exists B D E f).choose_spec a b

/-- Hold a unit vector on the left of the supplied split. -/
def stationBasisColumn (J : Split H K L) (v : H.E) (hv : ‖v‖ = 1) : Iso K L where
  toLinearMap := (pairWith (swapLegs J) v).toLinearMap
  norm_map' u := by
    change ‖J.pair v u‖ = ‖u‖
    rw [pairNorm, hv, one_mul]

/-- Use the basis of the left leg as number tags, with the entire right leg
as multiplicity. -/
abbrev stationSplitColumns (J : Split H K L) (B : HilbertBasis α ℂ H.E) : Columns L α where
  rem := K
  V i := stationBasisColumn J (B i) (B.orthonormal.1 i)
  orthogonal i j hij u v := by
    change ⟪J.pair (B i) u, J.pair (B j) v⟫_ℂ = 0
    rw [J.inner, B.orthonormal.2 hij, zero_mul]
  total := by
    have hId : Total (id : K.E → K.E) := by
      apply (totalSpan _).mpr
      rw [Set.range_id, Submodule.span_univ, Submodule.top_coe]
      exact dense_univ
    have ht := pair_total_of_total J (basisTotal B) hId
    apply ((totalSpan _).mp ht).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨i, u⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, u, rfl⟩

/-- Extend a two-leg operator action from the two specified bases to all
simple tensors, using linearity and continuity in each leg. -/
theorem stationBasisSplit_action (J : Split H K L)
    (B : HilbertBasis α ℂ H.E) (D : HilbertBasis β ℂ K.E)
    (T : Op L) (A : Op H) (C : Op K)
    (h : ∀ i j, T (J.pair (B i) (D j)) = J.pair (A (B i)) (C (D j))) :
    ∀ u v, T (J.pair u v) = J.pair (A u) (C v) := by
  have hright (i : α) (v : K.E) : T (J.pair (B i) v) = J.pair (A (B i)) (C v) :=
    DFunLike.congr_fun (onTotal (basisTotal D)
      (T := T.comp (pairWith (swapLegs J) (B i)))
      (U := (pairWith (swapLegs J) (A (B i))).comp C) (h i)) v
  intro u v
  exact DFunLike.congr_fun (onTotal (basisTotal B)
    (T := T.comp (pairWith J v))
    (U := (pairWith J (C v)).comp A) (fun i => hright i v)) u

end QG.Scalar.Measurements.Stations
