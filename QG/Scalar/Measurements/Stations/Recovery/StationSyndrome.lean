import QG.Canonical.StationRows
import QG.Scalar.Measurements.Stations.Recovery.StationSyndromePauli
import QG.Scalar.Measurements.Stations.Recovery.StationCodeTensor

/-! The correctable outer errors have orthonormal columns. -/

noncomputable section

open scoped BigOperators InnerProductSpace Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder}

abbrev ErrorWord (k : Scale N) := k.Places → Fin k.s → Fin 4

abbrev CorrectableWord (k : Scale N) := {e : ErrorWord k // boundedErrors e}

private def usedBands (e : ErrorWord k) : Finset (Fin k.s) :=
  Finset.univ.filter fun j => ∃ p, e p j ≠ 0

private theorem productWeight_le (e f : ErrorWord k) (he : boundedErrors e) (hf : boundedErrors f)
    (p : k.Places) : (Finset.univ.filter fun j => pauliProductLabel (e p j) (f p j) ≠ 0).card
      ≤ k.s/40 := by
  change (usedBands e).card ≤ k.s/80 at he
  change (usedBands f).card ≤ k.s/80 at hf
  have hsub : (Finset.univ.filter fun j => pauliProductLabel (e p j) (f p j) ≠ 0) ⊆
      usedBands e ∪ usedBands f := by
    intro j hj
    have hneq := (Finset.mem_filter.mp hj).2
    by_cases he0 : e p j = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨p, fun hf0 => hneq ((pauliProductLabel_zero _ _).mpr (he0.trans hf0.symm))⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p,he0⟩⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  omega

private def placeColumn (E : Code k C₅) (e : ErrorWord k) (i : k.Data) (p : k.Places) :
    (Register (Shares.String k.s)).E :=
  operator (e p) (E.outer (ket (i p)))

private theorem corrupted_apply (E : Code k C₅) (e : ErrorWord k) (i : k.Data)
    (a : k.Places → Shares.String k.s) :
    corrupted E e i a = ∏ p, placeColumn E e i p (a p) := by
  let v : (Logical k).E := WithLp.toLp 2 (fun a => ∏ p, placeColumn E e i p (a p))
  have hv : corrupted E e i = v := by
    calc
      corrupted E e i = ∑ a, v a • ket a := by
        unfold corrupted
        apply Finset.sum_congr rfl
        intro a _
        congr 1
        change _ = ∏ p, placeColumn E e i p (a p)
        exact Finset.prod_congr rfl fun p _ => register_ket_inner (a p) (placeColumn E e i p)
      _ = v := register_sum_kets v
  exact congrArg (fun w : (Logical k).E => w a) hv

private theorem corrupted_inner_prod (E : Code k C₅) (e f : ErrorWord k) (i j : k.Data) :
    ⟪corrupted E e i, corrupted E f j⟫_ℂ = ∏ p, ⟪placeColumn E e i p, placeColumn E f j p⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  let m (p : k.Places) (b : Shares.String k.s) := placeColumn E f j p b * star (placeColumn E e i p b)
  calc
    _ = ∑ a : k.Places → Shares.String k.s, ∏ p, m p (a p) := by
      apply Finset.sum_congr rfl
      intro a _
      change corrupted E f j a * star (corrupted E e i a) = _
      rw [corrupted_apply, corrupted_apply, star_prod, ← Finset.prod_mul_distrib]
    _ = ∏ p, ∑ b, m p b := (Fintype.prod_sum m).symm
    _ = _ := by
      exact Finset.prod_congr rfl fun p _ => by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rfl

/-- Distance on the union of the two occupied band sets distinguishes
all unequal Pauli words, even when the set of places has arbitrary size. -/
theorem corrupted_inner (E : Code k C₅) (e f : ErrorWord k)
    (he : boundedErrors e) (hf : boundedErrors f) (i j : k.Data) :
    ⟪corrupted E e i, corrupted E f j⟫_ℂ = if e = f ∧ i = j then 1 else 0 := by
  rw [corrupted_inner_prod]
  have hlocal (p : k.Places) :
      ⟪placeColumn E e i p, placeColumn E f j p⟫_ℂ =
        if e p = f p then (if i p = j p then 1 else 0) else 0 := by
    rw [placeColumn, placeColumn, pauli_outer_inner E _ _ _ _ (productWeight_le e f he hf p),
      register_ket_inner, register_ket_apply]
  simp_rw [hlocal]
  by_cases h : e = f ∧ i = j
  · simp [h.1, h.2]
  · rw [ite_eq_right h]
    by_cases heq : e = f
    · obtain ⟨p,hp⟩ : ∃ p, i p ≠ j p := by
        by_contra! hh
        exact h ⟨heq,funext hh⟩
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp, heq])
    · obtain ⟨p,hp⟩ : ∃ p, e p ≠ f p := by
        by_contra! hh
        exact heq (funext hh)
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])

theorem corrupted_orthonormal (E : Code k C₅) :
    Orthonormal ℂ (fun a : CorrectableWord k × k.Data => corrupted E a.1.val a.2) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [corrupted_inner E _ _ p.1.property q.1.property]
  simp only [Prod.ext_iff, Subtype.ext_iff]

end QG.Scalar.Measurements.Stations
