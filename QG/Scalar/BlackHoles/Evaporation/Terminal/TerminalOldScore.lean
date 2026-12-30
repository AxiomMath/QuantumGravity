import QG.Canonical.BlackHoles.ClockReadings
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef

/-! The aggregate score from the finite Gram of the full bare old rows. -/

noncomputable section

open scoped Classical ComplexOrder InnerProductSpace Matrix
open QG.ScalarModel QG.Canonical

namespace QG.Scalar.Evaporation.TerminalOldScore

open private pad pad_sum scale scale_sq from QG.Canonical.BlackHoles.OldSpectrum

section FiniteRows

variable {H : Hilbert} {n : ℕ}

private def rowSpan (a : Fin n → H.E) : Submodule ℂ H.E :=
  Submodule.span ℂ (Set.range a)

private def synthesis (a : Fin n → H.E) : EuclideanSpace ℂ (Fin n) →L[ℂ] H.E :=
  (rowSpan a).subtypeL.comp <|
    LinearMap.toContinuousLinearMap <|
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.constr ℂ
        (fun j => (⟨a j, Submodule.subset_span (Set.mem_range_self j)⟩ : rowSpan a))

private theorem synthesis_basis (a : Fin n → H.E) (j : Fin n) :
    synthesis a (EuclideanSpace.basisFun (Fin n) ℂ j) = a j := by
  change ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.constr ℂ
    (fun k => (⟨a k, Submodule.subset_span (Set.mem_range_self k)⟩ : rowSpan a))
    ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis j) : rowSpan a).val = a j
  rw [Module.Basis.constr_basis]

private theorem synthesis_apply (a : Fin n → H.E) (v : EuclideanSpace ℂ (Fin n)) :
    synthesis a v = ∑ j, v j • a j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr v]
  simp only [map_sum, map_smul, synthesis_basis, EuclideanSpace.basisFun_repr]

/-- The eigenvalues of the Gram matrix with entries `⟪a j, a k⟫_ℂ`,
indexed by the full finite row index, with multiplicity. -/
def gramEigenvalue (a : Fin n → H.E) (j : Fin n) : ℝ :=
  (Matrix.posSemidef_gram ℂ a).isHermitian.eigenvalues j

private def gramBasis (a : Fin n → H.E) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  (Matrix.posSemidef_gram ℂ a).isHermitian.eigenvectorBasis

private def rotated (a : Fin n → H.E) (j : Fin n) : H.E :=
  synthesis a (gramBasis a j)

private theorem rotated_inner (a : Fin n → H.E) (j k : Fin n) :
    ⟪rotated a j, rotated a k⟫_ℂ = if j = k then (gramEigenvalue a k : ℂ) else 0 := by
  have he : (Matrix.gram ℂ a) *ᵥ ⇑(gramBasis a k) =
      (gramEigenvalue a k) • ⇑(gramBasis a k) :=
    (Matrix.posSemidef_gram ℂ a).isHermitian.mulVec_eigenvectorBasis k
  have hb : star (⇑(gramBasis a j)) ⬝ᵥ ⇑(gramBasis a k) =
      ⟪gramBasis a j, gramBasis a k⟫_ℂ :=
    dotProduct_comm _ _
  rw [rotated, rotated, synthesis_apply, synthesis_apply,
    ← Matrix.star_dotProduct_gram_mulVec, he, dotProduct_smul, hb,
    orthonormal_iff_ite.mp (gramBasis a).orthonormal]
  split <;> simp

private theorem real_inner_self (v : H.E) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) v

private theorem rotated_norm_sq (a : Fin n → H.E) (j : Fin n) :
    ‖rotated a j‖ ^ 2 = gramEigenvalue a j := by
  have h := congrArg Complex.re (rotated_inner a j j)
  simpa only [ite_true, Complex.ofReal_re, real_inner_self, eq_self] using h

private theorem rotated_read (a : Fin n → H.E) (U : Op H) :
    (∑ j, ⟪rotated a j, U (rotated a j)⟫_ℂ) = ∑ j, ⟪a j, U (a j)⟫_ℂ := by
  let V := synthesis a
  let L := (V.adjoint.comp (U.comp V)).toLinearMap
  have read (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
      L.trace ℂ _ = ∑ j, ⟪V (b j), U (V (b j))⟫_ℂ := by
    rw [LinearMap.trace_eq_sum_inner L b]
    apply Finset.sum_congr rfl
    intro j _
    change ⟪b j, V.adjoint (U (V (b j)))⟫_ℂ = _
    exact ContinuousLinearMap.adjoint_inner_right V (b j) (U (V (b j)))
  simpa only [V, rotated, synthesis_basis] using
    (read (gramBasis a)).symm.trans (read (EuclideanSpace.basisFun (Fin n) ℂ))

private theorem rotated_weight (a : Fin n → H.E) :
    OldSpectrum.weight (rotated a) = OldSpectrum.weight a := by
  have h := congrArg Complex.re (rotated_read a 1)
  simpa only [OldSpectrum.weight, one_apply_eq_self, Complex.re_sum,
    real_inner_self] using h

theorem gramEigenvalue_sum (a : Fin n → H.E) :
    (∑ j, gramEigenvalue a j) = OldSpectrum.weight a := by
  simpa only [OldSpectrum.weight, rotated_norm_sq] using rotated_weight a

/-- A diagonal presentation of the finite-row conditional state. -/
def diagonal (a : Fin n → H.E) (h : 0 < OldSpectrum.weight a) : State H :=
  OldSpectrum.normalized (rotated a) (rotated_weight a ▸ h)

theorem diagonalizes (a : Fin n → H.E) (h : 0 < OldSpectrum.weight a) :
    Diagonalizes (OldSpectrum.normalized a h) (diagonal a h) := by
  refine ⟨?_, ?_⟩
  · intro U
    apply mul_left_cancel₀ (show (OldSpectrum.weight a : ℂ) ≠ 0 by exact_mod_cast h.ne')
    rw [OldSpectrum.normalized_read]
    unfold diagonal
    conv_rhs => rw [← rotated_weight a]
    rw [OldSpectrum.normalized_read, rotated_read]
  · intro j k hjk
    change ⟪pad (fun l => scale (rotated a) • rotated a l) j,
      pad (fun l => scale (rotated a) • rotated a l) k⟫_ℂ = 0
    by_cases hj : j < n
    · by_cases hk : k < n
      · have hfin : (⟨j, hj⟩ : Fin n) ≠ ⟨k, hk⟩ := fun e => hjk (congrArg Fin.val e)
        simp only [pad, dite_eq_left hj, dite_eq_left hk, inner_smul_left, inner_smul_right,
          rotated_inner, ite_eq_right hfin, mul_zero]
      · simp only [pad, dite_eq_right hk, inner_zero_right]
    · simp only [pad, dite_eq_right hj, inner_zero_left]

private theorem scaled_rotated_norm_sq (a : Fin n → H.E) (h : 0 < OldSpectrum.weight a)
    (j : Fin n) :
    ‖scale (rotated a) • rotated a j‖ ^ 2 = gramEigenvalue a j / OldSpectrum.weight a := by
  rw [norm_smul, mul_pow, scale_sq (rotated_weight a ▸ h), rotated_norm_sq, rotated_weight,
    div_eq_inv_mul]

/-- Every finite index has the corresponding normalized Gram eigenvalue.
All indices introduced by padding have weight zero. -/
theorem diagonal_wt (a : Fin n → H.E) (h : 0 < OldSpectrum.weight a) (j : ℕ) :
    wt (diagonal a h) j = if hj : j < n then
      gramEigenvalue a ⟨j, hj⟩ / OldSpectrum.weight a else 0 := by
  change ‖pad (fun l => scale (rotated a) • rotated a l) j‖ ^ 2 = _
  by_cases hj : j < n
  · simpa only [pad, dite_eq_left hj] using scaled_rotated_norm_sq a h ⟨j, hj⟩
  · simp [pad, hj]

/-- The positive columns have exactly the positive Gram eigenvalue indices. -/
def diagonal_positiveEquiv (a : Fin n → H.E) (h : 0 < OldSpectrum.weight a) :
    {j : ℕ // 0 < wt (diagonal a h) j} ≃
      {j : Fin n // 0 < gramEigenvalue a j / OldSpectrum.weight a} where
  toFun j := by
    have hj : j.val < n := by
      by_contra hn
      simpa only [diagonal_wt, dite_eq_right hn, lt_irrefl] using j.property
    exact ⟨⟨j.val, hj⟩, by simpa only [diagonal_wt, dite_eq_left hj] using j.property⟩
  invFun j :=
    ⟨j.val.val, by simpa only [diagonal_wt, dite_eq_left j.val.isLt] using j.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

/-- A test vanishing at zero counts each nonzero eigenvalue with multiplicity. -/
theorem diagonal_tsum (a : Fin n → H.E) (h : 0 < OldSpectrum.weight a)
    (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    (∑' j, φ (wt (diagonal a h) j)) =
      ∑ j, φ (gramEigenvalue a j / OldSpectrum.weight a) := by
  have hs := pad_sum (fun l => scale (rotated a) • rotated a l)
    (fun v => φ (‖v‖ ^ 2)) (by simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using hφ)
  exact hs.tsum_eq.trans (by simp only [scaled_rotated_norm_sq a h])

end FiniteRows

open QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape
open QG.Canonical.BH.IdleLaw

variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {F : Barrier} {f : Factors x}
variable {B : QG.Canonical.BH.System w f J F} {i : Bool} {R : ℝ}
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} {D : Placement Y T} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {L : Chart D} {N : Link D L}
variable (Z : Sorted N A i h)

/-- The canonical old conditional spectra on the actual sorted collection. -/
def scores : Scores Z where
  old s hs := diagonal (H := OldSpectrum.carrier x.H) (Z.bareOld s) hs
  columns s hs := diagonalizes (H := OldSpectrum.carrier x.H) (Z.bareOld s) hs

/-- The Gram eigenvalues of the actual bare rows, divided by their total weight. -/
def bareEigenvalue (s : Live B) (j : Fin (T.atKey s).orient) : ℝ :=
  gramEigenvalue (H := OldSpectrum.carrier x.H) (Z.bareOld s) j / Z.bareWeight s

theorem scores_wt (s : Live B) (hs : 0 < Z.bareWeight s) (j : ℕ) :
    wt ((scores Z).old s hs) j =
      if hj : j < (T.atKey s).orient then bareEigenvalue Z s ⟨j, hj⟩ else 0 :=
  diagonal_wt (H := OldSpectrum.carrier x.H) (Z.bareOld s) hs j

/-- Positive score weights and positive normalized Gram eigenvalues have the same indices. -/
def scores_positiveEquiv (s : Live B) (hs : 0 < Z.bareWeight s) :
    {j : ℕ // 0 < wt ((scores Z).old s hs) j} ≃
      {j : Fin (T.atKey s).orient // 0 < bareEigenvalue Z s j} :=
  diagonal_positiveEquiv (H := OldSpectrum.carrier x.H) (Z.bareOld s) hs

theorem scores_positiveEquiv_wt (s : Live B) (hs : 0 < Z.bareWeight s)
    (j : {j : ℕ // 0 < wt ((scores Z).old s hs) j}) :
    wt ((scores Z).old s hs) j.val =
      bareEigenvalue Z s (scores_positiveEquiv Z s hs j).val := by
  have hj := (scores_positiveEquiv Z s hs j).val.isLt
  change j.val < (T.atKey s).orient at hj
  rw [scores_wt, dite_eq_left hj]
  exact congrArg (bareEigenvalue Z s) (Fin.ext rfl)

/-- The aggregate score evaluated using the finite Gram eigenvalues. -/
def gramProb (y : ℝ) : ℝ :=
  ∑ s ∈ Z.settings, if 0 < Z.bareWeight s then
    let P := T.atKey s
    Z.bareWeight s * ∑ j : Fin P.orient,
      let u := bareEigenvalue Z s j
      u * score P (stepAt P R (QG.Canonical.BH.origin B.Y i R) y) P.initial (-Real.log u)
  else 0

theorem scores_prob (y : ℝ) : (scores Z).prob y = gramProb Z y := by
  unfold QG.Canonical.BH.IdleLaw.Scores.prob gramProb
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : 0 < Z.bareWeight s
  · rw [dite_eq_left hs, ite_eq_left hs]
    exact congrArg (fun v : ℝ => Z.bareWeight s * v) <|
      diagonal_tsum (H := OldSpectrum.carrier x.H) (Z.bareOld s) hs
        (fun u => u * score (T.atKey s) (stepAt (T.atKey s) R (QG.Canonical.BH.origin B.Y i R) y)
          (T.atKey s).initial (-Real.log u)) (by simp)
  · rw [dite_eq_right hs, ite_eq_right hs]

/-- The physical peak comparison required for the canonical aggregate. -/
theorem aggregate_iff (ξ ε : ℝ) :
    aggregate (scores Z) ξ ε ↔
      ∀ ρ : State Letters, ∀ τ, Reduced Z.Y.record.pull ρ τ →
        ∀ y, Page.peak Z.Y.d τ Z.Y.last y (ξ * R) →
          |gramProb Z y - Page.fraction F| ≤ ε ∧ Page.peakRead (Z.Y.bit y) (gramProb Z y) ε := by
  simp only [aggregate, scores_prob]

end QG.Scalar.Evaporation.TerminalOldScore
