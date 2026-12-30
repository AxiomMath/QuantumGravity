import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedRowHilbertSum
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SpectralBlockSum
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum

/-! Assemble a self-adjoint block on each fixed row and zero on their
orthogonal complement. The strong graph law uses the actual ambient rows. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Binding.FixedSpectrumAssembly

variable {H : Hilbert} (D : FixedRowHilbertSum H)
  (T : ∀ i : ℕ, Op (D.block (some i))) (hT : ∀ i, IsSelfAdjoint (T i))

private def op : ∀ i : Option ℕ, Op (D.block i)
  | none => 0
  | some i => T i

include hT in
private theorem adjoint : ∀ i, IsSelfAdjoint (op D T i)
  | none => show star (0 : Op (D.block none)) = 0 from star_zero _
  | some i => hT i

/-- The canonical spectrum of the fixed row direct sum. -/
def spectrum : Spectrum H :=
  SpectralBlockSum.blockSpectrum D.coordinates
    (fun i => BoundedBlockSpectrum.boundedSpectrum (op D T i) (adjoint D T hT i))

private def localSpectrum (i : Option ℕ) : Spectrum (D.block i) :=
  BoundedBlockSpectrum.boundedSpectrum (op D T i) (adjoint D T hT i)

/-- A cut of the fixed price projects each row in its own spectral resolution. -/
theorem coordinate_cut {U : Set ℝ} (hU : MeasurableSet U) (v : H.E) (i : Option ℕ) :
    D.coordinates ((spectrum D T hT).P U v) i = (localSpectrum D T hT i).P U (D.coordinates v i) :=
  SpectralBlockSum.blockSpectrum_cut _ _ hU v i

private theorem coordinate_row (v : H.E) (i : ℕ) :
    D.coordinates (D.row i v) = lp.single 2 (some i) (D.coordinates v (some i)) := by
  apply D.coordinates.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, D.reconstruct_single, D.coordinates_some]

/-- Each row reduces the assembled price projection even if its projection
does not reduce the ambient table. -/
theorem row_commutes (i : ℕ) {U : Set ℝ} (hU : MeasurableSet U) :
    Commute (D.row i) ((spectrum D T hT).P U) := by
  show D.row i * (spectrum D T hT).P U = (spectrum D T hT).P U * D.row i
  apply ContinuousLinearMap.ext
  intro v
  apply D.coordinates.injective
  apply lp.ext
  funext j
  change D.coordinates (D.row i ((spectrum D T hT).P U v)) j =
    D.coordinates ((spectrum D T hT).P U (D.row i v)) j
  rw [coordinate_row, coordinate_cut _ _ _ hU _ j, coordinate_row]
  by_cases h : j = some i
  · subst j
    rw [lp.single_apply_self, lp.single_apply_self, coordinate_cut _ _ _ hU]
  · simp only [lp.single_apply_ne _ _ _ h, map_zero]

/-- A cut covering the local block spectrum fixes the ambient row. -/
theorem cut_fixes_row (i : ℕ) {U : Set ℝ} (hU : MeasurableSet U)
    (h : (BoundedBlockSpectrum.boundedSpectrum (T i) (hT i)).P U = 1) :
    (spectrum D T hT).P U * D.row i = D.row i := by
  apply ContinuousLinearMap.ext
  intro v
  apply D.coordinates.injective
  apply lp.ext
  funext j
  change D.coordinates ((spectrum D T hT).P U (D.row i v)) j =
    D.coordinates (D.row i v) j
  rw [coordinate_cut _ _ _ hU, coordinate_row]
  by_cases hj : j = some i
  · subst j
    change (BoundedBlockSpectrum.boundedSpectrum (T i) (hT i)).P U _ = _
    rw [h, one_apply_eq_self]
  · simp only [lp.single_apply_ne _ _ _ hj, map_zero]

/-- Restrict an ambient operator that preserves an orthogonal component. -/
def restrictOp (Q : Op H) (i : Option ℕ) (h : Commute (D.projection i) Q) :
    Op (D.block i) :=
  (Q.comp (D.component i).subtypeL).codRestrict (D.component i) (by
    rintro ⟨v, w, rfl⟩
    exact ⟨Q w, congrArg (fun P : Op H => P w) h.eq⟩)

theorem restrictOp_apply (Q : Op H) (i : Option ℕ) (h : Commute (D.projection i) Q)
    (v : (D.block i).E) : (restrictOp D Q i h v).val = Q v.val := rfl

/-- An orthogonal projection restricts to each component it preserves. -/
theorem restrictOp_projection (Q : Op H) (hQ : IsStarProjection Q)
    (i : Option ℕ) (h : Commute (D.projection i) Q) :
    IsStarProjection (restrictOp D Q i h) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    exact congrArg (fun P : Op H => P v.val) hQ.isIdempotentElem
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v w
    exact hQ.isSelfAdjoint.isSymmetric v.val w.val

/-- Coordinate extraction intertwines a component-preserving operator. -/
theorem coordinates_restrictOp (Q : Op H) (i : Option ℕ)
    (h : Commute (D.projection i) Q) (v : H.E) :
    D.coordinates (Q v) i = restrictOp D Q i h (D.coordinates v i) := by
  apply Subtype.ext
  rw [D.coordinates_apply, restrictOp_apply, D.coordinates_apply]
  exact congrArg (fun P : Op H => P v) h.eq

/-- A projection commuting with each component and local operator commutes
with every measurable cut of the assembled price. -/
theorem cut_commutes (Q : Op H) (hQ : IsStarProjection Q)
    (hP : ∀ i, Commute (D.projection i) Q)
    (hlocal : ∀ i, Commute (T i) (restrictOp D Q (some i) (hP _)))
    {U : Set ℝ} (hU : MeasurableSet U) :
    Commute ((spectrum D T hT).P U) Q := by
  show (spectrum D T hT).P U * Q = Q * (spectrum D T hT).P U
  apply ContinuousLinearMap.ext
  intro v
  apply D.coordinates.injective
  apply lp.ext
  funext i
  change D.coordinates ((spectrum D T hT).P U (Q v)) i =
    D.coordinates (Q ((spectrum D T hT).P U v)) i
  rw [coordinate_cut _ _ _ hU, coordinates_restrictOp _ _ _ (hP i),
    coordinates_restrictOp _ _ _ (hP i), coordinate_cut _ _ _ hU]
  have hc : Commute (op D T i) (restrictOp D Q i (hP i)) := by
    cases i with
    | none => exact Commute.zero_left _
    | some i => exact hlocal i
  exact congrArg (fun P : Op (D.block i) => P (D.coordinates v i))
    (BoundedBlockSpectrum.boundedSpectrum_commutes (op D T i) (adjoint D T hT i)
      _ (restrictOp_projection D Q hQ i (hP i)) hc hU).eq


/-- Restrict a bounded conjugate-linear operator to a row it preserves. -/
def restrictMate (J : H.E →SL[starRingEnd ℂ] H.E) (i : Option ℕ)
    (h : Function.Commute (D.projection i) J) : (D.block i).E →SL[starRingEnd ℂ] (D.block i).E :=
  (J.comp (D.component i).subtypeL).codRestrict (D.component i) (by
    rintro ⟨v, w, rfl⟩
    exact ⟨J w, h w⟩)

theorem restrictMate_apply (J : H.E →SL[starRingEnd ℂ] H.E) (i : Option ℕ)
    (h : Function.Commute (D.projection i) J) (v : (D.block i).E) :
    (restrictMate D J i h v).val = J v.val := rfl

private theorem coordinates_restrictMate (J : H.E →SL[starRingEnd ℂ] H.E) (i : Option ℕ)
    (h : Function.Commute (D.projection i) J) (v : H.E) :
    D.coordinates (J v) i = restrictMate D J i h (D.coordinates v i) := by
  apply Subtype.ext
  rw [D.coordinates_apply, restrictMate_apply, D.coordinates_apply]
  exact h v

/-- Conjugate reflection commutes with the assembled spectral cut if it
preserves the full row resolution and each compressed operator. -/
theorem cut_mate (J : H.E →SL[starRingEnd ℂ] H.E)
    (inv : Function.Involutive J) (anti : ∀ u v, ⟪J u, J v⟫_ℂ = star ⟪u, v⟫_ℂ)
    (hP : ∀ i, Function.Commute (D.projection i) J)
    (hlocal : ∀ i, Function.Commute (T i) (restrictMate D J (some i) (hP _)))
    {U : Set ℝ} (hU : MeasurableSet U) :
    Function.Commute ((spectrum D T hT).P U) J := by
  intro v
  apply D.coordinates.injective
  apply lp.ext
  funext i
  change D.coordinates ((spectrum D T hT).P U (J v)) i =
    D.coordinates (J ((spectrum D T hT).P U v)) i
  rw [coordinate_cut _ _ _ hU, coordinates_restrictMate _ _ _ (hP i),
    coordinates_restrictMate _ _ _ (hP i), coordinate_cut _ _ _ hU]
  let Ji := restrictMate D J i (hP i)
  have hinv : Function.Involutive Ji := fun u => Subtype.ext (inv u.val)
  have hanti (u v : (D.block i).E) : ⟪Ji u, Ji v⟫_ℂ = star ⟪u, v⟫_ℂ := anti u.val v.val
  have hc : Function.Commute (op D T i) Ji := by
    cases i with
    | none =>
      intro w
      change (0 : (D.block none).E) = Ji 0
      exact (map_zero Ji).symm
    | some i => exact hlocal i
  exact BoundedBlockSpectrum.boundedSpectrum_mate (op D T i) (adjoint D T hT i)
    Ji hinv hanti hc hU (D.coordinates v i)

private theorem graph_iff (v w : H.E) :
    Graph (spectrum D T hT).operator v w ↔
      (∀ i, T i (D.coordinates v (some i)) = D.coordinates w (some i)) ∧
        (1 - D.fixed) w = 0 := by
  change Graph ((SpectralBlockSum.blockSpectrum D.coordinates (localSpectrum D T hT)).mult freq) v w ↔ _
  rw [SpectralBlockSum.blockSpectrum_graph _ _ freqMeas]
  constructor
  · intro h
    constructor
    · intro i
      have hi : Graph (localSpectrum D T hT (some i)).operator (D.coordinates v (some i))
          (D.coordinates w (some i)) := h (some i)
      rw [localSpectrum, BoundedBlockSpectrum.boundedSpectrum_operator, everywhereGraph] at hi
      exact hi
    · have hz : Graph (localSpectrum D T hT none).operator (D.coordinates v none)
          (D.coordinates w none) := h none
      rw [localSpectrum, BoundedBlockSpectrum.boundedSpectrum_operator, everywhereGraph] at hz
      have hz' : (D.coordinates w none).val = 0 := by simpa [op] using congrArg Subtype.val hz.symm
      simpa only [D.coordinates_none] using hz'
  · rintro ⟨h, hz⟩ i
    change Graph (localSpectrum D T hT i).operator (D.coordinates v i) (D.coordinates w i)
    rw [localSpectrum, BoundedBlockSpectrum.boundedSpectrum_operator, everywhereGraph]
    cases i with
    | none =>
      apply Subtype.ext
      simpa [op, D.coordinates_none] using hz.symm
    | some i => exact h i

private theorem output_range (v : H.E) (i : ℕ) :
    ∃ u : H.E, D.row i u = (T i (D.coordinates v (some i))).val :=
  (T i (D.coordinates v (some i))).property

/-- The full maximal graph, including its domain, is the strong sum of the
actual block graph outputs. -/
theorem sum_graph (v w : H.E) :
    Graph (spectrum D T hT).operator v w ↔
      HasSum (fun i => (T i (D.coordinates v (some i))).val) w := by
  rw [graph_iff]
  constructor
  · rintro ⟨h, hz⟩
    have hf : D.fixed w = w := by
      change w - D.fixed w = 0 at hz
      exact (sub_eq_zero.mp hz).symm
    have hs := D.rowSum w
    rw [hf] at hs
    apply hs.congr_fun
    intro i
    rw [h i, D.coordinates_some]
  · intro hs
    constructor
    · intro i
      have he := hs.mapL (D.row i)
      have hsingle : HasSum (fun j => D.row i (T j (D.coordinates v (some j))).val)
          (D.row i (T i (D.coordinates v (some i))).val) := by
        apply hasSum_single i
        intro j hj
        obtain ⟨u, hu⟩ := output_range D T v j
        rw [← hu]
        exact congrArg (fun P : Op H => P u) (D.apart hj.symm)
      apply Subtype.ext
      rw [D.coordinates_some, he.unique hsingle]
      obtain ⟨u, hu⟩ := output_range D T v i
      rw [← hu]
      exact (congrArg (fun P : Op H => P u) (D.rowProjection i).isIdempotentElem).symm
    · have he := hs.mapL (1 - D.fixed)
      have hz (i : ℕ) : (1 - D.fixed) (T i (D.coordinates v (some i))).val = 0 := by
        obtain ⟨u, hu⟩ := output_range D T v i
        rw [← hu]
        have h : D.fixed * D.row i = D.row i := by
          simpa only [star_mul, D.fixedProjection.isSelfAdjoint.star_eq,
            (D.rowProjection i).isSelfAdjoint.star_eq] using congrArg star (D.rowFixed i)
        change ((1 - D.fixed) * D.row i) u = 0
        rw [sub_mul, one_mul, h, sub_self, zero_apply]
      rw [show (fun i => (1 - D.fixed) (T i (D.coordinates v (some i))).val) = 0 from funext hz] at he
      exact he.unique hasSum_zero

end QG.Scalar.Binding.FixedSpectrumAssembly
