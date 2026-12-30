import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPrefix
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAnalysis

/-! Order the occupied axes separately in each physical spin multiplicity. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedSpinAxes

open MovingCellInternal (Allowed)
open MovingDigitSupply (digits digits_pos)
open OrderedEntrance (prefixCount)
open private cellEvent from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre

set_option maxHeartbeats 1000000

variable {H : Hilbert} {μ : Measure Front.Fine} (a : Cell) {K : Bool → ℕ → Hilbert}
    (hK : ∀ s l, ¬FiniteDimensional ℂ (K s l).E)
    (W : ∀ (s : Bool) (l : ℕ), Fin (2 * l + 1) →
      (K s l).E →ₗᵢ[ℂ] Lp H.E 2 (μ.prod (volume : Measure ℝ)))
    {n : Bool → ℕ → ℕ} (raw : ∀ s l, Fin (n s l) → (K s l).E)

private def axisVector (i : Bool × Allowed (digits a.scaleIndex)) :
    Lp H.E 2 (μ.prod (volume : Measure ℝ)) :=
  W i.1 i.2.val.2.2.1 ⟨i.2.val.2.2.2, i.2.property.2⟩
    (OccupiedPrefix.basis (raw i.1 i.2.val.2.2.1) (hK i.1 i.2.val.2.2.1)
      (i.2.val.1 + digits a.scaleIndex * i.2.val.2.1))

variable
    (hSupport : ∀ s l m u, ∀ᵐ e ∂μ.prod (volume : Measure ℝ), W s l m u e ≠ 0 → e ∈ cellEvent a)
    (hOrtho : ∀ (s : Bool) (l : ℕ) (m : Fin (2 * l + 1))
      (s' : Bool) (l' : ℕ) (m' : Fin (2 * l' + 1)),
      s ≠ s' ∨ l ≠ l' ∨ m.val ≠ m'.val → ∀ u v, ⟪W s l m u, W s' l' m' v⟫_ℂ = 0)
    (hTotal : ∀ d : Lp H.E 2 (μ.prod (volume : Measure ℝ)),
      (∀ᵐ e ∂μ.prod (volume : Measure ℝ), d e ≠ 0 → e ∈ cellEvent a) →
      d ∈ closure (Submodule.span ℂ
        {z | ∃ (s : Bool) (l : ℕ) (m : Fin (2 * l + 1)) (u : (K s l).E), W s l m u = z} :
          Set (Lp H.E 2 (μ.prod (volume : Measure ℝ)))))

private theorem digit_quotient_injective {N d d' q q' : ℕ} (hd : d < N) (hd' : d' < N)
    (he : d + N * q = d' + N * q') : d = d' ∧ q = q' := by
  have hdEq : d = d' := by
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] using
      congrArg (fun k => k % N) he
  subst d'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (show 0 < N by omega) (Nat.add_left_cancel he)⟩

include hOrtho in
private theorem axisVector_ortho : Orthonormal ℂ (axisVector a hK W raw) := by
  constructor
  · intro i
    exact ((W i.1 i.2.val.2.2.1 ⟨i.2.val.2.2.2, i.2.property.2⟩).norm_map _).trans
      ((OccupiedPrefix.basis (raw i.1 i.2.val.2.2.1) (hK i.1 i.2.val.2.2.1)).orthonormal.1 _)
  · rintro ⟨s, ⟨⟨d, q, l, m⟩, hi⟩⟩ ⟨s', ⟨⟨d', q', l', m'⟩, hi'⟩⟩ hne
    change ⟪W s l ⟨m, hi.2⟩
      (OccupiedPrefix.basis (raw s l) (hK s l) (d + digits a.scaleIndex * q)),
      W s' l' ⟨m', hi'.2⟩
        (OccupiedPrefix.basis (raw s' l') (hK s' l') (d' + digits a.scaleIndex * q'))⟫_ℂ = 0
    by_cases h : s ≠ s' ∨ l ≠ l' ∨ m ≠ m'
    · exact hOrtho s l ⟨m, hi.2⟩ s' l' ⟨m', hi'.2⟩ h _ _
    · push Not at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [(W s l ⟨m, hi.2⟩).inner_map_map]
      apply (OccupiedPrefix.basis (raw s l) (hK s l)).orthonormal.2
      intro he
      obtain ⟨rfl, rfl⟩ := digit_quotient_injective hi.1 hi'.1 he
      exact hne rfl

include hTotal in
private theorem axisVector_total (d : Lp H.E 2 (μ.prod (volume : Measure ℝ)))
    (hd : ∀ᵐ e ∂μ.prod (volume : Measure ℝ), d e ≠ 0 → e ∈ cellEvent a) :
    d ∈ closure (Submodule.span ℂ (Set.range (axisVector a hK W raw)) :
      Set (Lp H.E 2 (μ.prod (volume : Measure ℝ)))) := by
  let V := Submodule.span ℂ (Set.range (axisVector a hK W raw))
  have hcopy (s : Bool) (l : ℕ) (m : Fin (2 * l + 1)) (u : (K s l).E) :
      W s l m u ∈ V.topologicalClosure := by
    let B := OccupiedPrefix.basis (raw s l) (hK s l)
    have hle : (Submodule.span ℂ (Set.range (B : ℕ → (K s l).E))).topologicalClosure ≤
        V.topologicalClosure.comap (W s l m).toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        change W s l m (B k) ∈ V.topologicalClosure
        apply Submodule.le_topologicalClosure V
        apply Submodule.subset_span
        let N := digits a.scaleIndex
        let i : Allowed N := ⟨(k % N, k / N, l, m.val), ⟨Nat.mod_lt _ (digits_pos _), m.isLt⟩⟩
        refine ⟨(s, i), ?_⟩
        change W s l m (B (k % N + N * (k / N))) = W s l m (B k)
        rw [Nat.mod_add_div]
      · exact (Submodule.isClosed_topologicalClosure V).preimage (W s l m).continuous
    apply hle
    rw [B.dense_span]
    trivial
  change d ∈ V.topologicalClosure
  refine (Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure V)) (hTotal d hd)
  apply Submodule.span_le.mpr
  rintro _ ⟨s, l, m, u, rfl⟩
  exact hcopy s l m u

/-- The supported, orthonormal and total axes in digit and quotient order. -/
def axes : OccupiedAnalysis.Axes H μ a where
  vector := axisVector a hK W raw
  ortho := axisVector_ortho a hK W raw hOrtho
  support i := hSupport i.1 i.2.val.2.2.1 ⟨i.2.val.2.2.2, i.2.property.2⟩ _
  total := axisVector_total a hK W raw hTotal

theorem axes_vector (i : Bool × Allowed (digits a.scaleIndex)) :
    (axes a hK W raw hSupport hOrtho hTotal).vector i =
      W i.1 i.2.val.2.2.1 ⟨i.2.val.2.2.2, i.2.property.2⟩
        (OccupiedPrefix.basis (raw i.1 i.2.val.2.2.1) (hK i.1 i.2.val.2.2.1)
          (i.2.val.1 + digits a.scaleIndex * i.2.val.2.1)) := rfl

/-- A prioritized raw vector uses only its own magnetic copy, in the first retained digits at quotient zero. -/
theorem raw_mem_span_digit_prefix (s : Bool) (l : ℕ) (m : Fin (2 * l + 1)) (k : ℕ)
    (i : Fin (n s l)) (hi : i.val < k)
    (hcount : prefixCount ⊤ (raw s l) k ≤ digits a.scaleIndex) :
    W s l m (raw s l i) ∈ Submodule.span ℂ
      ((axes a hK W raw hSupport hOrtho hTotal).vector ''
        {j : Bool × Allowed (digits a.scaleIndex) | j.1 = s ∧ j.2.val.1 < prefixCount ⊤ (raw s l) k ∧ j.2.val.2.1 = 0 ∧
          j.2.val.2.2.1 = l ∧ j.2.val.2.2.2 = m.val}) := by
  have hu := OccupiedPrefix.raw_mem_span_prefix (raw s l) (hK s l) k i hi
  have hm := Submodule.mem_map_of_mem (f := (W s l m).toLinearMap) hu
  rw [Submodule.map_span] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  have hj' : j < prefixCount ⊤ (raw s l) k := hj
  let z : Allowed (digits a.scaleIndex) := ⟨(j, 0, l, m.val), ⟨hj'.trans_le hcount, m.isLt⟩⟩
  refine ⟨(s, z), ⟨rfl, hj', rfl, rfl, rfl⟩, ?_⟩
  change W s l m (OccupiedPrefix.basis (raw s l) (hK s l) (j + digits a.scaleIndex * 0)) =
    W s l m (OccupiedPrefix.basis (raw s l) (hK s l) j)
  rw [Nat.mul_zero, Nat.add_zero]

end QG.Scalar.Binding.OccupiedSpinAxes
