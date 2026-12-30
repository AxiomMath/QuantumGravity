import QG.Spectral.Continuous
import QG.Recognition.ScalarLaws

/-! A finite spectral mesh and its step inverse on the retained span. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Recognition

namespace QG.Scalar.Measurements.Stations

open private boundedAdd boundedSmul bbSub boundedSub from QG.Spectral.Continuous

set_option autoImplicit false

private theorem stationSpectralMesh_bounded_sum {H : Hilbert} {X α : Type}
    [MeasurableSpace X] (E : Spectral H X) (g : α → X → ℂ)
    (hg : ∀ j, IsBoundedBorel (g j)) (A : Finset α) (u : H.E) :
    IsBoundedBorel (∑ j ∈ A, g j) ∧
      E.bounded (∑ j ∈ A, g j) u = ∑ j ∈ A, E.bounded (g j) u := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨bbConst 0, by simpa only [zero_smul] using boundedSmul E 0 bbOne u⟩
  | @insert j A hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, boundedAdd E (hg j) ih.1, ih.2]
    exact ⟨bbAdd (hg j) ih.1, rfl⟩

/-- The span of the projected input vectors contains the original list and
admits an approximate inverse for the bounded multiplier on that span. -/
theorem stationSpectralMesh {H : Hilbert} {X : Type} [MeasurableSpace X]
    (E : Spectral H X) {f : X → ℂ} (hf : IsBoundedBorel f)
    {T : Set X} (hT : MeasurableSet T) {c : ℝ} (hc : 0 < c)
    (ht : ∀ x ∈ T, ((f x).re : ℂ) = f x ∧ c ≤ (f x).re ∧ (f x).re ≤ 1 - c)
    (s : Finset H.E) (hs : ∀ v ∈ s, E.P T v = v) (m : ℕ) (hm : 0 < m) :
    ∃ U : Submodule ℂ H.E, Module.Finite ℂ U ∧
      Module.finrank ℂ U ≤ m * s.card ∧ (∀ x ∈ s, x ∈ U) ∧
      (∀ x ∈ U, E.P T x = x) ∧
      ∀ x ∈ U, ∃ y ∈ U, ‖x - E.bounded f y‖ ≤ (1 / (c * m)) * ‖x‖ := by
  classical
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let p (x : X) := ⌊(m : ℝ) * (f x).re⌋₊
  have hp : Measurable p := (measurable_const.mul (Complex.continuous_re.measurable.comp hf.1)).nat_floor
  let cell (j : Fin m) : Set X := T ∩ p ⁻¹' {j.val}
  have hCell (j : Fin m) : MeasurableSet (cell j) := hT.inter (hp (measurableSet_singleton _))
  have hpLt (x : X) (hx : x ∈ T) : p x < m := by
    have hxPos := hc.trans_le (ht x hx).2.1
    have hxLt : (f x).re < 1 := (ht x hx).2.2.trans_lt (by linarith)
    apply (Nat.floor_lt (mul_nonneg hmR.le hxPos.le)).2
    simpa only [mul_one] using mul_lt_mul_of_pos_left hxLt hmR
  have hInd : (∑ j, ind (cell j)) = ind T := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ T
    · let j : Fin m := ⟨p x, hpLt x hx⟩
      rw [Finset.sum_eq_single j]
      · have hj : x ∈ cell j := ⟨hx, rfl⟩
        simp only [ind, Set.indicator_of_mem hj, Set.indicator_of_mem hx]
      · intro k _ hk
        have hxk : x ∉ cell k := fun h => hk (Fin.ext h.2.symm)
        exact Set.indicator_of_notMem hxk _
      · simp
    · rw [ind, Set.indicator_of_notMem hx]
      exact Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun hj => hx hj.1) _
  have hDecomp (u : H.E) : (∑ j, E.P (cell j) u) = E.P T u := by
    simpa only [hInd, boundedInd E hT, boundedInd E (hCell _)] using
      (stationSpectralMesh_bounded_sum E (fun j => ind (cell j))
        (fun j => indBB (hCell j)) Finset.univ u).2.symm
  let piece (j : Fin m × {w // w ∈ s}) := E.P (cell j.1) j.2.val
  let U : Submodule ℂ H.E := Submodule.span ℂ (Set.range piece)
  have hPiece (j : Fin m) (w : {w // w ∈ s}) : E.P (cell j) w.val ∈ U :=
    Submodule.subset_span ⟨(j, w), rfl⟩
  have hFix (u : H.E) (hu : u ∈ U) : E.P T u = u := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨j, w⟩, rfl⟩ := hu
      change (E.P T * E.P (cell j)) w.val = E.P (cell j) w.val
      rw [← E.inter _ _ hT (hCell j), Set.inter_eq_right.mpr (fun _ hx => hx.1)]
    | zero => exact map_zero _
    | add u w _ _ hu hw => rw [map_add, hu, hw]
    | smul z u _ hu => rw [map_smul, hu]
  let b (k : ℕ) : ℝ := max c ((k : ℝ) / m)
  let a (x : X) : ℂ := ((b (p x))⁻¹ : ℝ)
  have hb (k : ℕ) : c ≤ b k := le_max_left _ _
  have hbPos (k : ℕ) : 0 < b k := hc.trans_le (hb k)
  have ha : IsBoundedBorel a := by
    refine ⟨(measurable_of_countable (fun k : ℕ => (((b k)⁻¹ : ℝ) : ℂ))).comp hp,
      c⁻¹, fun x => ?_⟩
    simp only [a, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hbPos _).le)]
    simpa only [one_div] using one_div_le_one_div_of_le hc (hb (p x))
  have hInvariant (u : H.E) (hu : u ∈ U) : E.bounded a u ∈ U := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨j, w⟩, rfl⟩ := hu
      let d : ℂ := ((b j.val)⁻¹ : ℝ)
      have he : a =ᵐ[E.law (E.P (cell j) w.val)] (fun _ => d) := by
        rw [projLaw E (hCell j)]
        exact (ae_restrict_mem (hCell j)).mono fun x hx => by
          have hpj : p x = j.val := hx.2
          simp only [a, d, hpj]
      change E.bounded a (E.P (cell j) w.val) ∈ U
      rw [boundedCongr E ha (bbConst d) he, show (fun _ : X => d) = d • (1 : X → ℂ) from by
        funext x; simp, boundedSmul E _ bbOne, boundedOne]
      exact U.smul_mem _ (hPiece j w)
    | zero => rw [map_zero]; exact U.zero_mem
    | add u w _ _ hu hw => rw [map_add]; exact U.add_mem hu hw
    | smul z u _ hu => rw [map_smul]; exact U.smul_mem z hu
  let r := T.indicator (1 - f * a)
  have hr : IsBoundedBorel r := bbInd hT (bbSub bbOne (bbMul hf ha))
  have hrBound (x : X) : ‖r x‖ ≤ (1 : ℝ) / (c * m) := by
    change ‖T.indicator (1 - f * a) x‖ ≤ _
    by_cases hx : x ∈ T
    · obtain ⟨hReal, hLower, _⟩ := ht x hx
      have hpLower : (p x : ℝ) ≤ (m : ℝ) * (f x).re :=
        Nat.floor_le (mul_nonneg hmR.le (hc.le.trans hLower))
      have hpUpper : (m : ℝ) * (f x).re < (p x : ℝ) + 1 := Nat.lt_floor_add_one _
      have hBelow : b (p x) ≤ (f x).re := by
        apply max_le hLower
        exact (div_le_iff₀ hmR).2 (by simpa only [mul_comm] using hpLower)
      have hStep : (f x).re - b (p x) ≤ 1 / (m : ℝ) := by
        apply (le_div_iff₀ hmR).2
        have hpB : (p x : ℝ) ≤ b (p x) * m :=
          (div_le_iff₀ hmR).1 (le_max_right _ _)
        linarith only [hpUpper, hpB, mul_comm (m : ℝ) (f x).re, sub_mul (f x).re (b (p x)) (m : ℝ)]
      have hRealErr : 1 - (f x).re * (b (p x))⁻¹ = -(((f x).re - b (p x)) / b (p x)) := by
        field_simp [(hbPos (p x)).ne']
        ring
      rw [Set.indicator_of_mem hx]
      change ‖(1 : ℂ) - f x * (((b (p x))⁻¹ : ℝ) : ℂ)‖ ≤ _
      rw [← hReal, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, hRealErr, abs_neg,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hBelow) (hbPos _).le)]
      exact (div_le_div₀ (by positivity) hStep hc (hb (p x))).trans_eq (by rw [div_div, mul_comm])
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  refine ⟨U, Module.Finite.span_of_finite ℂ (Set.finite_range piece), ?_, ?_, hFix, ?_⟩
  · change (Set.range piece).finrank ℂ ≤ m * s.card
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
      (finrank_range_le_card (R := ℂ) piece)
  · intro x hx
    rw [← hs x hx, ← hDecomp]
    exact U.sum_mem fun j _ => hPiece j ⟨x, hx⟩
  · intro x hx
    refine ⟨E.bounded a x, hInvariant x hx, ?_⟩
    have hSym : (1 - f * a) * ind T = r := by
      funext t
      by_cases ht' : t ∈ T <;> simp [r, ind, ht']
    have hErr : x - E.bounded f (E.bounded a x) = E.bounded r x := calc
      _ = E.bounded (1 - f * a) x := by
        rw [boundedMul E hf ha, boundedSub E bbOne (bbMul hf ha), boundedOne]
      _ = E.bounded (1 - f * a) (E.P T x) := by rw [hFix x hx]
      _ = _ := by rw [← boundedInd E hT, boundedMul E (bbSub bbOne (bbMul hf ha)) (indBB hT), hSym]
    rw [hErr]
    exact (E.bounded r).le_of_opNorm_le (boundedNorm E hr (by positivity) hrBound) x

end QG.Scalar.Measurements.Stations
