import QG.ScalarModel.Canonical
import QG.Approximation.GramKernels.AxisCreation
import QG.Approximation.GramKernels.KetCoordinates
import QG.Recognition.Total

/-! Signed Hermite ladder actions and totality of the displaced vacuum. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Oscillator QG.Approximation

variable {K : Hilbert} {g s n : ℕ}

private theorem changeNumber_add_step (m : Occupation n) (i : Fin n) :
    changeNumber m i (m i + 1) = m + step i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [changeNumber]
  · simp [changeNumber, h]

private theorem changeNumber_sub_step (m : Occupation n) (i : Fin n) :
    changeNumber m i (m i - 1) = m - step i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [changeNumber]
  · simp [changeNumber, h]

private theorem scale_one : scale 1 = (Real.sqrt 2)⁻¹ := by
  rw [scale, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]

/-- The exact position and momentum ladders in the normalized Hermite basis. -/
theorem hermiteAxis_graphs (B : Resolution g s) (U : K.E ≃ₗᵢ[ℂ] Osc (g + s))
    (m : Occupation (g + s)) (i : Fin (g + s)) :
    let v := occupationBasis (zero_lt_one : (0 : ℝ) < 1) U
    let plus := Real.sqrt ((m i : ℝ) + 1) • v (changeNumber m i (m i + 1))
    let minus := Real.sqrt (m i) • v (changeNumber m i (m i - 1))
    Graph (fields zero_lt_one B U (axisKick B i)).operator (v m)
      ((Real.sqrt 2)⁻¹ • (plus + minus)) ∧
    Graph (fields zero_lt_one B U (phaseTurn (axisKick B i))).operator (v m)
      ((Complex.I / Real.sqrt 2) • (plus - minus)) := by
  dsimp only
  rw [changeNumber_add_step, changeNumber_sub_step]
  let hh : (0 : ℝ) < 1 := zero_lt_one
  let r := unitPoly hh U m
  have hp := field_core hh B U (axisKick B i) r
  have hq := field_core hh B U (phaseTurn (axisKick B i)) r
  rw [field_position, q_ladders hh, unitPoly_annihilate hh U, unitPoly_create hh U] at hp
  rw [field_momentum, p_ladders hh, unitPoly_annihilate hh U, unitPoly_create hh U] at hq
  simp only [Complex.ofReal_one, inv_one, one_smul, map_smul, map_add] at hp
  simp only [Complex.ofReal_one, inv_one, one_smul, map_smul, map_sub] at hq
  rw [occupationBasis_apply, occupationBasis_apply, occupationBasis_apply]
  constructor
  · simpa only [scale_one, Complex.coe_smul, add_comm] using hp
  · rw [smul_smul] at hq
    simpa only [scale_one, Complex.ofReal_inv, div_eq_mul_inv, Complex.coe_smul] using hq

private theorem closed_mem_of_field {h : ℝ} (hh : 0 < h) (B : Resolution g s)
    (U : K.E ≃ₗᵢ[ℂ] Osc (g + s)) {L : Submodule ℂ K.E} (hclosed : IsClosed (L : Set K.E))
    (hdisp : ∀ z v, v ∈ L → disp hh B U z v ∈ L) {z : Label} {v w : K.E}
    (hv : v ∈ L) (hg : Graph (fields hh B U z).operator v w) : w ∈ L := by
  have hd := (((fields_stone hh B U z).2 v w).mpr hg).tendsto_slope_zero
  have hi : Complex.I • w ∈ L := hclosed.mem_of_tendsto hd
    (.of_forall fun t => by
      change t⁻¹ • (disp hh B U ((0 + t) • z) v - disp hh B U ((0 : ℝ) • z) v) ∈ L
      rw [zero_add, zero_smul, disp_zero, ← Complex.coe_smul]
      exact L.smul_mem _ (L.sub_mem (hdisp (t • z) v hv) hv))
  simpa only [inv_smul_smul₀ Complex.I_ne_zero] using L.smul_mem Complex.I⁻¹ hi

private theorem closed_mem_occupation {h : ℝ} (hh : 0 < h) (B : Resolution g s)
    (U : K.E ≃ₗᵢ[ℂ] Osc (g + s)) {L : Submodule ℂ K.E} (hclosed : IsClosed (L : Set K.E))
    (hdisp : ∀ z v, v ∈ L → disp hh B U z v ∈ L) (hzero : occupationBasis hh U 0 ∈ L)
    (m : Occupation (g + s)) : occupationBasis hh U m ∈ L := by
  induction m using occupation_induction with
  | zero => exact hzero
  | succ m i ih =>
    obtain ⟨v, w, hv, hw, he⟩ := raise_graph hh B U m i
    have hv' := closed_mem_of_field hh B U hclosed hdisp ih hv
    have hw' := closed_mem_of_field hh B U hclosed hdisp ih hw
    have hs := L.smul_mem (h : ℂ) (L.sub_mem hv' (L.smul_mem Complex.I hw'))
    rw [he] at hs
    change normalization h m i • occupationBasis hh U (m + step i) ∈ L at hs
    have hn := normalization_ne hh m i
    simpa only [inv_smul_smul₀ hn] using L.smul_mem (normalization h m i)⁻¹ hs

private theorem closed_span_invariant {X : Type*} (f : X → K.E) (D : K.E ≃ₗᵢ[ℂ] K.E)
    (hD : ∀ j, D (f j) ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure)
    {v : K.E} (hv : v ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure) :
    D v ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure := by
  let M := Submodule.span ℂ (Set.range f)
  let N := M.topologicalClosure.comap D.toLinearIsometry.toLinearMap
  have hle : M ≤ N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hD j
  have hclosed : IsClosed (N : Set K.E) := M.isClosed_topologicalClosure.preimage D.continuous
  exact Submodule.topologicalClosure_minimal M hle hclosed hv

/-- The orbit of the normalized Hermite vacuum is total. -/
theorem hermiteKet_total {h : ℝ} (hh : 0 < h) (B : Resolution g s)
    (U : K.E ≃ₗᵢ[ℂ] Osc (g + s)) : QG.Recognition.Total (Approximation.ket hh B U) := by
  apply (QG.Recognition.totalSpan _).mpr
  let f := Approximation.ket hh B U
  let M := Submodule.span ℂ (Set.range f)
  let L := M.topologicalClosure
  have hket (z : Label) : f z ∈ L :=
    M.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (f := f) z))
  have hdisp (z : Label) (v : K.E) (hv : v ∈ L) : disp hh B U z v ∈ L := by
    apply closed_span_invariant f (disp hh B U z) _ hv
    intro w
    change disp hh B U z (disp hh B U w (occupationBasis hh U 0)) ∈ L
    rw [disp_weyl]
    exact L.smul_mem _ (hket (z + w))
  have hzero : occupationBasis hh U 0 ∈ L := by
    have hz := hket (0 : Label)
    change disp hh B U 0 (occupationBasis hh U 0) ∈ L at hz
    rwa [disp_zero] at hz
  have hb (m : Occupation (g + s)) : occupationBasis hh U m ∈ L :=
    closed_mem_occupation hh B U M.isClosed_topologicalClosure hdisp hzero m
  change Dense (M : Set K.E)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  have hspan : Submodule.span ℂ (Set.range (occupationBasis hh U)) ≤ L :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  have hle := Submodule.topologicalClosure_minimal _ hspan M.isClosed_topologicalClosure
  exact top_unique ((occupationBasis hh U).dense_span ▸ hle)

end QG.Scalar.Fields
