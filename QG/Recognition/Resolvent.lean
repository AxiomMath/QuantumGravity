import QG.Recognition.Energy

/-! Testing a real multiplier on its maximal graph by one bounded resolvent. The sign is (f
− i)⁻¹. Both directions apply to the exact operators. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {f : ℝ → ℝ}

def inverseShift (f : ℝ → ℝ) (x : ℝ) : ℂ := ((f x : ℂ) - Complex.I)⁻¹

theorem shiftBound (a : ℝ) : 1 ≤ ‖(a : ℂ) - Complex.I‖ := by
  simpa using Complex.abs_im_le_norm ((a : ℂ) - Complex.I)

theorem shiftNe (a : ℝ) : (a : ℂ) - Complex.I ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (shiftBound a))

theorem inverseContinuous (hf : Continuous f) : Continuous (inverseShift f) :=
  ((Complex.continuous_ofReal.comp hf).sub continuous_const).inv₀ fun x => shiftNe (f x)

theorem inverseBound (f : ℝ → ℝ) (x : ℝ) : ‖inverseShift f x‖ ≤ 1 := by
  rw [inverseShift, norm_inv]
  exact inv_le_one_of_one_le₀ (shiftBound _)

theorem inverseBB (hf : Continuous f) : IsBoundedBorel (inverseShift f) :=
  ⟨(inverseContinuous hf).measurable, 1, inverseBound f⟩

theorem inverseProduct (f : ℝ → ℝ) :
    (fun x => (f x : ℂ)) * inverseShift f = 1 + Complex.I • inverseShift f := by
  ext x
  simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, inverseShift]
  have he := mul_inv_cancel₀ (shiftNe (f x))
  rw [sub_mul] at he
  exact sub_eq_iff_eq_add.mp he

theorem inverseGraph (B : Spectrum H) (hf : Continuous f) (x : H.E) :
    Graph (B.mult (fun e => (f e : ℂ))) (B.bounded (inverseShift f) x)
      (x + Complex.I • B.bounded (inverseShift f) x) := by
  let := B.finite x
  have hb := inverseBB hf
  have hp := bbAdd bbOne (bbSmul Complex.I hb)
  have hh := multOnBounded B hf.measurable.complex_ofReal hb (by rw [inverseProduct]; exact hp) x
  rw [inverseProduct, boundedEval B hp, boundedEval B hb] at hh
  let h : Represents (fromSpectral B).action x (B.law x) := (fromSpectral B).repr x
  change Graph _ (h.vec _) (h.vec (1 + Complex.I • inverseShift f)) at hh
  rw [h.add (bbLp _ bbOne) (bbLp _ (bbSmul Complex.I hb)), h.smul _ (bbLp _ hb), h.one] at hh
  rw [boundedEval B hb]
  exact hh

theorem symmetricShift {T : PartialOp H} (ht : T.IsFormalAdjoint T) {v w x y : H.E}
    (hv : Graph T v w) (hx : Graph T x y) (he : w - Complex.I • v = y - Complex.I • x) : v = x := by
  let u : T.domain := ⟨v, hv.choose⟩ - ⟨x, hx.choose⟩
  have hu : T u = Complex.I • (v - x) := by
    rw [show T u = w - y from (T.map_sub _ _).trans (congrArg₂ (· - ·) hv.choose_spec hx.choose_spec),
      smul_sub]
    rw [sub_eq_iff_eq_add.mp he]
    abel
  have h := ht u u
  change ⟪T u, v - x⟫_ℂ = ⟪v - x, T u⟫_ℂ at h
  rw [hu, inner_smul_left, inner_smul_right] at h
  have hi : conj Complex.I ≠ Complex.I := by
    intro h'
    have h'' := congrArg Complex.im h'
    norm_num at h''
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact by_contra fun hn => hi (mul_right_cancel₀ hn h)

theorem graphResolvent (B : Spectrum H) (hf : Continuous f) (v w : H.E) :
    Graph (B.mult (fun e => (f e : ℂ))) v w ↔ B.bounded (inverseShift f) (w - Complex.I • v) = v := by
  have hx := inverseGraph B hf (w - Complex.I • v)
  constructor
  · intro hv
    exact symmetricShift (realSymmetric _ hf.measurable) hx hv (add_sub_cancel_right _ _)
  · intro he
    rwa [he, sub_add_cancel] at hx

end QG.Recognition
