import QG.Oscillator.Field
import QG.Recognition.Vacuum

/-! Install the Schrödinger displacements and a supplied energy spectrum on the same carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace QG.Oscillator

open ScalarModel Recognition

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ}

private theorem forward_add (hbar a b : ℝ) :
    forward hbar (a + b) = forward hbar a * forward hbar b := by
  rw [forwardWave, forwardWave, forwardWave, ← waveAdd, neg_add, add_div]

private theorem forward_zero (hbar : ℝ) : forward hbar 0 = 1 := by
  rw [forwardWave, neg_zero, zero_div, waveZero]

private theorem forward_star (hbar t : ℝ) : star (forward hbar t) = forward hbar (-t) := by
  simp only [forwardWave, ← waveNeg, neg_div, neg_neg]

private theorem bounded_forward_add (hbar : ℝ) (E : Spectrum H) (a b : ℝ) (x : H.E) :
    E.bounded (forward hbar a) (E.bounded (forward hbar b) x) =
      E.bounded (forward hbar (a + b)) x := by
  rw [boundedMul E (forwardBB hbar a) (forwardBB hbar b), ← forward_add]

/-- Forward time evolution on the supplied energy resolution. -/
def waitUnitary (hbar : ℝ) (E : Spectrum H) (t : ℝ) : Unitary H H where
  toLinearEquiv :=
    { toLinearMap := (E.bounded (forward hbar t)).toLinearMap
      invFun := E.bounded (forward hbar (-t))
      left_inv := fun x => by
        change E.bounded (forward hbar (-t)) (E.bounded (forward hbar t) x) = x
        rw [bounded_forward_add, neg_add_cancel, forward_zero, boundedOne]
      right_inv := fun x => by
        change E.bounded (forward hbar t) (E.bounded (forward hbar (-t)) x) = x
        rw [bounded_forward_add, add_neg_cancel, forward_zero, boundedOne] }
  norm_map' x := by
    change ‖E.bounded (forward hbar t) x‖ = ‖x‖
    have hpair : ⟪E.bounded (forward hbar t) x, E.bounded (forward hbar t) x⟫_ℂ =
        ⟪x, x⟫_ℂ := by
      rw [boundedPair E (forwardBB hbar t) (forwardBB hbar t), forward_star,
        ← forward_add, neg_add_cancel, forward_zero, boundedOne]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (E.bounded (forward hbar t) x), hpair,
      ← norm_eq_sqrt_re_inner (𝕜 := ℂ) x]

@[simp] theorem waitUnitary_apply (hbar : ℝ) (E : Spectrum H) (t : ℝ) (x : H.E) :
    waitUnitary hbar E t x = E.bounded (forward hbar t) x := rfl

theorem waitUnitary_character (hbar : ℝ) (E : Spectrum H) (t : ℝ) (x : H.E) :
    waitUnitary hbar E t x = E.bounded (wave (-t / hbar)) x := by
  rw [waitUnitary_apply, forwardWave]

private theorem wait_stationary (hbar : ℝ) (E : Spectrum H) {v : H.E}
    (hz : Graph E.operator v 0) (t : ℝ) : waitUnitary hbar E t v = v := by
  have he := (graphZero E freqMeas).mp hz
  rw [waitUnitary_apply]
  refine (boundedCongr E (forwardBB hbar t) bbOne ?_).trans (boundedOne E v)
  filter_upwards [he] with e h
  have he0 : e = 0 := by simpa [freq] using h
  simp [forward, he0]

/-- The field spectrum chosen once from the displacement line. -/
def fields (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (z : Label) : Spectrum H :=
  Classical.choose (disp_stone hh B U z)

theorem fields_stone (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (z : Label) : Stone (fields hh B U z) (fun t => disp hh B U (t • z)) :=
  Classical.choose_spec (disp_stone hh B U z)

/-- Bounded dynamics and maximal Stone fields on the prescribed oscillator carrier. -/
def dynamics (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (E : Spectrum H) (hE : E.nonnegative) (v : H.E) (hv : ‖v‖ = 1)
    (hz : Graph E.operator v 0) : ScalarModel.Dynamics H hbar where
  S :=
    { hbar_pos := hh
      vacuum := v
      normalized := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
      act := fun
        | .disp z => disp hh B U z
        | .wait t => waitUnitary hbar E t
      cancel := fun
        | .disp z, x => disp_cancel hh B U z x
        | .wait t, x => by
          change waitUnitary hbar E t (waitUnitary hbar E (-t) x) = x
          simp only [waitUnitary_apply, bounded_forward_add, add_neg_cancel, forward_zero, boundedOne]
      stationary := wait_stationary hbar E hz
      wait_add := bounded_forward_add hbar E
      sigma := B.skew
      weyl := disp_weyl hh B U }
  energy := E
  positive := hE
  zero := hz
  wait := fun _ _ => rfl
  field := fields hh B U
  stone := fields_stone hh B U

@[simp] theorem dynamics_field (hh : 0 < hbar) (B : Resolution g s)
    (U : H.E ≃ₗᵢ[ℂ] Osc (g + s)) (E : Spectrum H) (hE : E.nonnegative)
    (v : H.E) (hv : ‖v‖ = 1) (hz : Graph E.operator v 0) (z : Label) :
    (dynamics hh B U E hE v hv hz).field z = fields hh B U z := rfl

private theorem operator_mem_root (E : Spectrum H) {x : H.E} (hx : x ∈ E.operator.domain) :
    x ∈ E.root.domain := by
  let := E.finite x
  have hs : Measurable (fun e : ℝ => (Real.sqrt e : ℂ)) :=
    Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable
  have hi := (E.domain freq freqMeas x).mp hx
  rw [Spectrum.root, E.domain _ hs]
  refine ((integrable_const (1 : ℝ)).add hi).mono'
    (hs.norm.pow_const 2).aestronglyMeasurable (.of_forall fun e => ?_)
  change ‖‖(Real.sqrt e : ℂ)‖ ^ 2‖ ≤ 1 + ‖freq e‖ ^ 2
  simp only [freq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [abs_of_nonneg (sq_nonneg _), Real.sq_sqrt']
  exact max_le (by nlinarith [sq_nonneg (e - 1 / 2)]) (by positivity)

/-- Install the oscillator using the exact subtracted graph and domain preservation. -/
def install (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (E : Spectrum H) (hE : E.nonnegative) (v : H.E) (hv : ‖v‖ = 1)
    (A : PartialOp H) (b : ℝ) (sa : IsSelfAdjoint A)
    (lb : ∀ x : A.domain, b * ‖(x : H.E)‖ ^ 2 ≤ (⟪(x : H.E), A x⟫_ℂ).re)
    (hg : Graph A v (b • v))
    (hs : ∀ x y, Graph E.operator x y ↔ Graph A x (y + b • x))
    (hd : ∀ z, disp hh B U z v ∈ A.domain) : ScalarModel.Oscillator H hbar g s where
  dyn := dynamics hh B U E hE v hv ((hs v 0).mpr (by simpa only [zero_add] using hg))
  B := B
  coord := U
  skew := rfl
  schrodinger := disp_apply hh B U
  raw := A
  bottom := b
  selfAdjoint := sa
  lower := lb
  attained := hg
  shifted := hs
  formVectors z := by
    change disp hh B U z v ∈ E.root.domain
    let x := disp hh B U z v
    have hx : Graph E.operator x (A ⟨x, hd z⟩ - b • x) :=
      (hs _ _).mpr ⟨hd z, by rw [sub_add_cancel]⟩
    exact operator_mem_root E hx.choose

end QG.Oscillator
