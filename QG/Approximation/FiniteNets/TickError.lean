import QG.Approximation.FiniteNets.EnergyCells

/-! Unshifted energy and the contraction flight under rounding. The Hilbert norm errors are linear in the mesh on every vector of the required domain. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {E : Spectrum H} {t : ℝ} {x y : H.E}

theorem tick_error (hp : E.nonnegative) (ht : 0 < t) (h : Graph E.operator x y) :
    ∃ z, Graph (tickOp E t) x z ∧ ‖z - y‖ ≤ t * ‖x‖ := by
  let f : ℝ → ℂ := freq ∘ lowerTick t
  have hf := freqMeas.comp (lowerTick_meas t)
  have hle : ∀ᵐ e ∂E.law x, ‖(f - freq) e‖ ≤ t * ‖(1 : ℝ → ℂ) e‖ := by
    filter_upwards [positiveAE hp x] with e he
    obtain ⟨_,hl,hu⟩ := tick_bounds ht he
    simp only [f,Pi.sub_apply,Function.comp_apply,freq,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,Pi.one_apply,norm_one,mul_one]
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  obtain ⟨z,hz,he⟩ := graphOfDomination (hf.sub freqMeas) bbOne.1 (graphOne E x) ht.le hle
  have hg := graphAdd (hf.sub freqMeas) freqMeas hz h
  rw [sub_add_cancel] at hg
  exact ⟨_,hg,by rwa [add_sub_cancel_right]⟩

theorem heat_difference (ζ : Cutoffs.Date) (ht : 0 < t) {e : ℝ} (he : 0 ≤ e) :
    ‖heatFactor ζ (lowerTick t e) - heatFactor ζ e‖ ≤ 2 * ‖ζ.val‖ * t := by
  obtain ⟨hn,hl,hu⟩ := tick_bounds ht he
  let z : ℂ := -ζ.val * ((e - lowerTick t e : ℝ) : ℂ)
  have hz : ‖z‖ ≤ ‖ζ.val‖ * t := by
    unfold z
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hl)]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  by_cases hz' : ‖z‖ ≤ 1
  · have h : heatFactor ζ e = heatFactor ζ (lowerTick t e) * Complex.exp z := by
      rw [heatFactor,heatFactor,max_eq_right he,max_eq_right hn,← Complex.exp_add]
      congr 1
      unfold z
      rw [Complex.ofReal_sub]
      ring
    rw [norm_sub_rev,h,← mul_sub_one,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (heat_bound ..)).trans
      ((Complex.norm_exp_sub_one_le hz').trans
        ((mul_le_mul_of_nonneg_left hz two_pos.le).trans_eq (mul_assoc ..).symm))
  refine (norm_sub_le ..).trans ((add_le_add (heat_bound ..) (heat_bound ..)).trans ?_)
  nlinarith

def tickFlight (E : Spectrum H) (t : ℝ) (ζ : Cutoffs.Date) :=
  E.bounded (heatFactor ζ ∘ lowerTick t)

theorem heat_composed (ζ : Cutoffs.Date) (t : ℝ) : IsBoundedBorel (heatFactor ζ ∘ lowerTick t) :=
  ⟨(heat_borel ζ).1.comp (lowerTick_meas t),1,fun _ => heat_bound ..⟩

theorem tickFlight_error (hp : E.nonnegative) (ht : 0 < t) (ζ : Cutoffs.Date) (x : H.E) :
    ‖tickFlight E t ζ x - flight E ζ x‖ ≤ 2 * ‖ζ.val‖ * t * ‖x‖ := by
  have hf := heat_composed ζ t
  have hg := heat_borel ζ
  have hle : ∀ᵐ e ∂E.law x, ‖((heatFactor ζ ∘ lowerTick t) - heatFactor ζ) e‖ ≤
      2 * ‖ζ.val‖ * t * ‖(1 : ℝ → ℂ) e‖ :=
    (positiveAE hp x).mono fun _ he => by simpa using heat_difference ζ ht he
  obtain ⟨z,hz,he⟩ := graphOfDomination (hf.1.sub hg.1) bbOne.1 (graphOne E x)
    (by positivity) hle
  have hx := graphAdd (hf.1.sub hg.1) hg.1 hz (graphBounded E hg x)
  rw [sub_add_cancel] at hx
  have hd : tickFlight E t ζ x - flight E ζ x = z := sub_eq_iff_eq_add.mpr
    (graphUnique (graphBounded E hf x) hx)
  rwa [hd]

end QG.Approximation
