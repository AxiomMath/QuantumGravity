import QG.Recognition.Domination
import QG.Recognition.Uniform

/-! K2 domination in both directions. The three squared norms of T, T+1 and
T+i suffice to recover the complex matrix entries of T. -/

noncomputable section
open Finsupp (linearCombination linearCombination_apply)
open scoped ComplexOrder InnerProductSpace ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ} {H : Hilbert}

theorem necessaryDomination (C : Continuum hbar) : InvariantDomination C.kernel := by
  intro L hl hd hinv
  obtain ⟨T, ht, hb, he⟩ := dominatedOperator (continuumTotal C) L hl hd
  have hc (z : Label) (x : C.H.E) : T (C.D.S.act (.disp z) x) = C.D.S.act (.disp z) (T x) :=
    (invariantIffCommutes (continuumTotal C) he (C.D.S.act (.disp z)).toLinearIsometry
      (C.D.S.act _).surjective (List.cons (.disp z)) (fun _ => rfl)).mp (hinv z) x
  obtain ⟨c, hT⟩ := C.irreducible T hc
  have hn : ‖C.D.S.vacuum‖ = 1 := by
    have hs : ‖C.D.S.vacuum‖ ^ 2 = 1 := columnUnit C.D.S []
    nlinarith [norm_nonneg C.D.S.vacuum]
  have hc0 := ht.inner_nonneg_right C.D.S.vacuum
  rw [hT, inner_smul_right, C.D.S.normalized, mul_one] at hc0
  have hc1 := (ContinuousLinearMap.opNorm_le_iff zero_le_one).mp hb C.D.S.vacuum
  rw [hT, norm_smul, hn, mul_one, one_mul] at hc1
  have hr : (c.re : ℂ) = c := Complex.ext rfl (Complex.nonneg_iff.mp hc0).2
  refine ⟨c.re, ⟨(Complex.nonneg_iff.mp hc0).1, c.re_le_norm.trans hc1⟩, fun w u => ?_⟩
  rw [he, hT, inner_smul_right, hr]
  rfl

variable {D : Dynamics H hbar}

theorem contractionGram (hk : InvariantDomination (Matrix.gram ℂ D.S.column))
    (T : Op H) (hT : ∀ z v, T (D.S.act (.disp z) v) = D.S.act (.disp z) (T v)) (ht : ‖T‖ ≤ 1) :
    ∃ c : ℂ, ∀ w u, ⟪T (D.S.column w), T (D.S.column u)⟫_ℂ = c * ⟪D.S.column w, D.S.column u⟫_ℂ := by
  let v := D.S.column
  let w := T ∘ v
  have hd : (Matrix.gram ℂ v - Matrix.gram ℂ w).PosSemidef := by
    apply (dominatedGram _ _).mpr
    intro f
    have he : linearCombination ℂ w f = T (linearCombination ℂ v f) := by
      simp only [w, Function.comp_apply, linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    rw [he]
    simpa only [one_mul] using (ContinuousLinearMap.opNorm_le_iff zero_le_one).mp ht
      (linearCombination ℂ v f)
  have hi (z : Label) (x y : Words) :
      ⟪w (.disp z :: x), w (.disp z :: y)⟫_ℂ = ⟪w x, w y⟫_ℂ := by
    simp only [w, v, Function.comp_apply, System.column, hT, LinearIsometryEquiv.inner_map_map]
  obtain ⟨c, _, hc⟩ := hk _ (gram_positive w) hd hi
  exact ⟨c, hc⟩

theorem commutingGram (hk : InvariantDomination (Matrix.gram ℂ D.S.column))
    (T : Op H) (hT : ∀ z v, T (D.S.act (.disp z) v) = D.S.act (.disp z) (T v)) :
    ∃ c : ℂ, ∀ w u, ⟪T (D.S.column w), T (D.S.column u)⟫_ℂ = c * ⟪D.S.column w, D.S.column u⟫_ℂ := by
  let r := ‖T‖ + 1
  have hr : 0 < r := by unfold r; positivity
  let B := ((r : ℂ)⁻¹) • T
  have hb : ‖B‖ ≤ 1 := by
    unfold B
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have hc (z : Label) (x : H.E) : B (D.S.act (.disp z) x) = D.S.act (.disp z) (B x) := by
    simp only [B, smul_apply, hT, map_smul]
  obtain ⟨c, h⟩ := contractionGram hk B hc hb
  have he (x : H.E) : (r : ℂ) • B x = T x :=
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne') _
  refine ⟨(r : ℂ) * conj (r : ℂ) * c, fun w u => ?_⟩
  rw [← he, ← he (D.S.column u), inner_smul_left, inner_smul_right, h]
  ring

theorem crossTerm {x y z w : H.E} {a b c : ℂ}
    (ha : ⟪z, w⟫_ℂ = a * ⟪x, y⟫_ℂ)
    (hb : ⟪z + x, w + y⟫_ℂ = b * ⟪x, y⟫_ℂ)
    (hc : ⟪z + Complex.I • x, w + Complex.I • y⟫_ℂ = c * ⟪x, y⟫_ℂ) :
    ⟪x, w⟫_ℂ = ((b - a - 1 + Complex.I * (c - a - 1)) / 2) * ⟪x, y⟫_ℂ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    neg_mul] at hb hc
  linear_combination (norm := ring_nf) hb / 2 + Complex.I * hc / 2 -
    (1 + Complex.I) * ha / 2
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul], Complex.I_sq]
  ring

theorem irreducibleOfDomination (hv : Total D.S.column)
    (hk : InvariantDomination (Matrix.gram ℂ D.S.column)) : Irreducible D := by
  intro T hT
  obtain ⟨a, ha⟩ := commutingGram hk T hT
  obtain ⟨b, hb⟩ := commutingGram hk (T + 1) (by intro z x; simp [hT])
  obtain ⟨c, hc⟩ := commutingGram hk (T + Complex.I • (1 : Op H)) (by intro z x; simp [hT])
  let d := (b - a - 1 + Complex.I * (c - a - 1)) / 2
  have he : T = d • (1 : Op H) := by
    apply onTotal hv
    intro u
    apply eqByTotal hv
    intro w
    rw [smul_apply, one_apply_eq_self, inner_smul_right]
    exact crossTerm (H := H) (ha w u) (hb w u) (hc w u)
  exact ⟨d, fun v => DFunLike.congr_fun he v⟩

end QG.Recognition
