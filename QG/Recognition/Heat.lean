import QG.Recognition.WordLaws

/-! Exponential smoothing and its two weighted operators on the positive
half-line. The extension at negative energies is bounded. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {B : Spectrum H}

def heat (e : ℝ) : ℂ := Real.exp (-max 0 e)

def heatLift := liftForm * heat

def heatForm := liftForm * heatLift

theorem heatPos (e : ℝ) : heatLift e ≠ 0 := by
  unfold heatLift liftForm heat scaleForm
  simp only [Pi.mul_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

theorem heatBB : IsBoundedBorel heat := by
  refine ⟨by unfold heat; fun_prop, 1, fun x => ?_⟩
  rw [heat, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  simp

theorem liftStar : star liftForm = liftForm := by ext; simp [liftForm]

theorem heatStar : star heatLift = heatLift := by
  ext x
  simp only [heatLift, Pi.star_apply, Pi.mul_apply, liftForm, heat, Complex.star_def,
    map_mul, Complex.conj_ofReal]

theorem heatFormEq (e : ℝ) :
    heatForm e = ((1 + max 0 e) * Real.exp (-max 0 e) : ℝ) := by
  have he : scaleForm e ^ 2 = 1 + max 0 e := Real.sq_sqrt (by positivity)
  rw [heatForm, heatLift, Pi.mul_apply, Pi.mul_apply, ← mul_assoc, ← sq, liftForm,
    ← Complex.ofReal_pow, he, heat, Complex.ofReal_mul]

theorem heatFormBound (e : ℝ) : ‖heatForm e‖ ≤ 1 := by
  rw [heatFormEq, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.exp_neg,
    ← div_eq_mul_inv, div_le_one (Real.exp_pos _), add_comm]
  exact Real.add_one_le_exp _

theorem heatFormBB : IsBoundedBorel heatForm :=
  ⟨by unfold heatForm heatLift liftForm scaleForm heat; fun_prop, 1, heatFormBound⟩

theorem heatLiftBB : IsBoundedBorel heatLift := by
  refine ⟨liftMeas.mul heatBB.1, 1, fun e => ?_⟩
  have hb := heatFormBound e
  have he : 1 ≤ ‖liftForm e‖ := by
    rw [liftForm, scaleForm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (le_max_left _ _))
  rw [heatForm, Pi.mul_apply, norm_mul] at hb
  exact (le_mul_of_one_le_left (norm_nonneg _) he).trans hb

theorem smoothImage (hp : B.nonnegative) (v : H.E) :
    ∃ u : B.root.domain, (u : H.E) = B.bounded heat v ∧
      formEmbedding hp u = B.bounded heatLift v := by
  have hh := multOnBounded B liftMeas heatBB heatLiftBB v
  let u : B.root.domain := ⟨_, (rootIffLift hp _).mpr hh.choose⟩
  exact ⟨u, rfl, hh.choose_spec⟩

theorem heatLiftPair (hp : B.nonnegative) (v : H.E) (w : B.root.domain) :
    ⟪B.bounded heatLift v, formEmbedding hp w⟫_ℂ = ⟪v, B.bounded heatForm w⟫_ℂ := by
  have ha := multOnBounded B liftMeas heatLiftBB heatFormBB v
  have hb := formEmbeddingGraph hp w
  have hs : (B.mult liftForm).IsFormalAdjoint (B.mult liftForm) :=
    realSymmetric B (f := scaleForm) (by unfold scaleForm; fun_prop)
  have he := hs ⟨_, ha.choose⟩ ⟨_, hb.choose⟩
  rw [ha.choose_spec, hb.choose_spec] at he
  have hstar : star heatForm = heatForm := by rw [heatForm, star_mul, heatStar, liftStar, mul_comm]
  change ⟪B.bounded heatForm v, (w : H.E)⟫_ℂ = ⟪B.bounded heatLift v, formEmbedding hp w⟫_ℂ at he
  rw [← he, ← ContinuousLinearMap.adjoint_inner_right, boundedAdj B heatFormBB, hstar]

theorem heatLiftSquare (e : ℝ) (he : 0 ≤ e) :
    ‖heatLift e‖ ^ 2 = (1 + e) * Real.exp (-2 * e) := by
  rw [heatLift, Pi.mul_apply, norm_mul, mul_pow, liftSq he, heat, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, max_eq_right he, sq, ← Real.exp_add, show -e + -e = -2 * e by ring]

theorem heatLiftNorm (hp : B.nonnegative) (v : H.E) :
    ‖B.bounded heatLift v‖ ^ 2 = ∫ e, (1 + e) * Real.exp (-2 * e) ∂B.law v := by
  let := B.finite v
  rw [boundedEval B heatLiftBB]
  apply (((fromSpectral B).repr v).norm (bbLp (B.law v) heatLiftBB)).trans
  exact integral_congr_ae ((positiveAE hp v).mono heatLiftSquare)

theorem heatDiagonal (hp : B.nonnegative) (v : H.E) :
    (∫ e, (1 + e) * Real.exp (-e) ∂B.law v) = (⟪v, B.bounded heatForm v⟫_ℂ).re := by
  apply Complex.ofReal_injective
  have he : ⟪v, B.bounded heatForm v⟫_ℂ = ↑(∫ e, (1 + e) * Real.exp (-e) ∂B.law v) := by
    rw [boundedDiag _ heatFormBB, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [positiveAE hp v] with e h
    rw [heatFormEq, max_eq_right h]
  rw [he, Complex.ofReal_re]

end QG.Recognition
