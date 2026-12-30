import QG.Scalar.Integration.LocalTests.RegisteredColourInterval
import QG.Scalar.Scattering.Radial.RadialCorePower
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
import QG.Spectral.Continuous
import QG.Spectral.Powers

/-! Exponential energy tails for the four physical colour compressions.
Only the two fixed exponential weights on a comparable interval are used. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Scattering Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private stone_add from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
open private boundedAdd boundedSub bbSub from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Clipping outside the comparison interval makes the weight bounded
on the whole Fock space. On [d/4, 4d] it is the physical exponential. -/
def newtonColourWeight (d σ e : ℝ) : ℂ :=
  (Real.exp (σ * min (max 0 e) (4*d)) : ℂ)

/-- `sp:I:qu:exp-transfer` · Exponential transfer on the collision core. Only the diagonal
imaginary part at exponents ±1 enters the comparison. -/
def NewtonColourForm (c : Constants) (G : Spectrum completedHilbert) (d : ℝ) : Prop :=
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let W := (base c).F.energy.bounded (newtonColourWeight d σ)
    ∀ v ∈ collisionCore (base c), ∀ y, Graph G.operator v y →
      |(⟪W v, W y⟫_ℂ).im| ≤ c.hbar * d / 2000 * ‖W v‖^2

private theorem colour_weight_bb {d : ℝ} (hd : 0 < d) (σ : ℝ) :
    IsBoundedBorel (newtonColourWeight d σ) := by
  refine ⟨by unfold newtonColourWeight; fun_prop, Real.exp (|σ| * (4*d)), ?_⟩
  intro e
  rw [newtonColourWeight, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (mul_le_mul (le_abs_self σ) (min_le_right _ _)
    (le_min (le_max_left _ _) (by positivity)) (abs_nonneg _))

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C : ℝ} {A : Set ℝ}
    (g : Interval c s visible first stage K near T C A)

private theorem colour_one_side {d t : ℝ} (hd : 0 < d) (ht : |t| ≤ c.hbar⁻¹)
    (form : NewtonColourForm c g.generator d) {σ p : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (src : ∀ e ∈ I, σ * min (max 0 e) (4*d) ≤ p)
    (dst : ∀ e ∈ J, p + d/1000 ≤ σ * min (max 0 e) (4*d))
    {v : completedHilbert.E} (hv : (base c).F.energy.P I v = v) :
    ‖(base c).F.energy.P J (g.flow t v)‖ ≤ Real.exp (-d/2000) * ‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let f := newtonColourWeight d σ
  let W : Op completedHilbert := E.bounded f
  have hf : IsBoundedBorel f := colour_weight_bb hd σ
  have hvW : ‖W v‖ ≤ Real.exp p * ‖v‖ := by
    have hEq : W v = E.bounded (f * ind I) v := by
      rw [← boundedMul E hf (indBB hI), boundedInd E hI, show E.P I v = v from hv]
    rw [hEq]
    apply (E.bounded _).le_of_opNorm_le
    apply boundedNorm E (bbMul hf (indBB hI)) (Real.exp_nonneg _)
    intro e
    by_cases he : e ∈ I
    · rw [Pi.mul_apply, show ind I e = 1 by simp [ind, he], mul_one]
      rw [show f e = _ from newtonColourWeight.eq_def d σ e, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (src e he)
    · simpa only [Pi.mul_apply, show ind I e = 0 by simp [ind, he], mul_zero, norm_zero]
        using Real.exp_nonneg p
  let flow : BoundedInteraction.Group completedHilbert :=
    { U := g.flow
      add := stone_add g.stone
      continuous := fun x => by
        simp_rw [g.stone.1]
        exact continuousBoundedOrbit g.generator x (f := Recognition.wave)
          (by unfold Function.uncurry Recognition.wave; fun_prop)
          zero_le_one (fun s e => (waveNorm s e).le) }
  have hc := c.quantum
  have hRate : 0 ≤ c.hbar * d / 2000 := by positivity
  have hGrowth : ‖W (g.flow t v)‖ ≤ Real.exp (d/2000) * ‖W v‖ := by
    refine (radialCore_norm_le flow g.stone g.core W hRate ?_ t v).trans ?_
    · intro u hu y hy
      obtain ⟨n, _, _, hn⟩ := show u ∈ collisionCore (base c) from hu
      obtain ⟨w,hw,_⟩ := g.step n u (by assumption) hn
      have he : Complex.I • w = y := ((g.stone.2 u w).mpr hw).unique hy
      rw [← he, map_smul, inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, abs_neg]
      exact form σ hσ u (by assumption) w hw
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left ht hRate).trans_eq (by field_simp)
  have hDom (e : ℝ) : ‖ind J e‖ ≤ Real.exp (-(p + d/1000)) * ‖f e‖ := by
    by_cases he : e ∈ J
    · rw [show ind J e = 1 by simp [ind, he], norm_one, show f e = _ from
        newtonColourWeight.eq_def d σ e, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.one_le_exp (by linarith only [dst e he])
    · rw [show ind J e = 0 by simp [ind, he], norm_zero]
      positivity
  obtain ⟨u,hu,huN⟩ := graphOfDomination (indBB hJ).1 hf.1
    (graphBounded E hf (g.flow t v)) (Real.exp_nonneg _) (ae_of_all _ hDom)
  rw [graphUnique hu (graphBounded E (indBB hJ) _), boundedInd E hJ] at huN
  refine huN.trans ?_
  calc
    _ ≤ Real.exp (-(p + d/1000)) * (Real.exp (d/2000) * (Real.exp p * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (hGrowth.trans
        (mul_le_mul_of_nonneg_left hvW (Real.exp_nonneg _))) (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf

/-- At every signed Stone time up to one physical unit, the squared
commutator price in the core test costs at most half the exponent
of the chosen gap. This includes the two sharp edge compressions. -/
theorem newton_colour_energy {d t a b : ℝ} (hd : 0 < d) (ht : |t| ≤ c.hbar⁻¹)
    (form : NewtonColourForm c g.generator d) (ha : d/1000 ≤ a) (hab : a ≤ b)
    (hb : b + d/1000 ≤ 4*d) {v : completedHilbert.E}
    (hv : (base c).F.energy.P (Icc a b) v = v) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let w := g.flow t v
    ‖w - E.P (Icc (a - d/1000) (b + d/1000)) w‖ ≤
      2 * Real.exp (-d/2000) * ‖v‖ := by
  intro E w
  have hLo := colour_one_side g hd ht form (p := -a) (Or.inr rfl)
    measurableSet_Icc (measurableSet_Iio (a := a - d/1000))
    (fun e he => by
      rw [neg_one_mul, neg_le_neg_iff]
      exact le_min (he.1.trans (le_max_right ..)) (by linarith))
    (fun e he => by
      rw [neg_one_mul]
      have h : min (max 0 e) (4*d) ≤ a - d/1000 :=
        min_le_of_left_le (max_le (by linarith) he.le)
      linarith only [h]) hv
  have hHi := colour_one_side g hd ht form (p := b) (Or.inl rfl)
    measurableSet_Icc (measurableSet_Ioi (a := b + d/1000))
    (fun e he => by
      rw [one_mul]
      exact min_le_of_left_le (max_le (by linarith) he.2))
    (fun e he => by
      rw [one_mul]
      exact le_min (he.le.trans (le_max_right ..)) hb) hv
  let l := a - d/1000
  let u := b + d/1000
  have h : (1 : ℝ → ℂ) - ind (Icc l u) = ind (Iio l) + ind (Ioi u) := by
    funext x
    have hlu : l ≤ u := by unfold l u; linarith
    rcases lt_or_ge x l with hx | hx
    · simp [ind, hx, hx.not_ge, (hx.le.trans hlu).not_gt]
    rcases le_or_gt x u with hy | hy
    · simp [ind, hx, hx.not_gt, hy, hy.not_gt]
    · simp [ind, hx, hx.not_gt, hy, hy.not_ge]
  have hSplit := congrArg (fun f => E.bounded f w) h
  simp only [boundedSub E bbOne (indBB measurableSet_Icc), boundedOne, boundedInd E measurableSet_Icc,
    boundedAdd E (indBB measurableSet_Iio) (indBB measurableSet_Ioi),
    boundedInd E measurableSet_Iio, boundedInd E measurableSet_Ioi] at hSplit
  rw [show w - E.P (Icc l u) w = _ from hSplit]
  exact (norm_add_le _ _).trans ((add_le_add hLo hHi).trans_eq (by ring))

end QG.Scalar.Laboratory
