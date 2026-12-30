import QG.Scalar.Scattering.Collision.Angular.MixedChartPower
import QG.Scalar.Scattering.Collision.Angular.AngularPairSeries

/-! The iterated mixed chart action paired on a fixed total band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

local instance mixedChartSeriesPairingPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The conjugate-linear output test paired with an input section at fixed total. -/
def mixedChartSpinPair (f g : Four → Angular) (P : Four) : ℂ :=
  ∫ b, ∑ j : Hel, conj (g P b j) * f P b j ∂phaseTwo

theorem measurable_mixedChartSpinPair {f g : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    (hg : ∀ j, Measurable (fun z : Four × Angle => g z.1 z.2 j)) :
    Measurable (mixedChartSpinPair f g) := by
  have h : Measurable (fun z : Four × Angle => ∑ j : Hel, conj (g z.1 z.2 j) * f z.1 z.2 j) :=
    Finset.measurable_fun_sum _ fun j _ => (Complex.continuous_conj.measurable.comp (hg j)).mul (hf j)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem norm_mixedChartSpinPair_le {f g : Four → Angular} {P : Four} {U V : ℝ}
    (hV : 0 ≤ V) (hf : ∀ a i, ‖f P a i‖ ≤ U) (hg : ∀ b j, ‖g P b j‖ ≤ V) :
    ‖mixedChartSpinPair f g P‖ ≤ (phaseTwo.real univ * 9) * (V * U) := by
  have hdom (b : Angle) : ‖∑ j : Hel, conj (g P b j) * f P b j‖ ≤ 9 * (V * U) := by
    calc
      _ ≤ ∑ j : Hel, ‖conj (g P b j) * f P b j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Hel, V * U := Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hg b j) (hf b j) (norm_nonneg _) hV
      _ = 9 * (V * U) := by norm_num [Hel, Axis, Fintype.card_prod]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hdom)).trans_eq (by ring)

private theorem angularPair_eq_angularFibreAction {B : AngularKernel} {u v : Angular}
    {C U : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∀ b a j i, ‖B b a j i‖ ≤ C)
    (hmu : ∀ i, Measurable (fun a => u a i)) (hu : ∀ a i, ‖u a i‖ ≤ U) :
    angularPair B u v = ∫ b, ∑ j : Hel, conj (v b j) * angularFibreAction B u b j ∂phaseTwo := by
  unfold angularPair
  congr 1
  funext b
  have hterm (j i : Hel) : Integrable (fun a => B b a j i * u a i) phaseTwo := by
    have hmB : Measurable (fun a => B b a j i) :=
      (hm j i).comp (measurable_prodMk_left (x := b))
    refine Integrable.of_bound (hmB.mul (hmu i)).aestronglyMeasurable (C * U)
      (Eventually.of_forall fun a => ?_)
    rw [norm_mul]
    exact mul_le_mul (hb b a j i) (hu a i) (norm_nonneg _) hC
  have hint (j : Hel) :
      Integrable (fun a => conj (v b j) * ∑ i : Hel, B b a j i * u a i) phaseTwo :=
    (integrable_finsetSum _ (fun i _ => hterm j i)).const_mul _
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hint j)]
  simp only [angularFibreAction, integral_const_mul]

/-- The coefficient indexed by (n) is the pairing of the (n+1)-st
chart action, with no count or phase factors omitted. -/
theorem mixedChartSpinPair_iterate_of_prescription (c : Constants) (A : CollisionData) (full : Bool) {f g : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {P : Four} (hP : P ∈ futureCone) {U : ℝ} (hU : ∀ a i, ‖f P a i‖ ≤ U) (n : ℕ) :
    mixedChartSpinPair ((mixedChartAction_of_prescription c A full)^[n+1] f) g P =
      angularPair (angularPower (boostedOrderedSG c A full P) n) (f P) (g P) := by
  let B := boostedOrderedSG c A full P
  let t := c.G * invariantMass P ^ 2 / c.hbar
  have ht : 0 < t := by
    change 0 < c.G * invariantMass P ^ 2 / c.hbar
    exact div_pos (mul_pos c.gravity (pow_pos (invariantMass_pos_of_future P hP) 2)) c.quantum
  obtain ⟨C, hC, hk⟩ := boostedOrderedSG_prescription_bound_away_zero c A full t ht
  have hMass : t ≤ c.G * invariantMass P ^ 2 / c.hbar := (le_rfl : t ≤ t)
  have hb : ∀ v u i j, ‖B v u i j‖ ≤ C := hk P hP hMass
  have hm (i j : Hel) : Measurable (fun z : Angle × Angle => B z.1 z.2 i j) :=
    measurable_boostedAngularFibre_of_prescription c A full P i j
  have hmu (i : Hel) : Measurable (fun a => f P a i) := (hf i).comp measurable_prodMk_left
  have hC' : 0 ≤ C * (9 * phaseTwo.real univ * C) ^ n := by positivity
  have hpair := angularPair_eq_angularFibreAction (B := angularPower B n)
    (u := f P) (v := g P) hC' (measurable_angularPower hm n) (norm_angularPower_le hb n) hmu hU
  unfold mixedChartSpinPair
  rw [mixedChartAction_iterate_of_prescription c A full hf hP hU n]
  exact hpair.symm

private theorem norm_chart_iterate_on_fibre_of_prescription (c : Constants) (A : CollisionData) (full : Bool)
    {P : Four} {C U : ℝ} {f : Four → Angular} (hC : 0 ≤ C)
    (hb : ∀ b a j i, ‖boostedOrderedSG c A full P b a j i‖ ≤ C)
    (hU : ∀ a i, ‖f P a i‖ ≤ U) :
    ∀ n b j, ‖(mixedChartAction_of_prescription c A full)^[n] f P b j‖ ≤ (9 * phaseTwo.real univ * C) ^ n * U := by
  intro n
  induction n with
  | zero => simpa using hU
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro b j
    exact (norm_mixedChartAction_le_of_prescription c A full hC hb ih b j).trans_eq (by rw [pow_succ]; ring)

private theorem angularSeries_coefficient_le (n : ℕ) :
    ‖Complex.I ^ (n+1) / ((n+1).factorial : ℂ)‖ ≤ (n.factorial : ℝ)⁻¹ := by
  simp only [norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast, one_div]
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))

set_option maxHeartbeats 1000000 in
/-- Interchange the angular exponential with the physical total integral.
The finite measure is supported on a future-timelike set with a uniform
positive dimensionless mass floor. The two sections have pointwise bounds
on that set. The sum starts with the first power. -/
theorem mixedChartSpinPair_angularSeries_hasSum_of_prescription (c : Constants) (A : CollisionData) (full : Bool)
    (μ : Measure Four) [IsFiniteMeasure μ] {S : Set Four} (hμ : ∀ᵐ P ∂μ, P ∈ S)
    (hS : S ⊆ futureCone) {e : ℝ} (he : 0 < e)
    (hmass : ∀ P ∈ S, e ≤ c.G * invariantMass P ^ 2 / c.hbar)
    {f g : Four → Angular} {U V : ℝ} (hV₀ : 0 ≤ V)
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    (hg : ∀ j, Measurable (fun z : Four × Angle => g z.1 z.2 j))
    (hU : ∀ P ∈ S, ∀ a i, ‖f P a i‖ ≤ U) (hV : ∀ P ∈ S, ∀ b j, ‖g P b j‖ ≤ V) :
    HasSum (fun n : ℕ => (Complex.I ^ (n+1) / ((n+1).factorial : ℂ)) *
      ∫ P, mixedChartSpinPair ((mixedChartAction_of_prescription c A full)^[n+1] f) g P ∂μ)
      (∫ P, angularPair (angularSeries (boostedOrderedSG c A full P)) (f P) (g P) ∂μ) := by
  obtain ⟨C, hC, hk⟩ := boostedOrderedSG_prescription_bound_away_zero c A full e he
  let R := 9 * phaseTwo.real univ * C
  let J := phaseTwo.real univ * 9
  let a (n : ℕ) : ℂ := Complex.I ^ (n+1) / ((n+1).factorial : ℂ)
  let F (n : ℕ) (P : Four) := a n * mixedChartSpinPair ((mixedChartAction_of_prescription c A full)^[n+1] f) g P
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hdom (n : ℕ) : ∀ᵐ P ∂μ, ‖F n P‖ ≤
      (n.factorial : ℝ)⁻¹ * (J * (V * (R ^ (n+1) * U))) := by
    filter_upwards [hμ] with P hP
    have hpower := norm_chart_iterate_on_fibre_of_prescription c A full (P := P) (f := f) hC
      (hk P (hS hP) (hmass P hP)) (hU P hP) (n+1)
    have h := norm_mixedChartSpinPair_le hV₀ hpower (hV P hP)
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul (angularSeries_coefficient_le n) h (norm_nonneg _) (by positivity)
  have hmF (n : ℕ) : Measurable (F n) :=
    measurable_const.mul (measurable_mixedChartSpinPair (measurable_mixedChartAction_iterate_of_prescription c A full hf (n+1)) hg)
  have hi (n : ℕ) : Integrable (F n) μ :=
    Integrable.of_bound (hmF n).aestronglyMeasurable _ (hdom n)
  have hs : Summable (fun n => ∫ P, ‖F n P‖ ∂μ) := by
    apply (((NormedSpace.expSeries_div_hasSum_exp R).summable).mul_left
      ((J * V * U * R) * μ.real univ)).of_norm_bounded
    intro n
    have hnonneg : 0 ≤ ∫ P, ‖F n P‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have hdom' : ∀ᵐ P ∂μ, ‖‖F n P‖‖ ≤
        (n.factorial : ℝ)⁻¹ * (J * (V * (R ^ (n+1) * U))) :=
      (hdom n).mono fun P hP => by rwa [Real.norm_of_nonneg (norm_nonneg _)]
    have h := norm_integral_le_of_norm_le_const (μ := μ) hdom'
    rw [Real.norm_of_nonneg hnonneg] at h ⊢
    exact h.trans_eq (by rw [pow_succ]; ring)
  have hlim : (fun P => ∑' n, F n P) =ᵐ[μ]
      (fun P => angularPair (angularSeries (boostedOrderedSG c A full P)) (f P) (g P)) := by
    filter_upwards [hμ] with P hP
    let B := boostedOrderedSG c A full P
    have hm (i j : Hel) : Measurable (fun z : Angle × Angle => B z.1 z.2 i j) :=
      measurable_boostedAngularFibre_of_prescription c A full P i j
    have hmu (i : Hel) : Measurable (fun a => f P a i) := (hf i).comp measurable_prodMk_left
    have hmv (j : Hel) : Measurable (fun b => g P b j) := (hg j).comp measurable_prodMk_left
    apply HasSum.tsum_eq
    simp only [F, a, mixedChartSpinPair_iterate_of_prescription c A full hf (hS hP) (hU P hP)]
    exact angularPair_angularSeries_hasSum (B := B) hC hV₀ hm
      (hk P (hS hP) (hmass P hP)) hmu hmv (hU P hP) (hV P hP)
  rw [← integral_congr_ae hlim]
  simp_rw [← integral_const_mul]
  exact hasSum_integral_of_summable_integral_norm hi hs

theorem mixedChartSpinPair_iterate (c : Constants) (A : CollisionData) {f g : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {P : Four} (hP : P ∈ futureCone) {U : ℝ} (hU : ∀ a i, ‖f P a i‖ ≤ U) (n : ℕ) :
    mixedChartSpinPair ((mixedChartAction c A)^[n+1] f) g P =
      angularPair (angularPower (boostedOrderedSG c A false P) n) (f P) (g P) :=
  mixedChartSpinPair_iterate_of_prescription c A false hf hP hU n

theorem mixedChartSpinPair_angularSeries_hasSum (c : Constants) (A : CollisionData)
    (μ : Measure Four) [IsFiniteMeasure μ] {S : Set Four} (hμ : ∀ᵐ P ∂μ, P ∈ S)
    (hS : S ⊆ futureCone) {e : ℝ} (he : 0 < e)
    (hmass : ∀ P ∈ S, e ≤ c.G * invariantMass P ^ 2 / c.hbar)
    {f g : Four → Angular} {U V : ℝ} (hV₀ : 0 ≤ V)
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    (hg : ∀ j, Measurable (fun z : Four × Angle => g z.1 z.2 j))
    (hU : ∀ P ∈ S, ∀ a i, ‖f P a i‖ ≤ U) (hV : ∀ P ∈ S, ∀ b j, ‖g P b j‖ ≤ V) :
    HasSum (fun n : ℕ => (Complex.I ^ (n+1) / ((n+1).factorial : ℂ)) *
      ∫ P, mixedChartSpinPair ((mixedChartAction c A)^[n+1] f) g P ∂μ)
      (∫ P, angularPair (angularSeries (boostedOrderedSG c A false P)) (f P) (g P) ∂μ) :=
  mixedChartSpinPair_angularSeries_hasSum_of_prescription c A false μ hμ hS he hmass hV₀ hf hg hU hV

end QG.Scalar.Scattering
