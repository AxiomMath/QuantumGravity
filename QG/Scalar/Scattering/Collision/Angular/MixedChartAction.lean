import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustedBoostedKernel
import QG.Scalar.Scattering.Collision.Angular.AngularOperator

/-! The first angular action on measurable mixed chart sections. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

local instance mixedChartActionPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem boostedOrderedSG_prescription_bound_away_zero
    (c : Constants) (A : CollisionData) (full : Bool) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ futureCone,
      e ≤ c.G * invariantMass P ^ 2 / c.hbar → ∀ b a j i,
        ‖boostedOrderedSG c A full P b a j i‖ ≤ C := by
  cases full
  · exact boostedOrderedSG_bound_away_zero c A e he
  · exact boostedOrderedSG_true_bound_away_zero c A he

/-- The chosen angular kernel acts at fixed physical total. -/
def mixedChartAction_of_prescription (c : Constants) (A : CollisionData) (full : Bool) (f : Four → Angular) : Four → Angular :=
  fun P b j => ∫ a, ∑ i : Hel, boostedOrderedSG c A full P b a j i * f P a i ∂phaseTwo

private theorem measurable_mixedChartAction_integrand_of_prescription (c : Constants) (A : CollisionData) (full : Bool)
    {f : Four → Angular} (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i)) (j : Hel) :
    Measurable (fun z : (Four × Angle) × Angle =>
      ∑ i : Hel, boostedOrderedSG c A full z.1.1 z.1.2 z.2 j i * f z.1.1 z.2 i) := by
  let k (z : (Four × Angle) × Angle) := (z.1.1, (z.1.2, z.2))
  let g (z : (Four × Angle) × Angle) := (z.1.1, z.2)
  have hk : Measurable k := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hg : Measurable g := measurable_fst.fst.prodMk measurable_snd
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  let B (z : Four × (Angle × Angle)) := boostedOrderedSG c A full z.1 z.2.1 z.2.2 j i
  let F (z : Four × Angle) := f z.1 z.2 i
  have hB : Measurable B := measurable_boostedOrderedSG c A full j i
  have hF : Measurable F := hf i
  change Measurable (fun z => (B ∘ k) z * (F ∘ g) z)
  exact (hB.comp hk).mul (hF.comp hg)

theorem measurable_mixedChartAction_of_prescription (c : Constants) (A : CollisionData) (full : Bool) {f : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i)) (j : Hel) :
    Measurable (fun z : Four × Angle => mixedChartAction_of_prescription c A full f z.1 z.2 j) :=
  (measurable_mixedChartAction_integrand_of_prescription c A full hf j).stronglyMeasurable.integral_prod_right'.measurable

/-- A total outside the section's support remains outside the output support. -/
theorem mixedChartAction_eq_zero_of_prescription (c : Constants) (A : CollisionData) (full : Bool) {f : Four → Angular}
    {P : Four} (hf : ∀ a i, f P a i = 0) : ∀ b j, mixedChartAction_of_prescription c A full f P b j = 0 := by
  intro b j
  simp [mixedChartAction_of_prescription, hf]

private theorem norm_mixedChartAction_integrand_le_of_prescription (c : Constants) (A : CollisionData) (full : Bool)
    {f : Four → Angular} {P : Four} {C B : ℝ} (hC : 0 ≤ C)
    (hk : ∀ b a j i, ‖boostedOrderedSG c A full P b a j i‖ ≤ C)
    (hf : ∀ a i, ‖f P a i‖ ≤ B) (a b : Angle) (j : Hel) :
    ‖∑ i : Hel, boostedOrderedSG c A full P b a j i * f P a i‖ ≤ 9 * (C * B) := by
  calc
    _ ≤ ∑ i : Hel, ‖boostedOrderedSG c A full P b a j i * f P a i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Hel, C * B := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (hk b a j i) (hf a i) (norm_nonneg _) hC
    _ = _ := by simp [Fintype.card_prod, Hel, Axis]

theorem norm_mixedChartAction_le_of_prescription (c : Constants) (A : CollisionData) (full : Bool)
    {f : Four → Angular} {P : Four} {C B : ℝ} (hC : 0 ≤ C)
    (hk : ∀ b a j i, ‖boostedOrderedSG c A full P b a j i‖ ≤ C)
    (hf : ∀ a i, ‖f P a i‖ ≤ B) (b : Angle) (j : Hel) :
    ‖mixedChartAction_of_prescription c A full f P b j‖ ≤ (9 * phaseTwo.real univ * C) * B := by
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun a =>
    norm_mixedChartAction_integrand_le_of_prescription c A full hC hk hf a b j)).trans_eq (by ring)

/-- A dimensionless mass floor on the support gives one bound on every
total and spin entry, including the vanishing output off that support. -/
theorem mixedChartAction_bound_away_zero_of_prescription (c : Constants) (A : CollisionData) (full : Bool) {S : Set Four}
    {e : ℝ} (he : 0 < e) (hS : S ⊆ futureCone)
    (hmass : ∀ P ∈ S, e ≤ c.G * invariantMass P ^ 2 / c.hbar) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Four → Angular} {B : ℝ}, 0 ≤ B →
      (∀ P ∉ S, ∀ a i, f P a i = 0) → (∀ P ∈ S, ∀ a i, ‖f P a i‖ ≤ B) →
        ∀ P b j, ‖mixedChartAction_of_prescription c A full f P b j‖ ≤ K * B := by
  obtain ⟨C, hC, hk⟩ := boostedOrderedSG_prescription_bound_away_zero c A full e he
  let K := 9 * phaseTwo.real univ * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro f B hB hzero hbound P b j
  by_cases hP : P ∈ S
  · exact norm_mixedChartAction_le_of_prescription c A full hC (hk P (hS hP) (hmass P hP)) (hbound P hP) b j
  · rw [mixedChartAction_eq_zero_of_prescription c A full (hzero P hP) b j, norm_zero]
    exact mul_nonneg hK hB

/-- The output tensor index of the kernel obeys the screen at its actual
boosted laboratory leg. -/
theorem screen_boostedOrderedSG_output_of_prescription (c : Constants) (A : CollisionData) (full : Bool) {P : Four}
    (hP : P ∈ futureCone) (b a : Angle) (i : Hel) :
    Screen (boostedRestPair P b 1) (Sum.elim (fun j => boostedOrderedSG c A full P b a j i) 0) := by
  classical
  let p := boostedRestPair P a
  let q := boostedRestPair P b
  let t := c.G * invariantMass P ^ 2 / c.hbar
  let b₀ := ⟪a.val, b.val⟫_ℝ
  let w : ℂ := if full then ((pairChargeMultiplier A t b₀ + A.adjust t * A.bump b₀ : ℝ) : ℂ)
    else (pairChargeMultiplier A t b₀ : ℂ)
  let modes (j : Hel) : PairIndex 2 2 → Mode :=
    Sum.elim (fun l => basisMode (p l) (![sc, .inl i] l))
      (fun l => basisMode (q l) (![sc, .inl j] l))
  obtain ⟨L, hL⟩ := tree_multilinear c (signedLegs p q)
  let J := L.toLinearMap (modes i) (Sum.inr 1)
  have htree (j : Hel) : treeEntry c p q ![sc, .inl i] ![sc, .inl j] =
      J (basisMode (q 1) (.inl j)) := by
    unfold treeEntry
    rw [hL]
    change L (modes j) = L (Function.update (modes i) (.inr 1) (basisMode (q 1) (.inl j)))
    congr 1
    funext l
    rcases l with l | l
    · simp [modes]
    · fin_cases l <;> simp [modes]
  have hq : q 1 ≠ 0 := (massShell_boostedRestPair P hP b).1 1
  have hs := screen_basisMode_linear (q 1) hq (w • J)
  have hstate (j : Hel) : (w • J) (basisMode (q 1) (.inl j)) = boostedOrderedSG c A full P b a j i := by
    rw [LinearMap.smul_apply, smul_eq_mul, ← htree]
    cases full
    · rw [boostedOrderedSG_charge c A hP, mul_comm]
      rfl
    · rw [boostedOrderedSG_true_eq c A hP, boostedOrderedSG_charge c A hP]
      simp only [w, t, b₀, ite_true, Complex.ofReal_add, Complex.ofReal_mul]
      ring
  simpa only [Screen, tt, Sum.elim_inl, ← hstate] using hs

private theorem screen_mixedChart_integral {k : Space3} {F : Angle → Hel → ℂ}
    (hint : ∀ i, Integrable (fun a => F a i) phaseTwo)
    (hF : ∀ a, Screen k (Sum.elim (F a) 0)) :
    Screen k (Sum.elim (fun i => ∫ a, F a i ∂phaseTwo) 0) := by
  refine ⟨fun i j => integral_congr_ae (Eventually.of_forall fun a => (hF a).1 i j), ?_, fun j => ?_⟩
  · change (∑ i : Axis, ∫ a, F a (i, i) ∂phaseTwo) = 0
    rw [← integral_finsetSum _ (fun i _ => hint (i, i)), ← integral_zero Angle ℂ]
    exact integral_congr_ae (Eventually.of_forall fun a => (hF a).2.1)
  · change (∑ i : Axis, (k i : ℂ) * ∫ a, F a (i, j) ∂phaseTwo) = 0
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => (hint (i, j)).const_mul (k i : ℂ)), ← integral_zero Angle ℂ]
    exact integral_congr_ae (Eventually.of_forall fun a => (hF a).2.2 j)

/-- An arbitrary bounded measurable input section produces a screened
output on each timelike fibre. -/
theorem screen_mixedChartAction_of_prescription (c : Constants) (A : CollisionData) (full : Bool) {f : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {P : Four} (hP : P ∈ futureCone) {B : ℝ} (hB : ∀ a i, ‖f P a i‖ ≤ B) (b : Angle) :
    Screen (boostedRestPair P b 1) (Sum.elim (mixedChartAction_of_prescription c A full f P b) 0) := by
  let t := c.G * invariantMass P ^ 2 / c.hbar
  have ht : 0 < t :=
    div_pos (mul_pos c.gravity (pow_pos (invariantMass_pos_of_future P hP) _)) c.quantum
  obtain ⟨C, hC, hk⟩ := boostedOrderedSG_prescription_bound_away_zero c A full t ht
  let F (a : Angle) (j : Hel) := ∑ i : Hel, boostedOrderedSG c A full P b a j i * f P a i
  have hint (j : Hel) : Integrable (fun a => F a j) phaseTwo := by
    let G (z : (Four × Angle) × Angle) :=
      ∑ i : Hel, boostedOrderedSG c A full z.1.1 z.1.2 z.2 j i * f z.1.1 z.2 i
    have hg : Measurable G := measurable_mixedChartAction_integrand_of_prescription c A full hf j
    have hG : Measurable (fun a => G ((P, b), a)) := hg.comp (measurable_prodMk_left (x := (P, b)))
    exact Integrable.of_bound hG.aestronglyMeasurable _ (Eventually.of_forall fun a =>
      norm_mixedChartAction_integrand_le_of_prescription c A full hC (hk P hP le_rfl) hB a b j)
  apply screen_mixedChart_integral hint
  intro a
  let K (i : Hel) : Fibre := Sum.elim (fun j => boostedOrderedSG c A full P b a j i) 0
  let G (i : Hel) : Fibre := f P a i • K i
  have hs : Screen (boostedRestPair P b 1) (∑ i, G i) :=
    Finset.sum_induction G (Screen (boostedRestPair P b 1)) (fun _ _ => Boson.screen_add)
      (Boson.screen_zero _) (fun i _ => Boson.screen_smul _ (screen_boostedOrderedSG_output_of_prescription c A full hP b a i))
  have he : (∑ i, G i) = Sum.elim (F a) 0 := by
    funext j
    cases j <;> simp [F, G, K, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact he ▸ hs

def mixedChartAction (c : Constants) (A : CollisionData) (f : Four → Angular) : Four → Angular :=
  mixedChartAction_of_prescription c A false f

theorem measurable_mixedChartAction (c : Constants) (A : CollisionData) {f : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i)) (j : Hel) :
    Measurable (fun z : Four × Angle => mixedChartAction c A f z.1 z.2 j) :=
  measurable_mixedChartAction_of_prescription c A false hf j

theorem mixedChartAction_eq_zero (c : Constants) (A : CollisionData) {f : Four → Angular}
    {P : Four} (hf : ∀ a i, f P a i = 0) : ∀ b j, mixedChartAction c A f P b j = 0 :=
  mixedChartAction_eq_zero_of_prescription c A false hf

theorem norm_mixedChartAction_le (c : Constants) (A : CollisionData)
    {f : Four → Angular} {P : Four} {C B : ℝ} (hC : 0 ≤ C)
    (hk : ∀ b a j i, ‖boostedOrderedSG c A false P b a j i‖ ≤ C)
    (hf : ∀ a i, ‖f P a i‖ ≤ B) (b : Angle) (j : Hel) :
    ‖mixedChartAction c A f P b j‖ ≤ (9 * phaseTwo.real univ * C) * B :=
  norm_mixedChartAction_le_of_prescription c A false hC hk hf b j

theorem mixedChartAction_bound_away_zero (c : Constants) (A : CollisionData) {S : Set Four}
    {e : ℝ} (he : 0 < e) (hS : S ⊆ futureCone)
    (hmass : ∀ P ∈ S, e ≤ c.G * invariantMass P ^ 2 / c.hbar) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Four → Angular} {B : ℝ}, 0 ≤ B →
      (∀ P ∉ S, ∀ a i, f P a i = 0) → (∀ P ∈ S, ∀ a i, ‖f P a i‖ ≤ B) →
        ∀ P b j, ‖mixedChartAction c A f P b j‖ ≤ K * B :=
  mixedChartAction_bound_away_zero_of_prescription c A false he hS hmass

theorem screen_boostedOrderedSG_output (c : Constants) (A : CollisionData) {P : Four}
    (hP : P ∈ futureCone) (b a : Angle) (i : Hel) :
    Screen (boostedRestPair P b 1) (Sum.elim (fun j => boostedOrderedSG c A false P b a j i) 0) :=
  screen_boostedOrderedSG_output_of_prescription c A false hP b a i

theorem screen_mixedChartAction (c : Constants) (A : CollisionData) {f : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {P : Four} (hP : P ∈ futureCone) {B : ℝ} (hB : ∀ a i, ‖f P a i‖ ≤ B) (b : Angle) :
    Screen (boostedRestPair P b 1) (Sum.elim (mixedChartAction c A f P b) 0) :=
  screen_mixedChartAction_of_prescription c A false hf hP hB b

end QG.Scalar.Scattering
