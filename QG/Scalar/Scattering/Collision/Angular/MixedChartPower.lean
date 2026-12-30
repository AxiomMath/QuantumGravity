import QG.Scalar.Scattering.Collision.Angular.MixedChartAction

/-! Composition of the physical angular action in the boosted chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- Contraction against one angular input section in the canonical phase measure. -/
def angularFibreAction (B : AngularKernel) (u : Angular) : Angular :=
  fun b j => ∫ a, ∑ i : Hel, B b a j i * u a i ∂phaseTwo

private theorem measurable_angularIndex {u : Angular} (hu : ∀ i, Measurable (fun a => u a i)) :
    Measurable (fun x : AngularIndex => u x.1 x.2) :=
  measurable_from_prod_countable_left hu

private theorem angularAction_eq_act {B : AngularKernel} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∀ v u i j, ‖B v u i j‖ ≤ C) {u : Angular}
    (hu : ∀ i, Measurable (fun a => u a i)) {M : ℝ} (hM : ∀ a i, ‖u a i‖ ≤ M)
    (x : AngularIndex) :
    angularFibreAction B u x.1 x.2 =
      (AngularKernel.boundedFibre B C hC hm hb).act angularPhase (fun y => u y.1 y.2) x := by
  let K := AngularKernel.boundedFibre B C hC hm hb
  have hk : Measurable (fun y : AngularIndex => K.value x y) :=
    K.measurable.comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun y : AngularIndex => K.value x y * u y.1 y.2) angularPhase := by
    refine Integrable.of_bound (hk.mul (measurable_angularIndex hu)).aestronglyMeasurable
      (C * M) (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul (hb x.1 y.1 x.2 y.2) (hM y.1 y.2) (norm_nonneg _) hC
  change _ = ∫ y, K.value x y * u y.1 y.2 ∂phaseTwo.prod Measure.count
  rw [integral_prod _ hint]
  simp only [angularFibreAction, integral_count, K, AngularKernel.boundedFibre]

private theorem angularAction_comp {B D : AngularKernel} {C E : ℝ}
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hmB : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hmD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j))
    (hb : ∀ v u i j, ‖B v u i j‖ ≤ C)
    (hd : ∀ v u i j, ‖D v u i j‖ ≤ E) {u : Angular}
    (hu : ∀ i, Measurable (fun a => u a i)) {M N : ℝ}
    (hM : ∀ a i, ‖u a i‖ ≤ M)
    (hDu : ∀ i, Measurable (fun a => angularFibreAction D u a i))
    (hN : ∀ a i, ‖angularFibreAction D u a i‖ ≤ N) :
    angularFibreAction B (angularFibreAction D u) = angularFibreAction (angularMul B D) u := by
  funext b j
  let K := AngularKernel.boundedFibre B C hC hmB hb
  let J := AngularKernel.boundedFibre D E hE hmD hd
  have hi : Integrable (fun x : AngularIndex => u x.1 x.2) angularPhase :=
    Integrable.of_bound (measurable_angularIndex hu).aestronglyMeasurable M
      (Eventually.of_forall fun x => hM x.1 x.2)
  rw [angularAction_eq_act hC hmB hb hDu hN (b, j)]
  have he (x : AngularIndex) : angularFibreAction D u x.1 x.2 = J.act angularPhase
      (fun y => u y.1 y.2) x := angularAction_eq_act hE hmD hd hu hM x
  simp_rw [he]
  rw [← BoundedFibreKernel.act_comp angularPhase K J hi]
  let R := (9 * (C * E)) * phaseTwo.real univ
  rw [angularAction_eq_act (show 0 ≤ R by positivity) (measurable_angularMul hmB hmD)
      (norm_angularMul_le hb hd) hu hM (b, j)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change (K.comp angularPhase J).value (b, j) z * u z.1 z.2 =
    angularMul B D b z.1 j z.2 * u z.1 z.2
  exact congrArg (fun w : ℂ => w * u z.1 z.2)
    (angularMul_fibre_comp B D C E hC hE hmB hmD hb hd (b, j) z)

theorem measurable_mixedChartAction_iterate_of_prescription (c : Constants) (A : CollisionData) (full : Bool)
    {f : Four → Angular} (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i)) :
    ∀ n i, Measurable (fun z : Four × Angle => (mixedChartAction_of_prescription c A full)^[n] f z.1 z.2 i) := by
  intro n
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact measurable_mixedChartAction_of_prescription c A full ih

private theorem measurable_angularFibreAction {B : AngularKernel}
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    {u : Angular} (hu : ∀ i, Measurable (fun a => u a i)) (j : Hel) :
    Measurable (fun b => angularFibreAction B u b j) := by
  have h : Measurable (fun z : Angle × Angle => ∑ i : Hel, B z.1 z.2 j i * u z.2 i) :=
    Finset.measurable_fun_sum _ fun i _ => (hm j i).mul ((hu i).comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := phaseTwo)).measurable

private theorem norm_angularFibreAction_le {B : AngularKernel} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∀ b a j i, ‖B b a j i‖ ≤ C)
    {u : Angular} (hu : ∀ i, Measurable (fun a => u a i)) {M : ℝ}
    (hM : ∀ a i, ‖u a i‖ ≤ M) (b : Angle) (j : Hel) :
    ‖angularFibreAction B u b j‖ ≤ M * C * angularPhase.real univ := by
  rw [angularAction_eq_act hC hm hb hu hM (b, j)]
  change ‖∫ x, B b x.1 j x.2 * u x.1 x.2 ∂angularPhase‖ ≤ _
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => by
    rw [norm_mul, mul_comm M C]
    exact mul_le_mul (hb b x.1 j x.2) (hM x.1 x.2) (norm_nonneg _) hC)

private theorem angularFibreAction_iterate {B : AngularKernel} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∀ b a j i, ‖B b a j i‖ ≤ C) {u : Angular}
    (hu : ∀ i, Measurable (fun a => u a i)) {M : ℝ} (hM : ∀ a i, ‖u a i‖ ≤ M) :
    ∀ n, (angularFibreAction B)^[n+1] u = angularFibreAction (angularPower B n) u := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    let D := angularPower B n
    let E := C * (9 * phaseTwo.real univ * C) ^ n
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hmD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j) :=
      measurable_angularPower hm n
    have hd : ∀ b a j i, ‖D b a j i‖ ≤ E := norm_angularPower_le hb n
    rw [Function.iterate_succ_apply', ih]
    exact angularAction_comp hC hE hm hmD hb hd hu hM (measurable_angularFibreAction hmD hu)
      (norm_angularFibreAction_le hE hmD hd hu hM)

private theorem mixedChartAction_iterate_eval_of_prescription (c : Constants) (A : CollisionData) (full : Bool) (P : Four)
    (f : Four → Angular) :
    ∀ n, (mixedChartAction_of_prescription c A full)^[n] f P = (angularFibreAction (boostedOrderedSG c A full P))^[n] (f P) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact congrArg (angularFibreAction (boostedOrderedSG c A full P)) ih

theorem measurable_boostedAngularFibre_of_prescription (c : Constants) (A : CollisionData) (full : Bool)
    (P : Four) (i j : Hel) : Measurable (fun z : Angle × Angle =>
      boostedOrderedSG c A full P z.1 z.2 i j) := by
  let F (z : Four × (Angle × Angle)) := boostedOrderedSG c A full z.1 z.2.1 z.2.2 i j
  let q : Angle × Angle → Four × (Angle × Angle) := Prod.mk P
  have hF : Measurable F := measurable_boostedOrderedSG c A full i j
  have hq : Measurable q := measurable_prodMk_left
  change Measurable (F ∘ q)
  exact hF.comp hq

set_option maxHeartbeats 600000 in
/-- The \(n+1\)-st chart action at a timelike total is the integral of
the original \(n+1\)-fold angular kernel against the initial section. -/
theorem mixedChartAction_iterate_of_prescription (c : Constants) (A : CollisionData) (full : Bool)
    {f : Four → Angular} (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {P : Four} (hP : P ∈ futureCone) {M : ℝ} (hM : ∀ a i, ‖f P a i‖ ≤ M) :
    ∀ n, (mixedChartAction_of_prescription c A full)^[n+1] f P =
      angularFibreAction (angularPower (boostedOrderedSG c A full P) n) (f P) := by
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
  have hfu (i : Hel) : Measurable (fun a => f P a i) :=
    (hf i).comp (measurable_prodMk_left (x := P))
  intro n
  have hker := angularFibreAction_iterate (B := B) (C := C) (u := f P) (M := M)
    hC hm hb hfu hM n
  change _ = angularFibreAction (angularPower B n) (f P)
  exact (mixedChartAction_iterate_eval_of_prescription c A full P f (n+1)).trans hker

theorem measurable_mixedChartAction_iterate (c : Constants) (A : CollisionData)
    {f : Four → Angular} (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i)) :
    ∀ n i, Measurable (fun z : Four × Angle => (mixedChartAction c A)^[n] f z.1 z.2 i) :=
  measurable_mixedChartAction_iterate_of_prescription c A false hf

theorem measurable_boostedAngularFibre (c : Constants) (A : CollisionData)
    (P : Four) (i j : Hel) : Measurable (fun z : Angle × Angle =>
      boostedOrderedSG c A false P z.1 z.2 i j) :=
  measurable_boostedAngularFibre_of_prescription c A false P i j

theorem mixedChartAction_iterate (c : Constants) (A : CollisionData)
    {f : Four → Angular} (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {P : Four} (hP : P ∈ futureCone) {M : ℝ} (hM : ∀ a i, ‖f P a i‖ ≤ M) :
    ∀ n, (mixedChartAction c A)^[n+1] f P =
      angularFibreAction (angularPower (boostedOrderedSG c A false P) n) (f P) :=
  mixedChartAction_iterate_of_prescription c A false hf hP hM

end QG.Scalar.Scattering
