import QG.ScalarModel.BlackHoles.SpatialGuard
import QG.Scalar.Fields.Occupation.Rounding

/-! Finite spatial cell bands and additive shell statistics of the two-leg transform. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel BH

private theorem cellEnergy_tendsto_zero : Tendsto Guard.cellEnergy atTop (𝓝 0) := by
  have hdenom : Tendsto (fun a : ℕ => 1 + (a : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun a => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  change Tendsto (fun a : ℕ => (64 / (1 + (a : ℝ))) ^ 16) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero, zero_pow (by decide : (16 : ℕ) ≠ 0)]
    using (hdenom.inv_tendsto_atTop.const_mul (64 : ℝ)).pow 16

private theorem finite_spatialCells (j : ℕ) :
    {a : ℕ | Guard.cellEnergy a ∈ Guard.spatialBand j}.Finite := by
  have hr : 0 < r j := by unfold r; positivity
  have hlo : 0 < (r j) ^ (-1 - 1 / 100 : ℝ) := Real.rpow_pos_of_pos hr _
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp cellEnergy_tendsto_zero).2 _ hlo)
  exact (finite_lt_nat N).subset fun a ha =>
    lt_of_not_ge fun hNa => (not_lt_of_ge ha.1) (hN a hNa)

/-- At each spatial scale, only finitely many ordered pairs of cells lie in the band. -/
theorem finite_spatialCellPairs (j : ℕ) :
    {p : ℕ × ℕ | Guard.cellEnergy p.1 ∈ Guard.spatialBand j ∧
      Guard.cellEnergy p.2 ∈ Guard.spatialBand j}.Finite :=
  (finite_spatialCells j).prod (finite_spatialCells j)

variable {n : ℕ} {A : Type} [AddCommMonoid A]

/-- The spectator contributions plus the two tagged-cell contributions. -/
def spatialOutputStatistic (c : Constants) (f : ℝ → A) (i t : Fin n) (a b : ℕ)
    (k : Shell n) : A :=
  (∑ q ∈ (Finset.univ.erase i).erase t, f (Guard.leg c (k q))) +
    f (Guard.cellEnergy a) + f (Guard.cellEnergy b)

theorem measurable_spatialOutputStatistic [MeasurableSpace A] [MeasurableAdd₂ A]
    (c : Constants) {f : ℝ → A} (hf : Measurable f)
    (i t : Fin n) (a b : ℕ) : Measurable (spatialOutputStatistic c f i t a b) := by
  have hleg : Measurable (Guard.leg c) :=
    measurable_rounded.comp (continuous_const.mul continuous_norm).measurable
  unfold spatialOutputStatistic
  exact ((((Finset.univ.erase i).erase t).measurable_sum fun q _ =>
    hf.comp (hleg.comp (measurable_pi_apply q))).add measurable_const).add measurable_const

/-- The spectator rounded energies plus the two tagged cell energies. -/
def spatialOutputEnergy (c : Constants) (i t : Fin n) (a b : ℕ) (k : Shell n) : ℝ :=
  spatialOutputStatistic c id i t a b k

theorem measurable_spatialOutputEnergy (c : Constants) (i t : Fin n) (a b : ℕ) :
    Measurable (spatialOutputEnergy c i t a b) :=
  measurable_spatialOutputStatistic c measurable_id i t a b

private theorem sum_update_spatial (c : Constants) (f : ℝ → A) (i t : Fin n) (hit : i ≠ t)
    (a b : ℕ) (k : Shell n) (p : Space3 × Space3)
    (ha : Guard.leg c p.1 = Guard.cellEnergy a) (hb : Guard.leg c p.2 = Guard.cellEnergy b) :
    (∑ q, f (Guard.leg c (Function.update (Function.update k i p.1) t p.2 q))) =
      spatialOutputStatistic c f i t a b k := by
  let u := Function.update (Function.update k i p.1) t p.2
  let e (q : Fin n) := f (Guard.leg c (u q))
  have hi : e i = f (Guard.cellEnergy a) := by simp [e, u, Function.update_of_ne hit, ha]
  have ht : e t = f (Guard.cellEnergy b) := by simp [e, u, hb]
  have hspec : ∑ q ∈ (Finset.univ.erase i).erase t, e q =
      ∑ q ∈ (Finset.univ.erase i).erase t, f (Guard.leg c (k q)) := by
    apply Finset.sum_congr rfl
    intro q hq
    have htq : q ≠ t := (Finset.mem_erase.mp hq).1
    have hiq : q ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    simp [e, u, Function.update_of_ne htq, Function.update_of_ne hiq]
  have htmem : t ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hit.symm, Finset.mem_univ _⟩
  change ∑ q, e q = spatialOutputStatistic c f i t a b k
  rw [← Finset.sum_erase_add _ e (Finset.mem_univ i), ← Finset.sum_erase_add _ e htmem,
    hspec, hi, ht, spatialOutputStatistic]
  ac_rfl

/-- An indicator of an additive shell statistic pulls through the two-leg transform. -/
theorem twoLegs_statisticEvent (c : Constants) (f : ℝ → A) (i t : Fin n) (hit : i ≠ t)
    (a b : ℕ) (D : Set A) (v : Sector n) (k : Shell n) (l : Spins n) :
    Guard.twoLegs c i t a b (fun x => if (∑ q, f (Guard.leg c (x q))) ∈ D then v x else 0) k l =
      if spatialOutputStatistic c f i t a b k ∈ D then Guard.twoLegs c i t a b v k l else 0 := by
  let phase (p : Space3 × Space3) := cis (⟪p.1, k i⟫_ℝ + ⟪p.2, k t⟫_ℝ)
  let u (p : Space3 × Space3) := Function.update (Function.update k i p.1) t p.2
  let cell (p : Space3 × Space3) := Guard.leg c p.1 = Guard.cellEnergy a ∧
    Guard.leg c p.2 = Guard.cellEnergy b
  let input (p : Space3 × Space3) := if cell p then phase p * v (u p) l else 0
  let masked (p : Space3 × Space3) :=
    if cell p then phase p *
      (if (∑ q, f (Guard.leg c (u p q))) ∈ D then v (u p) else 0) l else 0
  change (∫ p, masked p) / _ =
    if spatialOutputStatistic c f i t a b k ∈ D then (∫ p, input p) / _ else 0
  have he (p : Space3 × Space3) :
      masked p = if spatialOutputStatistic c f i t a b k ∈ D then input p else 0 := by
    by_cases hp : cell p
    · have hstat : (∑ q, f (Guard.leg c (u p q))) = spatialOutputStatistic c f i t a b k :=
        sum_update_spatial c f i t hit a b k p hp.1 hp.2
      by_cases hD : spatialOutputStatistic c f i t a b k ∈ D <;>
        simp [masked, input, hp, hstat, hD]
    · simp [masked, input, hp]
  rw [integral_congr_ae (.of_forall he)]
  by_cases hD : spatialOutputStatistic c f i t a b k ∈ D <;> simp [hD]

/-- Rounded-energy indicators pull through the two-leg transform on every ordered pair of distinct slots. -/
theorem twoLegs_roundedEvent (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    (D : Set ℝ) (v : Sector n) (k : Shell n) (l : Spins n) :
    Guard.twoLegs c i t a b (fun x => if Guard.A c x ∈ D then v x else 0) k l =
      if spatialOutputEnergy c i t a b k ∈ D then Guard.twoLegs c i t a b v k l else 0 :=
  twoLegs_statisticEvent c id i t hit a b D v k l

end QG.Scalar.Fields
