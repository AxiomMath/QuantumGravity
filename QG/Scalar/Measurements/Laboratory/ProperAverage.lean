import QG.Scalar.Laboratory.Controls.ProperStressRows
import QG.Scalar.Integration.Emission.RegisteredSignedWait

/-! The Bochner proper average on the full intersection of the transported
fifth domains, using the order-three energy bound for the limiting rows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.AppliedStress
open private QG.Scalar.Laboratory.clockKernel_integrable QG.Scalar.Laboratory.integrand_linear_add
  QG.Scalar.Laboratory.integrand_linear_smul from QG.Scalar.Laboratory.Controls.ProperStressRows

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {R : Smoothing} {C d : ℝ}
  {I : Set ℝ} {g : Metric4} {p : Four}
  {T : Table x R C d I g} {L : Clock R I d g p} {ρ : Width d}

/-- Uniform signed wait estimate from the fifth to the third ordinary
shifted energy graph. -/
def EnergyWaitFiveToThree (x : Realized c) : Prop :=
  ∃ K ≥ (0 : ℝ), ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power 5) v y →
    x.F.energy.graphBound 3 (x.J.symm (x.wait t (x.J v))) (K * ‖y‖)

theorem energyWaitFiveToThree_of_registeredCutOrders (h : QG.Scalar.Integration.RegisteredCutOrders x) :
    EnergyWaitFiveToThree x := by
  have hOrder : QG.Scalar.Integration.lateInverseOrder 3 = 5 := by norm_num [QG.Scalar.Integration.lateInverseOrder]
  simpa only [hOrder, EnergyWaitFiveToThree] using h.wait (q := 3) (by norm_num)

/-- Unit mass supplies a reference date at which each transported vector
belongs to the joint fifth domain. The ordinary third energy graph bound
at all support dates uses its weight at this one date. -/
theorem transported_energyThree_of_wait (hWait : EnergyWaitFiveToThree x)
    (L : Clock R I d g p) :
    ∃ (K : ℝ) (_ : 0 ≤ K) (s₀ : ℝ) (hs₀ : s₀ ∈ tsupport L.kernel),
      ∀ (v : transported x p.1 L.kernel L.date) (s : ℝ) (hs : s ∈ tsupport L.kernel),
        x.F.energy.graphBound 3 (x.J.symm (onColumn L v s hs).val)
          (K * weight x (onColumn L v s₀ hs₀)) := by
  have hSupport : (tsupport L.kernel).Nonempty := by
    by_contra h
    have hZero : L.kernel = 0 := funext fun s =>
      image_eq_zero_of_notMem_tsupport fun hs => h ⟨s, hs⟩
    have hUnit := L.unit.2.2.2
    rw [hZero] at hUnit
    change (∫ _ : ℝ, (0 : ℝ)) = 1 at hUnit
    rw [integral_zero] at hUnit
    exact zero_ne_one hUnit
  obtain ⟨s₀, hs₀⟩ := hSupport
  obtain ⟨K, hK, hwait⟩ := hWait
  refine ⟨K, hK, s₀, hs₀, fun v s hs => ?_⟩
  let u := onColumn L v s₀ hs₀
  let y := (x.F.energy.power 5) ⟨x.J.symm u.val, u.property.2⟩
  have hy : Graph (x.F.energy.power 5) (x.J.symm u.val) y :=
    ⟨u.property.2, rfl⟩
  have hColumn :
      x.wait (L.date s - L.date s₀) u.val = (onColumn L v s hs).val := by
    change x.wait (L.date s - L.date s₀) (x.wait (L.date s₀ - p.1) v.val) =
      x.wait (L.date s - p.1) v.val
    rw [show x.wait (L.date s - L.date s₀) (x.wait (L.date s₀ - p.1) v.val) =
        x.wait ((L.date s - L.date s₀) + (L.date s₀ - p.1)) v.val
      from x.D.S.wait_add _ _ _, sub_add_sub_cancel]
  have hEnergy := hwait (L.date s - L.date s₀) _ _ hy
  rw [x.J.apply_symm_apply, hColumn] at hEnergy
  obtain ⟨z, hz, hzb⟩ := hEnergy
  refine ⟨z, hz, hzb.trans (mul_le_mul_of_nonneg_left ?_ hK)⟩
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- A fixed-resolution bound for each limiting row, uniform over the
dates in the proper kernel's support. -/
def LimitingRowEnergyBound (T : Table x R C d I g) (L : Clock R I d g p)
    (ρ : Width d) : Prop :=
  ∀ i j : Index, ∃ K ≥ (0 : ℝ), ∀ (s : ℝ) (hs : s ∈ tsupport L.kernel)
      (u : fifth x) (y : x.H.E), Graph (x.F.energy.power 3) (x.J.symm u.val) y →
    ‖(T ⟨L.date s, L.inside s hs⟩ p.2 ρ).row p.2 i j u‖ ≤ K * ‖y‖

/-- Construct the exact Bochner average for each transported vector.
Measurable finite cuts yield measurability of the limiting integrand. -/
def properAverage_of_energy_wait
    (hWait : EnergyWaitFiveToThree x)
    (hRows : LimitingRowEnergyBound T L ρ)
    (hMeas : ∀ i j v k, AEStronglyMeasurable (cutIntegrand T L ρ i j v k) volume) :
    Average T L ρ := by
  have hIntegrable (i j : Index) (v : transported x p.1 L.kernel L.date) :
      Integrable (properIntegrand T L ρ i j v) := by
    have hm : AEStronglyMeasurable (properIntegrand T L ρ i j v) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop (hMeas i j v)
        (Eventually.of_forall (cutIntegrand_tendsto T L ρ i j v))
    obtain ⟨K, hK, s₀, hs₀, hEnergy⟩ := transported_energyThree_of_wait hWait L
    obtain ⟨B, hB, hRow⟩ := hRows i j
    let M := B * (K * weight x (onColumn L v s₀ hs₀))
    have hM : 0 ≤ M := mul_nonneg hB (mul_nonneg hK (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    apply ((QG.Scalar.Laboratory.clockKernel_integrable L).mul_const M).mono' hm
    apply Eventually.of_forall
    intro s
    have hKernel : 0 ≤ L.kernel s := L.unit.2.2.1 s
    by_cases hs : s ∈ tsupport L.kernel
    · obtain ⟨y, hy, hyb⟩ := hEnergy v s hs
      rw [properIntegrand, dite_eq_left hs, norm_smul, LinearIsometryEquiv.norm_map,
        Real.norm_of_nonneg hKernel]
      exact mul_le_mul_of_nonneg_left
        ((hRow s hs (onColumn L v s hs) y hy).trans (mul_le_mul_of_nonneg_left hyb hB)) hKernel
    · rw [properIntegrand, dite_eq_right hs, norm_zero]
      exact mul_nonneg hKernel hM
  exact {
    map := fun i j => {
      toFun := fun v => ∫ s, properIntegrand T L ρ i j v s
      map_add' := fun u v => by
        rw [QG.Scalar.Laboratory.integrand_linear_add, integral_add (hIntegrable i j u) (hIntegrable i j v)]
      map_smul' := fun a v => by
        rw [QG.Scalar.Laboratory.integrand_linear_smul, integral_smul]
        rfl }
    integrable := hIntegrable
    value := fun _ _ _ => rfl }

/-- At every width use the same table, proper clocks and measurable cuts.
Retain the fifth-graph bound for the finite rows and their limits. -/
def appliedHistory_of_energy_wait
    (clocks : ∀ p : Four, p.1 ∈ I → Clock R I d g p)
    (hWait : EnergyWaitFiveToThree x)
    (hGraph : ∀ ρ, ∃ M ≥ (0 : ℝ), GraphBound T ρ M)
    (hRows : ∀ (p : Four) (hp : p.1 ∈ I) (ρ : Width d), LimitingRowEnergyBound T (clocks p hp) ρ)
    (hMeas : ∀ (p : Four) (hp : p.1 ∈ I) (ρ : Width d) (i j : Index)
      (v : transported x p.1 (clocks p hp).kernel (clocks p hp).date) (k : ℕ),
      AEStronglyMeasurable (cutIntegrand T (clocks p hp) ρ i j v k) volume) :
    History x R C d I g where
  table := T
  clock := clocks
  mean p hp ρ := properAverage_of_energy_wait hWait (hRows p hp ρ) (hMeas p hp ρ)
  bound := hGraph

end QG.Scalar.Measurements.Laboratory
