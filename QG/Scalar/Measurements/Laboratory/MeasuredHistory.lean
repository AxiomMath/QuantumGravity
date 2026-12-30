import QG.Scalar.Measurements.Laboratory.CutMeasurable
import QG.Scalar.Laboratory.Communication.Controllers.PriceGraph
import QG.Scalar.Measurements.Laboratory.ProperAverage
import QG.Scalar.Measurements.Laboratory.ReachedPrice

/-! The common input needed from the fixed-frame split estimates. The
observables, all proper-time averages and the book of spatial derivatives
are fixed before the choice of reached state or presentation. -/

noncomputable section

open Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.AppliedStress Recognition

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {R : Smoothing} {C B d : ℝ}
  {I : Set ℝ} {g : Metric4}

theorem dense_fifth_of_registeredCutOrders (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (F : Sectors x.H) (hF : x.F = F.fock c.hbar) :
    Dense (fifth x : Set x.H.E) := by
  apply (dense_transported_of_registeredCutOrders hOrders F hF 0 (fun _ => 1) (fun _ => 0)).mono
  intro v hv
  have hs : (0 : ℝ) ∈ tsupport (fun _ : ℝ => (1 : ℝ)) :=
    subset_closure (show (1 : ℝ) ≠ 0 from one_ne_zero)
  have h := transported_at
    (⟨v, hv⟩ : transported x 0 (fun _ => 1) (fun _ => 0)) hs
  rw [sub_zero, Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne] at h
  exact h

/-- Fixed-frame requirements. The energy bound may depend on the
positive width, centre and entry. It need only hold for the limit.
Measurability tests only real diagonal expectations of the finite cuts. -/
structure MeasuredRows (x : Realized c) (R : Smoothing) (C d : ℝ) (I : Set ℝ) (g : Metric4) where
  table : Table x R C d I g
  cuts : MeasurableCuts table
  cutBound : ∀ ρ, ∃ M ≥ (0 : ℝ), ∀ u r i j v k,
    ‖(table u r ρ).cut k r i j v‖ ≤ M * weight x v
  energy : ∀ ρ r i j, ∃ M ≥ (0 : ℝ), ∀ u (v : fifth x) (y : x.H.E),
    Graph (x.F.energy.power 3) (x.J.symm v.val) y →
    ‖(table u r ρ).row r i j v‖ ≤ M * ‖y‖
  centers : ∀ ρ, ∃ A : ℕ → ℝ, (∀ m, 0 < A m) ∧ ∀ u r, CenterEstimates (table u r ρ) A

theorem MeasuredRows.graph (D : MeasuredRows x R C d I g) (ρ : Width d) :
    ∃ M ≥ (0 : ℝ), GraphBound D.table ρ M := by
  obtain ⟨M, hM, h⟩ := D.cutBound ρ
  exact ⟨M, hM, fun u r i j v => ⟨h u r i j v,
    le_of_tendsto ((D.table u r ρ).applied r i j v).norm (.of_forall (h u r i j v))⟩⟩

private def increasePrice {h : Mat3} {ρ : ℝ}
    (D : SplitRows x R B ρ h) (hB : 0 ≤ B) (hC : B ≤ C) : SplitRows x R C ρ h :=
  { D with
    price := by
      intro hρ r i j v
      have hr : 1 ≤ ρ := by linarith
      have hr' : 0 < ρ := zero_lt_one.trans_le hr
      have hl : 1 ≤ 1 + Real.log ρ := le_add_of_nonneg_right (Real.log_nonneg hr)
      have hw : 0 ≤ weight x v := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hc : 0 ≤ C := hB.trans hC
      refine (D.price hρ r i j v).trans (mul_le_mul_of_nonneg_right ?_ hw)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hC (zpow_nonneg hr'.le _))
        (Real.rpow_le_rpow_of_exponent_le hl hC)
        (Real.rpow_nonneg (zero_le_one.trans hl) _) (mul_nonneg hc (zpow_nonneg hr'.le _)) }

def MeasuredRows.increase (D : MeasuredRows x R B d I g) (hB : 0 ≤ B) (hC : B ≤ C) :
    MeasuredRows x R C d I g where
  table u r ρ := increasePrice (D.table u r ρ) hB hC
  cuts := D.cuts
  cutBound := D.cutBound
  energy := D.energy
  centers := D.centers

/-- One supplier for near-flat physical metrics on closed strips.
The constant is independent of scale, dates, width and frame. -/
def SplitSupply (x : Realized c) (R : Smoothing) (B : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ a b : ℝ, a ≤ b → ∀ g : Metric4,
    (∀ i j, ContinuousOn (fun p : Four => g p i j) {p | p.1 ∈ Icc a b}) →
    (∀ p : Four, p.1 ∈ Icc a b → (spatialBlock (g p)).PosDef ∧
      ∀ i j, |g p i j - flat4 i j| ≤ 3/16) →
    Nonempty (MeasuredRows x R B d (Icc a b) g)

/-- Square ordinary price before the additional proper-time wait. -/
def statePrice (x : Realized c) (m : ℕ) (σ : State x.H) : ℝ≥0∞ :=
  ∑' i, priceSq x m (x.J.symm (σ.vec i))

/-- The transport estimate proved by `registered_reachedColumns_of_priceSq`.
One pair of constants works for all clocks and all density presentations. -/
def PriceTransport (x : Realized c) (m : ℕ) (K : ℝ) : Prop :=
  ∀ {R : Smoothing} {I : Set ℝ} {d : ℝ} {g : Metric4} {p : Four}
    (L : Clock R I d g p) (σ : State x.H) {P : ℝ},
    statePrice x m σ ≤ ENNReal.ofReal (P^2) →
      ∃ D : ReachedColumns L σ, D.bound ≤ (K * P)^2

/-- Construct the history and all its reached stress measurements,
including the reference presentation, at the selected physical scale. -/
theorem measuredHistory (D : MeasuredRows x R C (d*c.length) I g)
    (clocks : ∀ p : Four, p.1 ∈ I → Clock R I (d*c.length) g p)
    (hOrders : QG.Scalar.Integration.RegisteredCutOrders x) (F : Sectors x.H) (hF : x.F = F.fock c.hbar)
    {m : ℕ} {K P S ε : ℝ} (hCost : PriceTransport x m K) (hC : 0 ≤ C)
    (hWidth : 2 ≤ d*c.length/1000) (hW : 0 ≤ K * P)
    (hPrice : d^2 * stressEnvelope c d C (K * P) ≤ S^(-1+ε)) :
    ∃ H : Canonical.AppliedStress.History x R C (d*c.length) I g, H.book ∧
      ∀ a : ℝ, ∀ ha : a*c.length ∈ I, ∀ σ : State x.H,
        statePrice x m σ ≤ ENNReal.ofReal (P^2) →
          Nonempty (QG.Scalar.Laboratory.LabReachedStress (S := S) (δ := ε) H σ ha) := by
  have hd : 0 < d*c.length := by linarith
  have hdense := dense_fifth_of_registeredCutOrders hOrders F hF
  have hMeas := fun (p : Four) (hp : p.1 ∈ I) =>
    cutIntegrand_measurable hd hdense D.cuts (clocks p hp)
  have hRow (p : Four) (hp : p.1 ∈ I) (ρ : Width (d*c.length)) :
      LimitingRowEnergyBound D.table (clocks p hp) ρ := by
    intro i j
    obtain ⟨M, hM, h⟩ := D.energy ρ p.2 i j
    exact ⟨M, hM, fun _ _ => h _⟩
  let H := appliedHistory_of_energy_wait clocks
    (energyWaitFiveToThree_of_registeredCutOrders hOrders) D.graph hRow hMeas
  refine ⟨H, D.centers, ?_⟩
  intro a ha σ hσ
  choose cols bound using fun r : Space3 => hCost (clocks (a*c.length, r) ha) σ hσ
  exact ⟨labReachedStress_of_uniform_weight H ha hWidth hC hW hPrice cols bound
    (fun _ => dense_transported_of_registeredCutOrders hOrders F hF _ _ _)
    (fun r => hMeas (a*c.length, r) ha)⟩

end QG.Scalar.Measurements.Laboratory
