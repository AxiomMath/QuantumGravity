import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhaseCharts
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionFibreFree
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianFree

/-! The free group in both unchanged soft fibres of the physical mixed
collision. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Recognition
open QG.Scalar.Records.RotorFubini
open private collisionValueReindex_smul collisionLpReindex_smul collisionSpinFlatten_smul
  collisionActiveEnergy_append from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhaseCharts
open private collisionSpinSplit collisionSpinLp collisionSpectatorChart collisionSpectatorChart_measure
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSpectatorFibre
open private collisionAnnularSpinSplit collisionAnnularChart collisionAnnularChart_measure
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionAnnularSpectators
open private trialLpValueReindex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private forward_energy_add from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

private theorem collisionProductFubini_phase {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] [IsSeparable ν]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u v : Lp E 2 (μ.prod ν)) (f : X → ℂ) (g : Y → ℂ) (A : Lp E 2 ν → Lp E 2 ν)
    (hA : ∀ w, ∀ᵐ y ∂ν, A w y = g y • w y)
    (h : ∀ᵐ z ∂μ.prod ν, u z = (f z.1 * g z.2) • v z) :
    ∀ᵐ x ∂μ, productFubini μ ν u x = f x • A (productFubini μ ν v x) := by
  filter_upwards [ae_productFubini_coe u, ae_productFubini_coe v, ae_ae_of_ae_prod h] with x hu hv hx
  apply Lp.ext
  filter_upwards [hu, hv, hx, hA (productFubini μ ν v x), Lp.coeFn_smul (f x) (A (productFubini μ ν v x))]
    with y hyu hyv hxy hyA hs
  rw [hyu, hs, Pi.smul_apply, hyA, hyv, hxy, mul_smul]

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V) {h r : ℝ}

set_option maxHeartbeats 950000 in
/-- A free orbit in the full annular leg list restricts to the same
active free group at every unchanged annular fibre, up to its unit phase. -/
theorem movingOrderedWait_collisionAnnularFubini_free (s p b : ℕ) (t : ℝ)
    (u : CollisionActiveL2 V h r (s+p) b) :
    ∀ᵐ z ∂collisionAnnularMeasure V s,
      movingOrderedWait_collisionAnnularFubini hV h r s p b
        (movingOrderedWait_collisionActiveFree (c := c) hV h r (s+p) b t u) z =
      forward c.hbar t (freeTotal c.hbar z.1).1 • movingOrderedWait_collisionActiveFree (c := c) hV h r p b t
        (movingOrderedWait_collisionAnnularFubini hV h r s p b u z) := by
  let U := movingOrderedWait_collisionActiveFree (c := c) hV h r (s+p) b t
  let Z := movingOrderedWait_collisionActiveFree (c := c) hV h r p b t
  let μ := collisionActiveMeasure V h r (s+p) b
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (collisionAnnularSpinSplit s p b)
  let A := trialLpValueReindex μ e
  let B := trialSpinFlattenEquiv (I := Spins p × Spins b) (J := Spins s) μ
  let D := trialLpReindex (E := EuclideanSpace ℂ (Spins p × Spins b))
    (collisionAnnularChart s p b) (collisionAnnularChart_measure hV h r s p b)
  let f (z : Shell s × Spins s) := forward c.hbar t (freeTotal c.hbar z.1).1
  let g (z : Shell p × Shell b) :=
    forward c.hbar t (freeTotal c.hbar z.1).1 * forward c.hbar t (freeTotal c.hbar z.2).1
  let F (z : Shell (s+p) × Shell b) :=
    forward c.hbar t (freeTotal c.hbar z.1).1 * forward c.hbar t (freeTotal c.hbar z.2).1
  have h₁ := collisionValueReindex_smul e (U u) u F (movingOrderedWait_collisionActiveFree_ae hV h r (s+p) b t u)
  have h₂ := collisionSpinFlatten_smul (A (U u)) (A u) F h₁
  have h₃ := collisionLpReindex_smul (collisionAnnularChart s p b)
    (collisionAnnularChart_measure hV h r s p b) (B (A (U u))) (B (A u)) (F ∘ Prod.fst) h₂
  have he (z : (Shell s × Spins s) × (Shell p × Shell b)) :
      F ((collisionAnnularChart s p b z).1) = f z.1 * g z.2 := by
    change forward c.hbar t (freeTotal c.hbar (trialAnnularAppend s p (z.1.1,z.2.1))).1 *
      forward c.hbar t (freeTotal c.hbar z.2.2).1 = _
    rw [collisionActiveEnergy_append, forward_energy_add, mul_assoc]
  have h₄ : ∀ᵐ z ∂(collisionAnnularMeasure V s).prod (collisionActiveMeasure V h r p b),
      D (B (A (U u))) z = (f z.1 * g z.2) • D (B (A u)) z :=
    h₃.mono fun z hz => hz.trans (congrArg (fun k : ℂ => k • D (B (A u)) z) (he z))
  exact collisionProductFubini_phase (D (B (A (U u)))) (D (B (A u))) f g Z
    (fun v => movingOrderedWait_collisionActiveFree_ae hV h r p b t v) h₄

set_option maxHeartbeats 950000 in
/-- After extracting the inactive list, the literal entered column has
the physical active group and the unchanged inactive phase. -/
theorem movingOrderedWait_collisionSpectatorFubini_free (x : Realized c)
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (p b d : ℕ) (t : ℝ) (v : x.H.E) :
    let J := movingOrderedWait_collisionSpectatorFubini V h r p b d
    let A := movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d
    ∀ᵐ z ∂collisionInactiveMeasure V h r d,
      J (A (x.F.free t v)) z = forward c.hbar t (freeTotal c.hbar z.1).1 •
        movingOrderedWait_collisionActiveFree (c := c) hV h r p b t (J (A v) z) := by
  intro J A
  let μ := movingOrderedWait_collisionCartesianMeasure V h r p b d
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (collisionSpinSplit p b d)
  let B := collisionSpinLp V h r p b d
  let D := trialSpinFlattenEquiv (I := Spins p × Spins b) (J := Spins d) μ
  let P := trialLpReindex (E := EuclideanSpace ℂ (Spins p × Spins b))
    (collisionSpectatorChart p b d) (collisionSpectatorChart_measure V h r p b d)
  let f (z : Shell d × Spins d) := forward c.hbar t (freeTotal c.hbar z.1).1
  let g (z : Shell p × Shell b) :=
    forward c.hbar t (freeTotal c.hbar z.1).1 * forward c.hbar t (freeTotal c.hbar z.2).1
  let F (z : Shell p × (Shell b × Shell d)) :=
    forward c.hbar t (freeTotal c.hbar z.1).1 *
      (forward c.hbar t (freeTotal c.hbar z.2.1).1 * forward c.hbar t (freeTotal c.hbar z.2.2).1)
  have h₀ : ∀ᵐ z ∂μ, A (x.F.free t v) z = F z • A v z := by
    filter_upwards [movingOrderedWait_collisionCartesianInput_free_ae x hV hSoft p b d t v] with z hz
    ext j
    exact hz j
  have h₁ := collisionValueReindex_smul e (A (x.F.free t v)) (A v) F h₀
  have h₂ := collisionSpinFlatten_smul (B (A (x.F.free t v))) (B (A v)) F h₁
  have h₃ := collisionLpReindex_smul (collisionSpectatorChart p b d) (collisionSpectatorChart_measure V h r p b d)
    (D (B (A (x.F.free t v)))) (D (B (A v))) (F ∘ Prod.fst) h₂
  have he (z : (Shell d × Spins d) × (Shell p × Shell b)) :
      F ((collisionSpectatorChart p b d z).1) = f z.1 * g z.2 := by
    change forward c.hbar t (freeTotal c.hbar z.2.1).1 *
      (forward c.hbar t (freeTotal c.hbar z.2.2).1 * f z.1) = f z.1 * g z.2
    unfold g
    ac_rfl
  have h₄ : ∀ᵐ z ∂(collisionInactiveMeasure V h r d).prod (collisionActiveMeasure V h r p b),
      P (D (B (A (x.F.free t v)))) z = (f z.1 * g z.2) • P (D (B (A v))) z :=
    h₃.mono fun z hz => hz.trans (congrArg (fun k : ℂ => k • P (D (B (A v))) z) (he z))
  exact collisionProductFubini_phase (P (D (B (A (x.F.free t v))))) (P (D (B (A v)))) f g
    (movingOrderedWait_collisionActiveFree (c := c) hV h r p b t)
    (fun w => movingOrderedWait_collisionActiveFree_ae hV h r p b t w) h₄

end QG.Scalar.Fields
