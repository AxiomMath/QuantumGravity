import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSpectatorFree
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

/-! Spatial cuts on the measured occupation charts, including their
translated sections at every unchanged spectator momentum. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Removal
open QG.Scalar.Records.RotorFubini
open QG.Scalar.Binding.BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private collisionValueReindex_smul collisionLpReindex_smul collisionSpinFlatten_smul
  collisionActiveChart_smul from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhaseCharts
open private collisionSpinSplit collisionSpinLp collisionSpectatorChart collisionSpectatorChart_measure
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSpectatorFibre
open private collisionAnnularSpinSplit collisionAnnularChart collisionAnnularChart_measure
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionAnnularSpectators
open private trialLpValueReindex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier

private theorem collisionIndicator_smul {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set X) (u : X → E) (z : X) :
    S.indicator u z = S.indicator (fun _ => (1 : ℂ)) z • u z := by
  by_cases hz : z ∈ S <;> simp [hz]

private theorem collisionFubini_indicator {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] [IsSeparable ν]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u v : Lp E 2 (μ.prod ν)) (S : Set (X × Y))
    (hS : ∀ x, MeasurableSet {y | (x,y) ∈ S})
    (h : ∀ᵐ z ∂μ.prod ν, u z = S.indicator v z) :
    ∀ᵐ x ∂μ, productFubini μ ν u x = indicatorL2 (hS x) (productFubini μ ν v x) := by
  filter_upwards [ae_productFubini_coe u, ae_productFubini_coe v, ae_ae_of_ae_prod h]
    with x hu hv hx
  apply Lp.ext
  filter_upwards [hu, hv, hx, indicatorL2_ae (hS x) (productFubini μ ν v x)]
    with y hyu hyv hxy hym
  rw [hyu, hym, hxy]
  by_cases hxy : (x,y) ∈ S
  · rw [indicator_of_mem hxy, indicator_of_mem (show y ∈ {y | (x,y) ∈ S} from hxy), hyv]
  · rw [indicator_of_notMem hxy, indicator_of_notMem (show y ∉ {y | (x,y) ∈ S} from hxy)]

private def collisionActiveMomentum (c : Constants) {p b : ℕ} (z : Shell p × Shell b) : Space3 :=
  (freeTotal c.hbar z.1).2 + (freeTotal c.hbar z.2).2

private theorem collisionShellMomentum_measurable (c : Constants) (p : ℕ) :
    Measurable (fun k : Shell p => (freeTotal c.hbar k).2) :=
  ((ShellObservable.charge c.hbar).measurable p).snd

private theorem collisionActiveMomentum_measurable (c : Constants) (p b : ℕ) :
    Measurable (collisionActiveMomentum c : Shell p × Shell b → Space3) :=
  ((collisionShellMomentum_measurable c p).comp measurable_fst).add
    ((collisionShellMomentum_measurable c b).comp measurable_snd)

private theorem collisionMomentum_append (c : Constants) {p b : ℕ} (z : Shell p × Shell b) :
    (freeTotal c.hbar (trialAnnularAppend p b z)).2 = collisionActiveMomentum c z := by
  simp only [collisionActiveMomentum, trialAnnularAppend_apply, freeTotal_space,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private def collisionActiveMomentumCut {V : Set Space3} {h r : ℝ} {p b : ℕ}
    (c : Constants) {S : Set Space3} (hS : MeasurableSet S) (u : CollisionActiveL2 V h r p b) :
    CollisionActiveL2 V h r p b :=
  indicatorL2 (hS.preimage (collisionActiveMomentum_measurable c p b)) u

private def collisionCartesianMomentum (c : Constants) {p b d : ℕ}
    (z : Shell p × (Shell b × Shell d)) : Space3 :=
  collisionActiveMomentum c (z.1,z.2.1) + (freeTotal c.hbar z.2.2).2

private theorem collisionCartesianMomentum_measurable (c : Constants) (p b d : ℕ) :
    Measurable (collisionCartesianMomentum c : Shell p × (Shell b × Shell d) → Space3) :=
  ((collisionActiveMomentum_measurable c p b).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
    ((collisionShellMomentum_measurable c d).comp (measurable_snd.comp measurable_snd))

private def collisionCartesianMomentumCut {V : Set Space3} {h r : ℝ} {p b d : ℕ}
    (c : Constants) {S : Set Space3} (hS : MeasurableSet S) (u : CollisionCartesianL2 V h r p b d) :
    CollisionCartesianL2 V h r p b d :=
  indicatorL2 (hS.preimage (collisionCartesianMomentum_measurable c p b d)) u

private theorem collisionTranslateSet_measurable {S : Set Space3} (hS : MeasurableSet S) (k : Space3) :
    MeasurableSet ((fun p => k + p) ⁻¹' S) :=
  hS.preimage (measurable_const.add measurable_id)

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V) {h r : ℝ} {S : Set Space3}
    (hS : MeasurableSet S)

set_option maxHeartbeats 900000 in
private theorem collisionAnnularFubini_momentum (s p b : ℕ) (u : CollisionActiveL2 V h r (s+p) b) :
    let J := movingOrderedWait_collisionAnnularFubini hV h r s p b
    ∀ᵐ z ∂collisionAnnularMeasure V s,
      J (collisionActiveMomentumCut c hS u) z =
        collisionActiveMomentumCut c (collisionTranslateSet_measurable hS (freeTotal c.hbar z.1).2)
          (J u z) := by
  intro J
  let μ := collisionActiveMeasure V h r (s+p) b
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (collisionAnnularSpinSplit s p b)
  let A := trialLpValueReindex μ e
  let B := trialSpinFlattenEquiv (I := Spins p × Spins b) (J := Spins s) μ
  let C := collisionAnnularChart s p b
  let D := trialLpReindex (E := EuclideanSpace ℂ (Spins p × Spins b)) C
    (collisionAnnularChart_measure hV h r s p b)
  let E := (collisionActiveMomentum c : Shell (s+p) × Shell b → Space3) ⁻¹' S
  let φ := E.indicator (fun _ => (1 : ℂ))
  let v := collisionActiveMomentumCut c hS u
  have h₀ : ∀ᵐ z ∂μ, v z = φ z • u z :=
    (indicatorL2_ae (hS.preimage (collisionActiveMomentum_measurable c _ _)) u).mono
      fun z hz => hz.trans (collisionIndicator_smul E u z)
  have h₁ := collisionValueReindex_smul e v u φ h₀
  have h₂ := collisionSpinFlatten_smul (A v) (A u) φ h₁
  have h₃ := collisionLpReindex_smul C (collisionAnnularChart_measure hV h r s p b)
    (B (A v)) (B (A u)) (φ ∘ Prod.fst) h₂
  let F := {z : (Shell s × Spins s) × (Shell p × Shell b) |
    (freeTotal c.hbar z.1.1).2 + collisionActiveMomentum c z.2 ∈ S}
  have he (z : (Shell s × Spins s) × (Shell p × Shell b)) : (C z).1 ∈ E ↔ z ∈ F := by
    change (freeTotal c.hbar (trialAnnularAppend s p (z.1.1,z.2.1))).2 +
      (freeTotal c.hbar z.2.2).2 ∈ S ↔ _
    rw [collisionMomentum_append]
    change ((freeTotal c.hbar z.1.1).2 + (freeTotal c.hbar z.2.1).2) +
      (freeTotal c.hbar z.2.2).2 ∈ S ↔ _
    rw [add_assoc]
    rfl
  have h₄ : ∀ᵐ z ∂(collisionAnnularMeasure V s).prod (collisionActiveMeasure V h r p b),
      D (B (A v)) z = F.indicator (D (B (A u))) z := by
    filter_upwards [h₃] with z hz
    rw [collisionIndicator_smul]
    exact hz.trans (congrArg (fun a : ℂ => a • D (B (A u)) z) (by
      by_cases hz' : z ∈ F <;> simp [φ, hz', he z]))
  exact collisionFubini_indicator (D (B (A v))) (D (B (A u))) F
    (fun z => (collisionTranslateSet_measurable hS (freeTotal c.hbar z.1).2).preimage
      (collisionActiveMomentum_measurable c _ _)) h₄

set_option maxHeartbeats 900000 in
private theorem collisionSpectatorFubini_momentum (p b d : ℕ) (u : CollisionCartesianL2 V h r p b d) :
    let J := movingOrderedWait_collisionSpectatorFubini V h r p b d
    ∀ᵐ z ∂collisionInactiveMeasure V h r d,
      J (collisionCartesianMomentumCut c hS u) z =
        collisionActiveMomentumCut c (collisionTranslateSet_measurable hS (freeTotal c.hbar z.1).2)
          (J u z) := by
  intro J
  let μ := movingOrderedWait_collisionCartesianMeasure V h r p b d
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (collisionSpinSplit p b d)
  let A := collisionSpinLp V h r p b d
  let B := trialSpinFlattenEquiv (I := Spins p × Spins b) (J := Spins d) μ
  let C := collisionSpectatorChart p b d
  let D := trialLpReindex (E := EuclideanSpace ℂ (Spins p × Spins b)) C
    (collisionSpectatorChart_measure V h r p b d)
  let E := (collisionCartesianMomentum c : Shell p × (Shell b × Shell d) → Space3) ⁻¹' S
  let φ := E.indicator (fun _ => (1 : ℂ))
  let v := collisionCartesianMomentumCut c hS u
  have h₀ : ∀ᵐ z ∂μ, v z = φ z • u z :=
    (indicatorL2_ae (hS.preimage (collisionCartesianMomentum_measurable c _ _ _)) u).mono
      fun z hz => hz.trans (collisionIndicator_smul E u z)
  have h₁ := collisionValueReindex_smul e v u φ h₀
  have h₂ := collisionSpinFlatten_smul (A v) (A u) φ h₁
  have h₃ := collisionLpReindex_smul C (collisionSpectatorChart_measure V h r p b d)
    (B (A v)) (B (A u)) (φ ∘ Prod.fst) h₂
  let F := {z : (Shell d × Spins d) × (Shell p × Shell b) |
    (freeTotal c.hbar z.1.1).2 + collisionActiveMomentum c z.2 ∈ S}
  have he (z : (Shell d × Spins d) × (Shell p × Shell b)) : (C z).1 ∈ E ↔ z ∈ F := by
    change collisionActiveMomentum c z.2 + (freeTotal c.hbar z.1.1).2 ∈ S ↔ _
    rw [add_comm]
    rfl
  have h₄ : ∀ᵐ z ∂(collisionInactiveMeasure V h r d).prod (collisionActiveMeasure V h r p b),
      D (B (A v)) z = F.indicator (D (B (A u))) z := by
    filter_upwards [h₃] with z hz
    rw [collisionIndicator_smul]
    exact hz.trans (congrArg (fun a : ℂ => a • D (B (A u)) z) (by
      by_cases hz' : z ∈ F <;> simp [φ, hz', he z]))
  exact collisionFubini_indicator (D (B (A v))) (D (B (A u))) F
    (fun z => (collisionTranslateSet_measurable hS (freeTotal c.hbar z.1).2).preimage
      (collisionActiveMomentum_measurable c _ _)) h₄

end QG.Scalar.Fields
