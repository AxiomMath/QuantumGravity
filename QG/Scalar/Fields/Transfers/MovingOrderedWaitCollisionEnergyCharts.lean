import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSpectatorFree
import QG.Scalar.Fields.Transfers.MovingHardSpectatorEnergyTransfer

/-! Upper energy support in the exact measured occupation charts. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open QG.Scalar.Records.RotorFubini
open private collisionValueReindex_smul collisionLpReindex_smul collisionSpinFlatten_smul
  collisionActiveChart_smul collisionActiveEnergy_append
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhaseCharts
open private collisionSpinSplit collisionSpinLp collisionSpectatorChart collisionSpectatorChart_measure
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSpectatorFibre
open private collisionAnnularSpinSplit collisionAnnularChart collisionAnnularChart_measure
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionAnnularSpectators
open private trialLpValueReindex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private HardEnergySupported from QG.Scalar.Fields.Transfers.MovingHardSpectatorEnergyTransfer

private def collisionEnergySupported {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (E₀ : X → ℝ) (D : ℝ) (u : Lp E 2 μ) : Prop :=
  ∀ᵐ z ∂μ, D < E₀ z → u z = 0

private def collisionEnergyMask {X : Type*} (E₀ : X → ℝ) (D : ℝ) (z : X) : ℂ :=
  if E₀ z ≤ D then 1 else 0

private theorem collisionEnergySupported_iff_mask {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (E₀ : X → ℝ) (D : ℝ) (u : Lp E 2 μ) :
    collisionEnergySupported E₀ D u ↔ ∀ᵐ z ∂μ, u z = collisionEnergyMask E₀ D z • u z := by
  constructor
  · intro h
    filter_upwards [h] with z hz
    by_cases he : E₀ z ≤ D
    · simp [collisionEnergyMask, he]
    · simpa [collisionEnergyMask, he] using hz (lt_of_not_ge he)
  · intro h
    filter_upwards [h] with z hz he
    simpa [collisionEnergyMask, he.not_ge] using hz

private def collisionEnergyCut {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (E₀ : X → ℝ) (hE : Measurable E₀) (D : ℝ) (u : Lp E 2 μ) :
    Lp E 2 μ :=
  ((Lp.memLp u).indicator
    (show MeasurableSet {z | E₀ z ≤ D} from measurableSet_le hE measurable_const).nullMeasurableSet).toLp _

private theorem collisionEnergyCut_ae {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (E₀ : X → ℝ) (hE : Measurable E₀)
    (D : ℝ) (u : Lp E 2 μ) :
    ∀ᵐ z ∂μ, collisionEnergyCut E₀ hE D u z = collisionEnergyMask E₀ D z • u z := by
  filter_upwards [((Lp.memLp u).indicator
    ((measurableSet_le hE measurable_const).nullMeasurableSet : NullMeasurableSet {z | E₀ z ≤ D} μ)).coeFn_toLp]
    with z hz
  change collisionEnergyCut E₀ hE D u z = _ at hz
  by_cases he : E₀ z ≤ D <;> simpa [collisionEnergyMask, he, Set.indicator] using hz

private theorem collisionEnergyChart_support_iff {X Y E G : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : Lp E 2 μ ≃ₗᵢ[ℂ] Lp G 2 ν) (E₀ : X → ℝ) (hE : Measurable E₀)
    (F₀ : Y → ℝ)
    (hJ : ∀ (D : ℝ) (u v : Lp E 2 μ),
      (∀ᵐ z ∂μ, u z = collisionEnergyMask E₀ D z • v z) →
      ∀ᵐ z ∂ν, J u z = collisionEnergyMask F₀ D z • J v z)
    (D : ℝ) (u : Lp E 2 μ) :
    collisionEnergySupported E₀ D u ↔ collisionEnergySupported F₀ D (J u) := by
  rw [collisionEnergySupported_iff_mask, collisionEnergySupported_iff_mask]
  refine ⟨hJ D u u, fun h => ?_⟩
  let C := collisionEnergyCut E₀ hE D u
  have hC := collisionEnergyCut_ae E₀ hE D u
  have he : C = u := by
    apply J.injective
    apply Lp.ext
    filter_upwards [hJ D C u hC, h] with z hz hu
    exact hz.trans hu.symm
  change ∀ᵐ z ∂μ, C z = collisionEnergyMask E₀ D z • u z at hC
  rwa [he] at hC

private theorem collisionFubini_support_iff {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] [IsSeparable ν]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (f : X → ℝ) (hf : Measurable f) (g : Y → ℝ) (hg : Measurable g) (D : ℝ)
    (u : Lp E 2 (μ.prod ν)) :
    collisionEnergySupported (fun z : X × Y => f z.1 + g z.2) D u ↔
      ∀ᵐ x ∂μ, collisionEnergySupported g (D - f x) (productFubini μ ν u x) := by
  let E₀ (z : X × Y) := f z.1 + g z.2
  constructor
  · intro h
    filter_upwards [ae_productFubini_coe u, ae_ae_of_ae_prod h] with x hx h
    filter_upwards [hx, h] with y hy h hy'
    exact hy.trans (h (by linarith))
  · intro h
    let C := collisionEnergyCut E₀ ((hf.comp measurable_fst).add (hg.comp measurable_snd)) D u
    have hC := collisionEnergyCut_ae E₀ ((hf.comp measurable_fst).add (hg.comp measurable_snd)) D u
    have he : C = u := (productFubini μ ν).injective (by
      apply Lp.ext
      filter_upwards [ae_productFubini_coe C, ae_productFubini_coe u, ae_ae_of_ae_prod hC, h]
        with x h₁ h₂ h₃ h₄
      apply Lp.ext
      filter_upwards [h₁, h₂, h₃, h₄] with y hy₁ hy₂ hy₃ hy₄
      rw [hy₁, hy₂, hy₃]
      by_cases hE : f x + g y ≤ D
      · simp [collisionEnergyMask, E₀, hE]
      · rw [collisionEnergyMask, ite_eq_right hE, zero_smul]
        exact (hy₂.symm.trans (hy₄ (by linarith))).symm)
    apply (collisionEnergySupported_iff_mask _ _ _).mpr
    change ∀ᵐ z ∂μ.prod ν, C z = collisionEnergyMask E₀ D z • u z at hC
    rwa [he] at hC

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V) {h r : ℝ}

private def collisionActiveEnergy (c : Constants) {p b : ℕ} (z : Shell p × Shell b) : ℝ :=
  (freeTotal c.hbar z.1).1 + (freeTotal c.hbar z.2).1

private theorem collisionShellEnergy_measurable (c : Constants) (p : ℕ) :
    Measurable (fun k : Shell p => (freeTotal c.hbar k).1) :=
  ((ShellObservable.charge c.hbar).measurable p).fst

private theorem collisionActiveEnergy_measurable (c : Constants) (p b : ℕ) :
    Measurable (collisionActiveEnergy c : Shell p × Shell b → ℝ) :=
  ((collisionShellEnergy_measurable c p).comp measurable_fst).add
    ((collisionShellEnergy_measurable c b).comp measurable_snd)

private theorem collisionActiveChart_support_iff (p b : ℕ) (D : ℝ)
    (u : CollisionActiveL2 V h r p b) :
    collisionEnergySupported (collisionActiveEnergy c) D u ↔
      collisionEnergySupported (fun z : Modes (p+b) => (freeTotal c.hbar z.1).1) D
        (movingOrderedWait_collisionActiveChart hV h r p b u) := by
  apply collisionEnergyChart_support_iff _ _ (collisionActiveEnergy_measurable c p b)
  intro D u v hv
  refine (collisionActiveChart_smul hV h r p b u v _ hv).mono fun z hz => ?_
  have he := collisionActiveEnergy_append (c := c) p b ((trialAnnularAppend p b).symm z.1)
  rw [(trialAnnularAppend p b).apply_symm_apply] at he
  simpa only [collisionEnergyMask, collisionActiveEnergy, ← he] using hz

private def collisionCartesianEnergy (c : Constants) {p b d : ℕ}
    (z : Shell p × (Shell b × Shell d)) : ℝ :=
  collisionActiveEnergy c (z.1, z.2.1) + (freeTotal c.hbar z.2.2).1

private theorem collisionCartesianEnergy_measurable (c : Constants) (p b d : ℕ) :
    Measurable (collisionCartesianEnergy c : Shell p × (Shell b × Shell d) → ℝ) :=
  ((collisionActiveEnergy_measurable c p b).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
    ((collisionShellEnergy_measurable c d).comp (measurable_snd.comp measurable_snd))

set_option maxHeartbeats 850000 in
private theorem collisionAnnularFubini_support_iff (s p b : ℕ) (D : ℝ)
    (u : CollisionActiveL2 V h r (s+p) b) :
    collisionEnergySupported (collisionActiveEnergy c) D u ↔
      ∀ᵐ z ∂collisionAnnularMeasure V s,
        collisionEnergySupported (collisionActiveEnergy c) (D - (freeTotal c.hbar z.1).1)
          (movingOrderedWait_collisionAnnularFubini hV h r s p b u z) := by
  let μ := collisionActiveMeasure V h r (s+p) b
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (collisionAnnularSpinSplit s p b)
  let B := trialSpinFlattenEquiv (I := Spins p × Spins b) (J := Spins s) μ
  let C := collisionAnnularChart s p b
  let hC := collisionAnnularChart_measure hV h r s p b
  let J := ((trialLpValueReindex μ e).trans B).trans (trialLpReindex C hC)
  let E₀ := (collisionActiveEnergy c : Shell (s+p) × Shell b → ℝ)
  let f (z : Shell s × Spins s) := (freeTotal c.hbar z.1).1
  let g := (collisionActiveEnergy c : Shell p × Shell b → ℝ)
  have hJ : ∀ D u v,
      (∀ᵐ z ∂μ, u z = collisionEnergyMask E₀ D z • v z) →
      ∀ᵐ z ∂(collisionAnnularMeasure V s).prod (collisionActiveMeasure V h r p b),
        J u z = collisionEnergyMask (fun z => f z.1 + g z.2) D z • J v z := by
    intro D u v huv
    let A := trialLpValueReindex μ e
    let F := collisionEnergyMask E₀ D
    have h₁ := collisionValueReindex_smul e u v F huv
    have h₂ := collisionSpinFlatten_smul (A u) (A v) F h₁
    have h₃ := collisionLpReindex_smul C hC (B (A u)) (B (A v)) (F ∘ Prod.fst) h₂
    refine h₃.mono fun z hz => ?_
    have he : E₀ (C z).1 = f z.1 + g z.2 := by
      change (freeTotal c.hbar (trialAnnularAppend s p (z.1.1,z.2.1))).1 +
        (freeTotal c.hbar z.2.2).1 = _
      rw [collisionActiveEnergy_append, add_assoc]
      rfl
    simpa only [J, A, F, LinearIsometryEquiv.trans_apply, collisionEnergyMask, Function.comp_apply, he] using hz
  exact (collisionEnergyChart_support_iff J E₀ (collisionActiveEnergy_measurable c _ _) _ hJ D u).trans
    (collisionFubini_support_iff f ((collisionShellEnergy_measurable c s).comp measurable_fst)
      g (collisionActiveEnergy_measurable c _ _) D (J u))

set_option maxHeartbeats 850000 in
private theorem collisionSpectatorFubini_support_iff (p b d : ℕ) (D : ℝ)
    (u : CollisionCartesianL2 V h r p b d) :
    collisionEnergySupported (collisionCartesianEnergy c) D u ↔
      ∀ᵐ z ∂collisionInactiveMeasure V h r d,
        collisionEnergySupported (collisionActiveEnergy c) (D - (freeTotal c.hbar z.1).1)
          (movingOrderedWait_collisionSpectatorFubini V h r p b d u z) := by
  let μ := movingOrderedWait_collisionCartesianMeasure V h r p b d
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (collisionSpinSplit p b d)
  let B := trialSpinFlattenEquiv (I := Spins p × Spins b) (J := Spins d) μ
  let C := collisionSpectatorChart p b d
  let hC := collisionSpectatorChart_measure V h r p b d
  let J := ((collisionSpinLp V h r p b d).trans B).trans (trialLpReindex C hC)
  let E₀ := (collisionCartesianEnergy c : Shell p × (Shell b × Shell d) → ℝ)
  let f (z : Shell d × Spins d) := (freeTotal c.hbar z.1).1
  let g := (collisionActiveEnergy c : Shell p × Shell b → ℝ)
  have hJ : ∀ D u v,
      (∀ᵐ z ∂μ, u z = collisionEnergyMask E₀ D z • v z) →
      ∀ᵐ z ∂(collisionInactiveMeasure V h r d).prod (collisionActiveMeasure V h r p b),
        J u z = collisionEnergyMask (fun z => f z.1 + g z.2) D z • J v z := by
    intro D u v huv
    let A := collisionSpinLp V h r p b d
    let F := collisionEnergyMask E₀ D
    have h₁ := collisionValueReindex_smul e u v F huv
    have h₂ := collisionSpinFlatten_smul (A u) (A v) F h₁
    have h₃ := collisionLpReindex_smul C hC (B (A u)) (B (A v)) (F ∘ Prod.fst) h₂
    refine h₃.mono fun z hz => ?_
    have he : E₀ (C z).1 = f z.1 + g z.2 := by
      change g z.2 + f z.1 = f z.1 + g z.2
      exact add_comm _ _
    simpa only [J, A, F, LinearIsometryEquiv.trans_apply, collisionEnergyMask, Function.comp_apply, he] using hz
  exact (collisionEnergyChart_support_iff J E₀ (collisionCartesianEnergy_measurable c _ _ _) _ hJ D u).trans
    (collisionFubini_support_iff f ((collisionShellEnergy_measurable c d).comp measurable_fst)
      g (collisionActiveEnergy_measurable c _ _) D (J u))

end QG.Scalar.Fields
