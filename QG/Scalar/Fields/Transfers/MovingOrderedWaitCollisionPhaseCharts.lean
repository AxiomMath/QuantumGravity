import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionActiveFree
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

/-! Scalar multiplication on the measured Cartesian charts, retaining
the original momentum variables and all spin values. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Recognition
open private trialLpValueReindex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private hardSpinSplit hardUnitSpin hardScalarSpin from QG.Scalar.Fields.Transfers.MovingHardSpectatorCarrier
open private collisionOrderedPattern collisionActiveAppend_measure collisionProductRestricted
  collisionProductRestricted_eq collisionRestrictedMeasureChart
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionActiveCompression
open private collisionActiveRestrictedFree from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionActiveFree
open private forward_energy_add from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

private theorem collisionValueReindex_smul {X E G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (e : E ≃ₗᵢ[ℂ] G) (u v : Lp E 2 μ) (f : X → ℂ) (hf : ∀ᵐ x ∂μ, u x = f x • v x) :
    ∀ᵐ x ∂μ, trialLpValueReindex μ e u x = f x • trialLpValueReindex μ e v x := by
  let A := e.toLinearIsometry.toContinuousLinearMap
  have hA (v : Lp E 2 μ) : ⇑(trialLpValueReindex μ e v) =ᵐ[μ] fun x => A (v x) := A.coeFn_compLpL v
  filter_upwards [hA u, hA v, hf] with x hu hv hx
  rw [hu, hv, hx, map_smul]

private theorem collisionLpReindex_smul {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (u v : Lp E 2 ν)
    (f : Y → ℂ) (hf : ∀ᵐ y ∂ν, u y = f y • v y) :
    ∀ᵐ x ∂μ, trialLpReindex e he u x = f (e x) • trialLpReindex e he v x := by
  filter_upwards [Lp.coeFn_compMeasurePreserving u he, Lp.coeFn_compMeasurePreserving v he,
    he.quasiMeasurePreserving.ae hf] with x hu hv hx
  change Lp.compMeasurePreserving e he u x = _ • Lp.compMeasurePreserving e he v x
  rw [hu, hv]
  exact hx

private theorem collisionLpReindex_symm_smul {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (u v : Lp E 2 μ)
    (f : X → ℂ) (hf : ∀ᵐ x ∂μ, u x = f x • v x) :
    ∀ᵐ y ∂ν, (trialLpReindex e he).symm u y = f (e.symm y) • (trialLpReindex e he).symm v y :=
  collisionLpReindex_smul e.symm (he.symm e) u v f hf

private theorem collisionSpinFlatten_smul {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {μ : Measure X}
    (u v : Lp (EuclideanSpace ℂ (I × J)) 2 μ) (f : X → ℂ) (hf : ∀ᵐ x ∂μ, u x = f x • v x) :
    ∀ᵐ z ∂μ.prod (count : Measure J),
      trialSpinFlattenEquiv μ u z = f z.1 • trialSpinFlattenEquiv μ v z := by
  filter_upwards [trialSpinFlattenEquiv_ae_eq μ u, trialSpinFlattenEquiv_ae_eq μ v,
    (quasiMeasurePreserving_fst (ν := (count : Measure J))).ae hf] with z hu hv hz
  rw [hu, hv, hz]
  ext i
  rfl

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V) (h r : ℝ)

private theorem collisionActiveChart_smul (p b : ℕ) (u v : CollisionActiveL2 V h r p b)
    (f : Shell p × Shell b → ℂ) (hf : ∀ᵐ z ∂collisionActiveMeasure V h r p b, u z = f z • v z) :
    ∀ᵐ z ∂(dm (p+b)).restrict (movingOrderedWait_collisionActiveEvent V h r p b),
      movingOrderedWait_collisionActiveChart hV h r p b u z =
        f ((trialAnnularAppend p b).symm z.1) • movingOrderedWait_collisionActiveChart hV h r p b v z := by
  let μ : Measure (Shell (p+b)) := volume.restrict (collisionOrderedPattern V h r p b)
  let e := trialLpValueReindex (collisionActiveMeasure V h r p b) (hardSpinSplit p b).symm
  let a := (trialLpReindex (E := EuclideanSpace ℂ (Spins (p+b)))
    (trialAnnularAppend p b) (collisionActiveAppend_measure hV h r p b)).symm
  let j := trialLpValueReindex μ (hardUnitSpin (p+b))
  let k := trialSpinFlattenEquiv (I := Unit) (J := Spins (p+b)) μ
  let m := trialLpValueReindex (collisionProductRestricted V h r p b) hardScalarSpin
  let g := f ∘ (trialAnnularAppend p b).symm
  have h₁ := collisionValueReindex_smul (hardSpinSplit p b).symm u v f hf
  have h₂ := collisionLpReindex_symm_smul (trialAnnularAppend p b) (collisionActiveAppend_measure hV h r p b)
    (e u) (e v) f h₁
  have h₃ := collisionValueReindex_smul (hardUnitSpin (p+b)) (a (e u)) (a (e v)) g h₂
  have h₄ := collisionSpinFlatten_smul (j (a (e u))) (j (a (e v))) g h₃
  have h₅ := collisionValueReindex_smul hardScalarSpin (k (j (a (e u)))) (k (j (a (e v)))) (g ∘ Prod.fst) h₄
  let i := MeasurableEquiv.refl (Modes (p+b))
  have hi : MeasurePreserving i (collisionProductRestricted V h r p b)
      ((dm (p+b)).restrict (movingOrderedWait_collisionActiveEvent V h r p b)) :=
    ⟨measurable_id, Measure.map_id.trans (collisionProductRestricted_eq V h r p b)⟩
  exact collisionLpReindex_symm_smul i hi (m (k (j (a (e u))))) (m (k (j (a (e v))))) (g ∘ Prod.fst) h₅

private theorem collisionActiveEnergy_append (p b : ℕ) (z : Shell p × Shell b) :
    (freeTotal c.hbar (trialAnnularAppend p b z)).1 =
      (freeTotal c.hbar z.1).1 + (freeTotal c.hbar z.2).1 := by
  simp only [trialAnnularAppend_apply, freeTotal_time, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem collisionForward_eq_cis (h t E : ℝ) :
    forward h t E = cis (-(t*E/h)) := by simp [forward, cis, mul_comm]

/-- The active free phase is the product of the unchanged physical
soft-list and hard-list phases at every point of the measured chart. -/
theorem movingOrderedWait_collisionActiveFree_ae (p b : ℕ) (t : ℝ) (u : CollisionActiveL2 V h r p b) :
    ∀ᵐ z ∂collisionActiveMeasure V h r p b,
      movingOrderedWait_collisionActiveFree (c := c) hV h r p b t u z =
        (forward c.hbar t (freeTotal c.hbar z.1).1 * forward c.hbar t (freeTotal c.hbar z.2).1) • u z := by
  let J := movingOrderedWait_collisionActiveChart hV h r p b
  let W := collisionActiveRestrictedFree (c := c) (V := V) h r p b t
  let f (z : Shell p × Shell b) :=
    forward c.hbar t (freeTotal c.hbar z.1).1 * forward c.hbar t (freeTotal c.hbar z.2).1
  have hf : Measurable f := by
    simp only [f, forward, freeTotal_time]
    fun_prop
  have hu : MemLp (fun z => f z • u z) 2 (collisionActiveMeasure V h r p b) :=
    (Lp.memLp u).congr_norm (hf.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
      (Eventually.of_forall fun z => by simp only [f, norm_smul, norm_mul, forwardNorm, one_mul])
  let v := hu.toLp (fun z => f z • u z)
  have hv : ⇑v =ᵐ[collisionActiveMeasure V h r p b] fun z => f z • u z := hu.coeFn_toLp
  have hJ := collisionActiveChart_smul hV h r p b v u f hv
  have hW : ⇑(W (J u)) =ᵐ[(dm (p+b)).restrict (movingOrderedWait_collisionActiveEvent V h r p b)]
    fun z => cis (-(t * (freeTotal c.hbar z.1).1 / c.hbar)) * J u z := trialPhaseIsometry_ae _ _ (J u)
  have he : J v = W (J u) := by
    apply Lp.ext
    filter_upwards [hJ, hW] with z hj hw
    rw [hj, hw, smul_eq_mul]
    have hz := collisionActiveEnergy_append (c := c) p b ((trialAnnularAppend p b).symm z.1)
    rw [(trialAnnularAppend p b).apply_symm_apply] at hz
    rw [← collisionForward_eq_cis, hz, forward_energy_add]
  change ⇑(J.symm (W (J u))) =ᵐ[_] _
  rw [← he, J.symm_apply_apply]
  exact hv

end QG.Scalar.Fields
