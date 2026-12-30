import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSeparatedRow

/-! The literal energy-transfer width of the reordered compact row,
before lifting it through the two unchanged soft occupations. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private collisionOrderedModes collisionModesCast collisionOrderedLength collisionOrderedPermutation
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSeparatedRow
open private trialBlockPerm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension
open private hardModePermutation hardModePermutation_ae from QG.Scalar.Fields.Transfers.MovingHardSpectatorBose
open private permModes permModes_apply permModes_preserving from QG.Boson.Removal
open private HardEnergySupported hardMixedSeparatedProduct_support hardSpectatorCartesianRow_support
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorEnergyTransfer

private theorem collisionModesCast_support (h b : ℝ) {m n : ℕ} (e : m = n)
    (v : Lp ℂ 2 (dm m)) :
    HardEnergySupported h b (collisionModesCast e v) ↔ HardEnergySupported h b v := by
  subst n
  rfl

private theorem collisionPerm_energy (h : ℝ) {n : ℕ} (e : Equiv.Perm (Fin n)) (z : Modes n) :
    (freeTotal h (permModes e z).1).1 = (freeTotal h z.1).1 := by
  simp only [permModes_apply, freeTotal_time, Function.comp_apply]
  exact Equiv.sum_comp e (fun i : Fin n => h * ‖z.1 i‖)

private theorem collisionModePermutation_support (h b : ℝ) {n : ℕ} (e : Equiv.Perm (Fin n))
    (v : Lp ℂ 2 (dm n)) : HardEnergySupported h b (hardModePermutation e v) ↔ HardEnergySupported h b v := by
  constructor
  · intro hv
    have ha := (permModes_preserving e.symm).quasiMeasurePreserving.ae (hardModePermutation_ae e v)
    have hb := (permModes_preserving e.symm).quasiMeasurePreserving.ae hv
    filter_upwards [ha, hb] with z h₁ h₂ hz
    have he : permModes e (permModes e.symm z) = z := by
      ext i <;> simp [permModes_apply, Function.comp_def]
    have hvz := h₂ (by rwa [collisionPerm_energy])
    rw [Function.comp_apply, he] at h₁
    exact h₁.symm.trans hvz
  · intro hv
    filter_upwards [hardModePermutation_ae e v, (permModes_preserving e).quasiMeasurePreserving.ae hv]
      with z h₁ h₂ hz
    exact h₁.trans (h₂ (by rwa [collisionPerm_energy]))

private theorem collisionOrderedModes_support (h b : ℝ) {n : ℕ} (I : Finset (Fin n)) (l : ℕ)
    (v : Lp ℂ 2 (dm (n-I.card+(l+I.card)))) :
    HardEnergySupported h b (collisionOrderedModes I l v) ↔ HardEnergySupported h b v := by
  let J := collisionModesCast (collisionOrderedLength I l)
  let e := trialBlockPerm (collisionOrderedPermutation I) (Equiv.refl (Fin l))
  change HardEnergySupported h b (hardModePermutation e (J v)) ↔ _
  exact (collisionModePermutation_support h b e (J v)).trans (collisionModesCast_support h b _ v)

namespace MixedCollisionRow

variable {j : ℕ} (A : MixedCollisionRow j)

/-- The original compact hard and soft coefficient moves free energy by
the outgoing active width and the two separated hard-spectator widths. -/
theorem separatedOrdered_transfer (c : Constants) {r : ℝ} (hr : 0 < r) {b : ℝ}
    (v : Lp ℂ 2 (dm (A.n+2-A.inputHard.card+(A.l+A.inputHard.card))))
    (hv : HardEnergySupported c.hbar b v) :
    HardEnergySupported c.hbar
      (b + (c.hbar * (A.m+2 : ℕ) * A.radius + 8 * |c.hbar| * A.l * r ^ (-1/2 : ℝ)))
      (A.separatedOrdered c r v) := by
  let J := collisionOrderedModes A.inputHard A.l
  let K := collisionOrderedModes A.outputHard A.l
  let P := hardMixedSeparatedProduct (l := A.l) A.inputHard r
  let Q := hardMixedSeparatedProduct (l := A.l) A.outputHard r
  let T := hardSpectatorCartesianRow c A.energy_measurable A.radius_nonneg
    A.kernel_measurable A.kernel_bound A.kernel_support
  let α : ℂ := Real.sqrt (((A.inputHard.card+A.l).choose A.inputHard.card : ℝ) *
    ((A.outputHard.card+A.l).choose A.outputHard.card : ℝ))
  let w := c.hbar * (A.m+2 : ℕ) * A.radius
  let s := 4 * |c.hbar| * A.l * r ^ (-1/2 : ℝ)
  have hJ : HardEnergySupported c.hbar b (J v) :=
    (collisionOrderedModes_support c.hbar b A.inputHard A.l v).mpr hv
  have hP := hardMixedSeparatedProduct_support A.inputHard A.inputNonempty hr hJ
  have hT := hardSpectatorCartesianRow_support c A.energy_measurable A.radius_nonneg A.kernel_measurable
    A.kernel_bound A.kernel_support hP
  have hQ := hardMixedSeparatedProduct_support A.outputHard A.outputNonempty hr hT
  change HardEnergySupported c.hbar ((b+s)+w+s) (Q (T (P (J v)))) at hQ
  have hα : HardEnergySupported c.hbar ((b+s)+w+s) (α • Q (T (P (J v)))) := by
    filter_upwards [Lp.coeFn_smul α (Q (T (P (J v)))), hQ] with z hz hc ht
    rw [hz, Pi.smul_apply, hc ht, smul_zero]
  have hK := (collisionOrderedModes_support c.hbar ((b+s)+w+s) A.outputHard A.l
    (K.symm (α • Q (T (P (J v)))))).mp
  have he : ((b+s)+w+s) = b+(w+8 * |c.hbar| * A.l * r ^ (-1/2 : ℝ)) := by dsimp [s]; ring
  change HardEnergySupported c.hbar (b+(w+8 * |c.hbar| * A.l * r ^ (-1/2 : ℝ)))
    (K.symm (α • Q (T (P (J v)))))
  rw [← he]
  apply hK
  change HardEnergySupported c.hbar ((b+s)+w+s) (K (K.symm (α • Q (T (P (J v))))))
  rw [K.apply_symm_apply]
  exact hα

end MixedCollisionRow
end QG.Scalar.Fields
