import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionFibreTransfer
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianEnergy
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionOrderedTransfer
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalDecay

/-! The compact collision keeps the same upper transfer bound across
both full physical occupation sums and both exterior restrictions. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.CellRegion Canonical.RadialDelay
open private HardEnergySupported from QG.Scalar.Fields.Transfers.MovingHardSpectatorEnergyTransfer
open private collisionEnergySupported collisionCartesianEnergy
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionEnergyCharts
open private collisionActiveCompress_transfer collisionAnnularLift_transfer collisionInactiveLift_transfer
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionFibreTransfer
open private collisionCartesianInput_support collisionCartesianInput_adjoint_support
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianEnergy
open private collisionScale_ge_one collisionSoftCap_nonneg
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalSum

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
  {h r B : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand h r) (hr : 1 ≤ r) (hB : 0 ≤ B)

private theorem collisionCartesianSum_transfer {C w : ℝ} (hC : 0 ≤ C) (o i b a l : ℕ)
    (T : CollisionCartesianRows V h r o i b a l) (hT : ∀ s d, ‖T s d‖ ≤ C)
    (hSup : ∀ s d D u, collisionEnergySupported (collisionCartesianEnergy c) D u →
      collisionEnergySupported (collisionCartesianEnergy c) (D+w) (T s d u)) :
    TrialTransferUp x.F.energy
      (movingOrderedWait_collisionCartesianSum x.F hV hSoft o i b a l hr hB hC T hT) w := by
  intro D
  let P := x.F.energy.P (Iic D)
  let Q := x.F.energy.P (Iic (D+w))
  ext v : 1
  let Hsum := movingOrderedWait_collisionCartesianSum_hasSum x.F hV hSoft o i b a l hr hB hC T hT (P v)
  refine HasSum.unique (Hsum.mapL Q) (Hsum.congr_fun fun z => ?_)
  by_cases hz : (z.1 : ℝ) ≤ B*r^2
  · simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_left hz, smul_apply,
      ContinuousLinearMap.comp_apply, map_smul]
    have hU := collisionCartesianInput_support x hV hSoft (z.1+i) (l+a) z.2 D v
    let U := movingOrderedWait_collisionCartesianInput x.F hV h r hSoft (z.1+i) (l+a) z.2 (P v)
    rw [collisionCartesianInput_adjoint_support x hV hSoft (z.1+o) (l+b) z.2 (D+w)
      (T z.1 z.2 U) (hSup z.1 z.2 D U hU)]
  · simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_right hz, zero_apply, map_zero]

/-- A bound on the literal measured active coefficient gives the same
bound on the physical row with all spectator occupations present. -/
theorem movingOrderedWait_collisionOfMeasuredRow_transfer (o i b a l : ℕ)
    (T : Lp ℂ 2 (dm (i+(l+a))) →L[ℂ] Lp ℂ 2 (dm (o+(l+b)))) {w : ℝ}
    (hT : ∀ D u, HardEnergySupported c.hbar D u → HardEnergySupported c.hbar (D+w) (T u)) :
    TrialTransferUp x.F.energy (movingOrderedWait_collisionOfMeasuredRow x.F hV hSoft o i b a l T hr hB) w := by
  unfold movingOrderedWait_collisionOfMeasuredRow movingOrderedWait_collisionOfActiveRow
  apply collisionCartesianSum_transfer x hV hSoft hr hB
  intro s d
  exact collisionInactiveLift_transfer _
    (collisionAnnularLift_transfer hV _ (collisionActiveCompress_transfer hV T hT) s) d

theorem MixedCollisionRow.separatedCountRow_transfer {j : ℕ} (A : MixedCollisionRow j) :
    TrialTransferUp x.F.energy (A.separatedCountRow x.F hV hSoft hr hB)
      (c.hbar * (A.m+2 : ℕ) * A.radius + 8 * |c.hbar| * A.l * r ^ (-1/2 : ℝ)) :=
  movingOrderedWait_collisionOfMeasuredRow_transfer x hV hSoft hr hB _ _ _ _ _
    (A.separatedOrdered c r) (fun _ v hv => A.separatedOrdered_transfer c (zero_lt_one.trans_le hr) v hv)

private theorem collisionSeparatedSum_sqrt_transfer {ι : Type*} {j : ℕ}
    (s : Finset ι) (A : ι → MixedCollisionRow j) {D : ℝ} (hD : 0 ≤ D) (hR : D^2 ≤ r)
    (hRows : ∀ i ∈ s, c.hbar * ((A i).m+2 : ℕ) * (A i).radius + 8 * |c.hbar| * (A i).l ≤ D) :
    TrialTransferUp x.F.energy (movingOrderedWait_separatedCollisionSum x.F hV hSoft hr hB s A) (Real.sqrt r) := by
  have hs : r ^ (-1/2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hC : D ≤ Real.sqrt r := (Real.le_sqrt hD (zero_le_one.trans hr)).2 hR
  intro b
  simp only [movingOrderedWait_separatedCollisionSum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  refine ((A i).separatedCountRow_transfer x hV hSoft hr hB).enlarge b _ ?_
  apply add_le_add_right _ b
  exact (add_le_add_right (mul_le_of_le_one_right (by positivity) hs) _).trans ((hRows i hi).trans hC)

theorem movingOrderedWait_separatedCollisionPaired_transfer {ι : Type*} {j : ℕ}
    (s : Finset ι) (A : ι → MixedCollisionRow j) {D : ℝ} (hD : 0 ≤ D) (hR : D^2 ≤ r)
    (hRows : ∀ i ∈ s, c.hbar * max ((A i).m+2 : ℕ) ((A i).n+2 : ℕ) * (A i).radius +
      8 * |c.hbar| * (A i).l ≤ D) :
    TrialTransferUp x.F.energy (movingOrderedWait_separatedCollisionPaired x.F hV hSoft hr hB s A) (Real.sqrt r) := by
  have hForward := collisionSeparatedSum_sqrt_transfer x hV hSoft hr hB s A hD hR fun i hi => by
    refine (add_le_add_left ?_ _).trans (hRows i hi)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast le_max_left ((A i).m+2) ((A i).n+2)) c.quantum.le) (A i).radius_nonneg
  have hReverse := collisionSeparatedSum_sqrt_transfer x hV hSoft hr hB s (fun i => (A i).reverse) hD hR
    fun i hi => by
      change c.hbar * ((A i).n+2 : ℕ) * (A i).radius + 8 * |c.hbar| * (A i).l ≤ D
      refine (add_le_add_left ?_ _).trans (hRows i hi)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast le_max_right ((A i).m+2) ((A i).n+2)) c.quantum.le) (A i).radius_nonneg
  intro b
  simp only [movingOrderedWait_separatedCollisionPaired, mul_add, add_mul, hForward b, hReverse b]

/-- The original two-sided exterior compression preserves the square-root
transfer and both signed free limits of the all-occupation collision. -/
theorem movingOrderedWait_physicalPairedCollision_shell {M : UpperMesh}
    (d : Design c M) (F : Profiles) (a start : ℝ) (n : ℕ)
    (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale n))
    {L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {ι : Type*} (s : Finset ι)
    (A : ι → MixedCollisionRow (d.windows.stage (scale n))) (ϑ : Canonical.LogMass.Cutoff)
    {χ : ℝ → ℝ} (hχ : Measurable χ) {C D : ℝ} (hχC : ∀ e, |χ e| ≤ C)
    (hD : 0 ≤ D) (hR : D^2 ≤ scale n)
    (hRows : ∀ i ∈ s, c.hbar * max ((A i).m+2 : ℕ) ((A i).n+2 : ℕ) * (A i).radius +
      8 * |c.hbar| * (A i).l ≤ D) :
    let B := movingOrderedWait_physicalPairedCollision x d F a start n hV hSoft hL ha s A χ
    let P := trialSoftEnergyProjection x a n
    IsSelfAdjoint B ∧ P*B = B ∧ B*P = B ∧ TrialTransferUp x.F.energy B (Real.sqrt (scale n)) ∧
      (∀ b, x.F.energy.P (Iic (b-Real.sqrt (scale n))) * B =
        x.F.energy.P (Iic (b-Real.sqrt (scale n))) * B * x.F.energy.P (Iic b)) ∧
      (∀ v, Tendsto (fun t => B (x.F.free t v)) (cocompact ℝ) (𝓝 0)) := by
  intro B P
  let V₀ := movingOrderedWait_separatedCollisionPaired x.F hV hSoft (B := 2*a/L)
    (collisionScale_ge_one n) (collisionSoftCap_nonneg a hL ha) s A
  have hB₀ := movingOrderedWait_physicalPairedCollision_selfAdjoint x d F a start n hV hSoft hL ha s A hχ hχC
  have hBand := movingOrderedWait_collisionSandwich_support x d F a start n χ V₀
  have hTransfer := movingOrderedWait_collisionSandwich_transfer x d F a start n hχ hχC
    (movingOrderedWait_separatedCollisionPaired_transfer x hV hSoft (collisionScale_ge_one n)
      (collisionSoftCap_nonneg a hL ha) s A hD hR hRows)
  refine ⟨hB₀,hBand.1,hBand.2,hTransfer,?_,
    movingOrderedWait_physicalPairedCollision_freeDecay x hV d F a start n hSoft hL ha s A ϑ hχ hχC⟩
  intro b
  have he := hTransfer.lower_of_selfAdjoint hB₀ (b-Real.sqrt (scale n))
  simpa only [sub_add_cancel, B, movingOrderedWait_physicalPairedCollision] using he.symm

end QG.Scalar.Fields
