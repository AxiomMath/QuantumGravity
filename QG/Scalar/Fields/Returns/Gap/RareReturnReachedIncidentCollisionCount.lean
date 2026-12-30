import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalSum
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialTransfer

/-! Literal ordinary count transfer through the all-occupation collision. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral Scattering Canonical.CellRegion Canonical.RadialDelay
open private collisionCartesianInput_annular collisionCartesianSlice_out
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianSum
open private trialAnnularProjection_commute
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
open private collisionTaper_borel from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSandwich
open private collisionScale_ge_one collisionSoftCap_nonneg
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalSum

variable {H : Hilbert} {h₀ : ℝ} (F : Fock H h₀)
variable {V : Set Space3} (hV : MeasurableSet V)

private theorem incident_number_cut_annular (p q : ℕ) (D : ℝ) :
    F.number.P (Iic D) * trialAnnularProjection F hV p q =
      if ((p+q : ℕ) : ℝ) ≤ D then trialAnnularProjection F hV p q else 0 := by
  unfold trialAnnularProjection
  rw [← mul_assoc, ← F.number.inter _ _ measurableSet_Iic (measurableSet_singleton _)]
  by_cases h : ((p+q : ℕ) : ℝ) ≤ D
  · rw [inter_eq_right.mpr (show {((p+q : ℕ) : ℝ)} ⊆ Iic D from
      singleton_subset_iff.mpr (show ((p+q : ℕ) : ℝ) ∈ Iic D from h)), ite_eq_left h]
  · have hh : Iic D ∩ {((p+q : ℕ) : ℝ)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨hx,hy⟩
      rw [mem_singleton_iff.mp hy] at hx
      exact h hx
    have hEmpty : F.number.P ∅ = 0 := by
      ext v
      have hMass := F.number.mass v ∅ .empty
      simp only [MeasureTheory.Measure.real,MeasureTheory.measure_empty,ENNReal.toReal_zero] at hMass
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hMass.symm)
    rw [hh, hEmpty, zero_mul, ite_eq_right h]

private theorem incident_annular_cut_number (p q : ℕ) (D : ℝ) :
    trialAnnularProjection F hV p q * F.number.P (Iic D) =
      if ((p+q : ℕ) : ℝ) ≤ D then trialAnnularProjection F hV p q else 0 := by
  have he := congrArg star (incident_number_cut_annular F hV p q D)
  have hN := (F.number.symm (Iic D) measurableSet_Iic).star_eq
  have hP := (trialAnnularProjection_selfAdjoint F hV p q).star_eq
  by_cases h : ((p+q : ℕ) : ℝ) ≤ D
  · simpa only [ite_eq_left h,star_mul,hN,hP] using he
  · simpa only [ite_eq_right h,star_mul,hN,hP,star_zero] using he

private theorem incident_cartesian_number_cut {h r : ℝ}
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (p b d : ℕ) (D : ℝ) (v : H.E) :
    movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d (F.number.P (Iic D) v) =
      if ((p+(b+d) : ℕ) : ℝ) ≤ D then
        movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d v else 0 := by
  let U := movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d
  change U (F.number.P (Iic D) v) = _
  rw [← collisionCartesianInput_annular F hV hSoft p b d (F.number.P (Iic D) v)]
  rw [← mul_apply_eq_comp, incident_annular_cut_number]
  split <;> simp only [zero_apply,map_zero,collisionCartesianInput_annular]

/-- A separated row changes the full occupation only by the difference
of the two changed lists. Both spectator counts are unchanged. -/
theorem rareReturn_incident_collision_cartesian_count_transfer
    {h r : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand h r) (o i b a l : ℕ)
    {B C : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (T : CollisionCartesianRows V h r o i b a l) (hT : ∀ s d, ‖T s d‖ ≤ C) :
    TrialTransferUp F.number
      (movingOrderedWait_collisionCartesianSum F hV hSoft o i b a l hr hB hC T hT)
      ((o : ℝ)+b-i-a) := by
  intro D
  let d := (o : ℝ)+b-i-a
  let P := F.number.P (Iic D)
  let Q := F.number.P (Iic (D+d))
  ext v : 1
  let Ssum := movingOrderedWait_collisionCartesianSum_hasSum F hV hSoft o i b a l hr hB hC T hT (P v)
  refine HasSum.unique (Ssum.mapL Q) (Ssum.congr_fun fun z => ?_)
  let W := movingOrderedWait_collisionCartesianSlice F hV hSoft o i b a l (B := B) T z
  change Q (W (P v)) = W (P v)
  by_cases hz : ((z.1+i+((l+a)+z.2) : ℕ) : ℝ) ≤ D
  · have hOut : ((z.1+o+(z.2+(l+b)) : ℕ) : ℝ) ≤ D+d := by
      push_cast at hz ⊢
      dsimp [d]
      linarith
    rw [← collisionCartesianSlice_out F hV hSoft o i b a l T z (P v)]
    change (Q * trialAnnularProjection F hV (z.1+o) (z.2+(l+b))) (W (P v)) =
      trialAnnularProjection F hV (z.1+o) (z.2+(l+b)) (W (P v))
    rw [incident_number_cut_annular, ite_eq_left hOut]
  · have hZero : W (P v) = 0 := by
      unfold W movingOrderedWait_collisionCartesianSlice
      split_ifs
      · simp only [smul_apply,ContinuousLinearMap.comp_apply,P,
          incident_cartesian_number_cut F hV hSoft,ite_eq_right hz,map_zero,smul_zero]
      · rfl
    rw [hZero,map_zero]

/-- The installed measured row has the same count transfer after both sums
over the unchanged spectator lists. -/
theorem rareReturn_incident_collision_separated_count_transfer {c : Constants} {j : ℕ}
    (F' : Fock H c.hbar)
    {r B : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) r)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (A : MixedCollisionRow j) :
    TrialTransferUp F'.number (A.separatedCountRow F' hV hSoft hr hB)
      ((A.m : ℝ)-A.n) := by
  have hMo : A.outputHard.card ≤ A.m+2 := by
    simpa only [Finset.card_univ,Fintype.card_fin] using A.outputHard.card_le_univ
  have hNi : A.inputHard.card ≤ A.n+2 := by
    simpa only [Finset.card_univ,Fintype.card_fin] using A.inputHard.card_le_univ
  have hEq : (((A.m+2-A.outputHard.card : ℕ) : ℝ)+A.outputHard.card -
      ((A.n+2-A.inputHard.card : ℕ) : ℝ)-A.inputHard.card) = (A.m : ℝ)-A.n := by
    push_cast [Nat.cast_sub hMo,Nat.cast_sub hNi]
    ring
  rw [← hEq]
  unfold MixedCollisionRow.separatedCountRow movingOrderedWait_collisionOfMeasuredRow
    movingOrderedWait_collisionOfActiveRow
  apply rareReturn_incident_collision_cartesian_count_transfer

private theorem incident_number_transfer_zero (S : Spectrum H) (P : Op H)
    (hP : ∀ D, Commute P (S.P (Iic D))) : TrialTransferUp S P 0 := by
  intro D
  rw [add_zero, ← (hP D).eq,mul_assoc, ← S.inter _ _ measurableSet_Iic measurableSet_Iic,inter_self]

variable {c : Constants} {M : UpperMesh}

private theorem incident_collision_count_sandwich (x : Realized c)
    (d : Design c M) (F₀ : Profiles) (a start : ℝ) (n : ℕ)
    {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ} (hχC : ∀ e, |χ e| ≤ C)
    {T : Op x.H} {w : ℝ} (hT : TrialTransferUp x.F.number T w) :
    TrialTransferUp x.F.number (movingOrderedWait_collisionSandwich x d F₀ a start n χ T) w := by
  let P := movingOrderedWait_collisionProjection x d F₀ a start n
  let Z := x.F.energy.bounded (fun e => (χ (e/scale n) : ℂ))
  have hP : TrialTransferUp x.F.number P 0 := by
    apply incident_number_transfer_zero
    intro D
    ext v : 1
    apply wave_extensionality x.F
    intro j
    have hD := measurableSet_Iic (a := D)
    filter_upwards [movingOrderedWait_collisionProjection_wave x d F₀ a start n j
        (x.F.number.P (Iic D) v),
      movingOrderedWait_collisionProjection_wave x d F₀ a start n j v,
      x.F.count (Iic D) hD j (P v), x.F.count (Iic D) hD j v] with k h₁ h₂ h₃ h₄
    change x.F.wave j (P (x.F.number.P (Iic D) v)) k =
      x.F.wave j (x.F.number.P (Iic D) (P v)) k
    rw [h₁,h₃,h₄,h₂]
    split_ifs <;> rfl
  have hZ : TrialTransferUp x.F.number Z 0 := by
    apply incident_number_transfer_zero
    intro D
    ext v : 1
    apply wave_extensionality x.F
    intro j
    have hD := measurableSet_Iic (a := D)
    have hBB := collisionTaper_borel n hχ hχC
    filter_upwards [fock_energy_bounded_wave x.F hBB j (x.F.number.P (Iic D) v),
      fock_energy_bounded_wave x.F hBB j v, x.F.count (Iic D) hD j (Z v),
      x.F.count (Iic D) hD j v] with k h₁ h₂ h₃ h₄
    change x.F.wave j (Z (x.F.number.P (Iic D) v)) k =
      x.F.wave j (x.F.number.P (Iic D) (Z v)) k
    rw [h₁,h₃,h₄,h₂]
    split_ifs <;> simp
  simpa only [zero_add,add_zero,movingOrderedWait_collisionSandwich,P,Z] using
    (((hP.mul hZ).mul hT).mul (hZ.mul hP))

/-- Both orientations of the installed tapered collision have a common
ordinary number width bounded by the largest absolute changed count
difference of the selected rows. Neither unchanged spectator list is capped. -/
theorem rareReturn_incident_collision_paired_count_transfer (x : Realized c)
    (d : Design c M) (F₀ : Profiles) (a start : ℝ) (n : ℕ)
    (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale n))
    {L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {ι : Type*} (s : Finset ι)
    (A : ι → MixedCollisionRow (d.windows.stage (scale n)))
    {χ : ℝ → ℝ} (hχ : Measurable χ) {C w : ℝ} (hχC : ∀ e, |χ e| ≤ C)
    (hWidth : ∀ i ∈ s, |((A i).m : ℝ)-(A i).n| ≤ w) :
    TrialTransferUp x.F.number
      (movingOrderedWait_physicalPairedCollision x d F₀ a start n hV hSoft hL ha s A χ) w := by
  let hr := collisionScale_ge_one n
  let hB := collisionSoftCap_nonneg a hL ha
  have hSum (B : ι → MixedCollisionRow (d.windows.stage (scale n)))
      (hB' : ∀ i ∈ s, ((B i).m : ℝ)-(B i).n ≤ w) :
      TrialTransferUp x.F.number (movingOrderedWait_separatedCollisionSum x.F hV hSoft hr hB s B) w := by
    intro D
    simp only [movingOrderedWait_separatedCollisionSum,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    exact (rareReturn_incident_collision_separated_count_transfer hV x.F hSoft hr hB (B i)).enlarge
      D _ (add_le_add_right (hB' i hi) D)
  have hf := hSum A fun i hi => (le_abs_self _).trans (hWidth i hi)
  have hb := hSum (fun i => (A i).reverse) fun i hi => by
    change ((A i).n : ℝ)-(A i).m ≤ w
    rw [← neg_sub]
    exact (neg_le_abs _).trans (hWidth i hi)
  apply incident_collision_count_sandwich x d F₀ a start n hχ hχC
  intro D
  simp only [movingOrderedWait_separatedCollisionPaired,mul_add,add_mul,hf D,hb D]

end QG.Scalar.Fields
