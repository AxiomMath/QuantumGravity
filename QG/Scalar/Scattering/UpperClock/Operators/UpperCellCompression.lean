import QG.Canonical.UpperClock
import QG.Scalar.Scattering.Radial.OccupationRadialCarrier
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge

/-! Count and cell dependencies of the two-sided upper-clock form. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel RadialDelay RadialForms LogMass QG.Scalar.Scattering

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}

def cellEvent (c : Constants) (M : UpperMesh) (j : ℕ) : Set ℝ :=
  (fun e => e / c.mass) ⁻¹' M.cell j

theorem cellEvent_measurable (c : Constants) (M : UpperMesh) (j : ℕ) :
    MeasurableSet (cellEvent c M j) :=
  (measurable_id.div_const c.mass) measurableSet_Ico

theorem cellProjection_idempotent (x : Realized c) (M : UpperMesh) (j : ℕ) :
    cellProjection x M j * cellProjection x M j = cellProjection x M j := by
  change x.F.energy.P (cellEvent c M j) * x.F.energy.P (cellEvent c M j) = _
  rw [← x.F.energy.inter _ _ (cellEvent_measurable c M j) (cellEvent_measurable c M j), Set.inter_self]
  rfl

theorem cellProjection_selfAdjoint (x : Realized c) (M : UpperMesh) (j : ℕ) :
    IsSelfAdjoint (cellProjection x M j) :=
  x.F.energy.symm _ (cellEvent_measurable c M j)

private theorem mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

theorem cellProjection_boundedEnergy (x : Realized c) (M : UpperMesh) (j : ℕ) (v : x.H.E) :
    boundedEnergy x (c.mass * M.edge (j+1)) (cellProjection x M j v) := by
  have hsub : cellEvent c M j ⊆ Set.Iic (c.mass * M.edge (j+1)) := by
    intro e he
    have h := (div_lt_iff₀ (mass_pos c)).mp he.2
    exact (h.trans_eq (mul_comm _ _)).le
  unfold boundedEnergy
  have h := congrArg (fun A : Op x.H => A v)
    (x.F.energy.inter (Set.Iic (c.mass * M.edge (j+1))) _ measurableSet_Iic (cellEvent_measurable c M j))
  rw [Set.inter_eq_right.mpr hsub] at h
  exact h.symm

private theorem energy_number_commute (x : Realized c) {I J : Set ℝ}
    (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    Commute (x.F.energy.P I) (x.F.number.P J) := by
  apply ContinuousLinearMap.ext
  intro v
  change x.F.energy.P I (x.F.number.P J v) = x.F.number.P J (x.F.energy.P I v)
  rw [x.F.totalEnergy I hI]
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.particles _ (measurable_fst hI) n (x.F.number.P J v),
    x.F.particles _ (measurable_fst hI) n v, x.F.count J hJ n v,
    x.F.count J hJ n (x.F.charge.P (Prod.fst ⁻¹' I) v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃]
  by_cases hp : freeTotal c.hbar k ∈ Prod.fst ⁻¹' I <;>
    by_cases hn : (n : ℝ) ∈ J <;> simp [hp, hn]

theorem cellProjection_count (x : Realized c) (M : UpperMesh) (j n : ℕ) {v : x.H.E}
    (hv : finiteCount x n v) : finiteCount x n (cellProjection x M j v) := by
  have h := congrArg (fun A : Op x.H => A v)
    (energy_number_commute x (cellEvent_measurable c M j) (measurableSet_Iic (a := (n : ℝ)))).symm.eq
  change x.F.number.P (Set.Iic (n : ℝ)) (cellProjection x M j v) =
    cellProjection x M j (x.F.number.P (Set.Iic (n : ℝ)) v) at h
  rwa [hv] at h

theorem carrier_number_commute {width : ℕ → Option ℝ} (T : Carrier x ϑ width)
    {J : Set ℝ} (hJ : MeasurableSet J) : Commute T.op (x.F.number.P J) := by
  apply ContinuousLinearMap.ext
  intro v
  change T.op (x.F.number.P J v) = x.F.number.P J (T.op v)
  apply wave_extensionality x.F
  intro n
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    by_cases h : (2 + (m : ℝ)) ∈ J
    · have hin : x.F.wave (2+m) (x.F.number.P J v) =ᵐ[volume] x.F.wave (2+m) v := by
        filter_upwards [x.F.count J hJ (2+m) v] with k hk
        simpa [h] using hk
      have hout : x.F.wave (2+m) (x.F.number.P J (T.op v)) =ᵐ[volume] x.F.wave (2+m) (T.op v) := by
        filter_upwards [x.F.count J hJ (2+m) (T.op v)] with k hk
        simpa [h] using hk
      have hvalid := x.F.valid (2+m) (x.F.number.P J v)
      exact (T.wave (2+m) (x.F.number.P J v)).trans
        ((occupationCartesianRadialTransform_congr c ϑ (T.widthValid (2+m))
          ⟨hvalid.1, hvalid.2.2⟩ hin).trans ((T.wave (2+m) v).symm.trans hout.symm))
    · have hin : x.F.wave (2+m) (x.F.number.P J v) =ᵐ[volume] 0 := by
        filter_upwards [x.F.count J hJ (2+m) v] with k hk
        simpa [h] using hk
      have hout : x.F.wave (2+m) (x.F.number.P J (T.op v)) =ᵐ[volume] 0 := by
        filter_upwards [x.F.count J hJ (2+m) (T.op v)] with k hk
        simpa [h] using hk
      have hvalid := x.F.valid (2+m) (x.F.number.P J v)
      refine (T.wave (2+m) (x.F.number.P J v)).trans
        ((occupationCartesianRadialTransform_congr c ϑ (T.widthValid (2+m))
          ⟨hvalid.1, hvalid.2.2⟩ hin).trans ?_)
      have hz := occupationCartesianRadialTransform_smul c ϑ (T.widthValid (2+m))
        ⟨(x.F.valid (2+m) v).1, (x.F.valid (2+m) v).2.2⟩ (a := 0)
      exact ((by simpa only [zero_smul] using hz :
        cartesian c (transform ϑ (width (2+m)) (invariant c (0 : Sector (2+m)))) =ᵐ[volume] 0)).trans
        hout.symm
  · refine (T.wave_small (Nat.lt_of_not_ge hn) (x.F.number.P J v)).trans ?_
    filter_upwards [T.wave_small (Nat.lt_of_not_ge hn) v, x.F.count J hJ n (T.op v)] with k hk hs
    rw [hs, hk]
    simp

theorem carrier_finiteCount {width : ℕ → Option ℝ} (T : Carrier x ϑ width) (n : ℕ) {v : x.H.E}
    (hv : finiteCount x n v) : finiteCount x n (T.op v) := by
  have h := congrArg (fun A : Op x.H => A v)
    (carrier_number_commute T (measurableSet_Iic (a := (n : ℝ)))).symm.eq
  change x.F.number.P (Set.Iic (n : ℝ)) (T.op v) = T.op (x.F.number.P (Set.Iic (n : ℝ)) v) at h
  rwa [hv] at h

/-- The two count commutations in the upper-clock delay interface, before constructing a flow. -/
def CompressionCount (d : Design c M) (V : CellReserve.Data x M ϑ) (F : CellFrame.Data x M X) : Prop :=
  ∀ j I, MeasurableSet I →
    Commute (protectedSpace V F j) (x.F.number.P I) ∧ Commute (LI x d j) (x.F.number.P I)

theorem compressionCount_of_data (A : Data d V) : CompressionCount d V A.frame :=
  fun j I hI => (A.delay j).2.2.2.2.1 I hI

theorem compress_finiteCount (F : CellFrame.Data x M X) (hc : CompressionCount d V F) (j n : ℕ)
    {v : x.H.E} (hv : finiteCount x n v) : finiteCount x n (compress d V F j v) := by
  let N := x.F.number.P (Set.Iic (n : ℝ))
  obtain ⟨hP, hL⟩ := hc j _ measurableSet_Iic
  have h := ((Commute.one_left N).sub_left hL).mul_left ((Commute.one_left N).sub_left hP)
  have he := congrArg (fun A : Op x.H => A v) h.symm.eq
  change N (compress d V F j v) = compress d V F j (N v) at he
  rwa [show N v = v from hv] at he

theorem protectedSpace_cell_left (F : CellFrame.Data x M X) (j : ℕ) :
    cellProjection x M j * protectedSpace V F j = protectedSpace V F j := by
  rw [protectedSpace, mul_add, ← mul_assoc, cellProjection_idempotent, V.inCell]

theorem protectedSpace_cell_right (F : CellFrame.Data x M X) (j : ℕ) :
    protectedSpace V F j * cellProjection x M j = protectedSpace V F j := by
  let P := cellProjection x M j
  have hR : V.R j * P = V.R j := by
    have h := congrArg star (V.inCell j)
    change star (P * V.R j) = star (V.R j) at h
    rwa [star_mul, (cellProjection_selfAdjoint x M j).star_eq, (V.projection j).1.star_eq] at h
  have hF := ((F.cells j).2.1.add_left (F.cells j).2.2.1).eq
  change (F.Pa + F.Pb) * P = P * (F.Pa + F.Pb) at hF
  change (P * (F.Pa + F.Pb) + V.R j) * P = P * (F.Pa + F.Pb) + V.R j
  rw [add_mul, hR, mul_assoc, hF, ← mul_assoc, cellProjection_idempotent]

theorem delay_cell_left (d : Design c M) (j : ℕ) :
    cellProjection x M j * LI x d j = LI x d j := by
  unfold LI
  rw [← mul_assoc, ← mul_assoc, cellProjection_idempotent]

theorem delay_cell_right (d : Design c M) (j : ℕ) :
    LI x d j * cellProjection x M j = LI x d j := by
  unfold LI
  rw [mul_assoc, cellProjection_idempotent]

theorem compress_cell_commute (F : CellFrame.Data x M X) (j : ℕ) :
    Commute (compress d V F j) (cellProjection x M j) := by
  let P := cellProjection x M j
  have hL : Commute (LI x d j) P := (delay_cell_right d j).trans (delay_cell_left d j).symm
  have hR : Commute (protectedSpace V F j) P :=
    (protectedSpace_cell_right F j).trans (protectedSpace_cell_left F j).symm
  exact ((Commute.one_left P).sub_left hL).mul_left ((Commute.one_left P).sub_left hR)

theorem compress_cell_fixed (F : CellFrame.Data x M X) (j : ℕ) {v : x.H.E}
    (hv : cellProjection x M j v = v) :
    cellProjection x M j (compress d V F j v) = compress d V F j v := by
  have he := congrArg (fun A : Op x.H => A v) (compress_cell_commute (d := d) (V := V) F j).symm.eq
  change cellProjection x M j (compress d V F j v) = compress d V F j (cellProjection x M j v) at he
  rwa [hv] at he

theorem compress_cell_complement (F : CellFrame.Data x M X) (j : ℕ) :
    compress d V F j * (1 - cellProjection x M j) = 1 - cellProjection x M j := by
  let P := cellProjection x M j
  have hp : (1 - protectedSpace V F j) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, protectedSpace_cell_right, sub_self, sub_zero]
  unfold compress
  rw [mul_assoc, hp, sub_mul, one_mul, mul_sub, mul_one, delay_cell_right, sub_self, sub_zero]

/-- Compression preserves bounded energy after enlarging the ceiling to contain the full cell. -/
theorem compress_boundedEnergy (F : CellFrame.Data x M X) (j : ℕ) {D : ℝ} {v : x.H.E}
    (hv : boundedEnergy x D v) :
    boundedEnergy x (max D (c.mass * M.edge (j+1))) (compress d V F j v) := by
  let E := x.F.energy.P (Set.Iic (max D (c.mass * M.edge (j+1))))
  let P := cellProjection x M j
  let D₀ := compress d V F j
  have hEP : E * P = P := by
    have hsub : cellEvent c M j ⊆ Set.Iic (max D (c.mass * M.edge (j+1))) := by
      intro e he
      exact ((div_lt_iff₀ (mass_pos c)).mp he.2).le.trans
        ((mul_comm (M.edge (j+1)) c.mass).le.trans (le_max_right _ _))
    change x.F.energy.P _ * x.F.energy.P (cellEvent c M j) = _
    rw [← x.F.energy.inter _ _ measurableSet_Iic (cellEvent_measurable c M j),
      Set.inter_eq_right.mpr hsub]
    rfl
  have hEv : E v = v := by
    let L := x.F.energy.P (Set.Iic D)
    have hEL : E * L = L := by
      dsimp [E, L]
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic,
        Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr (le_max_left _ _))]
    calc
      E v = E (L v) := congrArg E hv.symm
      _ = v := (congrArg (fun A : Op x.H => A v) hEL).trans hv
  have hdecomp : D₀ = P * D₀ + (1 - P) := by
    have h := compress_cell_complement (d := d) (V := V) F j
    change D₀ * (1 - P) = 1 - P at h
    rw [mul_sub, mul_one, (compress_cell_commute (d := d) (V := V) F j).eq] at h
    exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)
  change E (D₀ v) = D₀ v
  have hEPv : E (P v) = P v := congrArg (fun A : Op x.H => A v) hEP
  have hEPd : E (P (D₀ v)) = P (D₀ v) := congrArg (fun A : Op x.H => A (D₀ v)) hEP
  conv_lhs => rw [show D₀ v = P (D₀ v) + (v - P v) from congrArg (fun A : Op x.H => A v) hdecomp]
  rw [map_add, map_sub, hEPd, hEv, hEPv]
  exact (congrArg (fun A : Op x.H => A v) hdecomp).symm

end QG.Canonical.UpperClock
