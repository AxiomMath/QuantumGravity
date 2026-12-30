import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockSum
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinSupport
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialTransfer

/-! Sharp free-energy cuts on the mixed spectator collision. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.CellFrame

private def hardEnergyEvent (h : ℝ) (j : ℕ) (B : Set ℝ) : Set (Modes j) :=
  {p | (freeTotal h p.1).1 ∈ B}

private theorem hardEnergyEvent_measurable {B : Set ℝ} (hB : MeasurableSet B) (h : ℝ) (j : ℕ) :
    MeasurableSet (hardEnergyEvent h j B) :=
  hB.preimage (((ShellObservable.charge h).measurable j).fst.comp measurable_fst)

private def hardEnergyCut {B : Set ℝ} (hB : MeasurableSet B) (h : ℝ) (j : ℕ) :
    Lp ℂ 2 (dm j) →L[ℂ] Lp ℂ 2 (dm j) :=
  hardModeCut (hardEnergyEvent_measurable hB h j)

private def HardEnergySupported {j : ℕ} (h b : ℝ) (u : Lp ℂ 2 (dm j)) : Prop :=
  ∀ᵐ p ∂dm j, b < (freeTotal h p.1).1 → u p = 0

private theorem hardEnergyCut_supported {j : ℕ} (h b : ℝ) (u : Lp ℂ 2 (dm j)) :
    HardEnergySupported h b (hardEnergyCut (B := Iic b) measurableSet_Iic h j u) := by
  filter_upwards [hardModeCut_ae (hardEnergyEvent_measurable (B := Iic b) measurableSet_Iic h j) u]
    with p hp hbp
  rw [hardEnergyCut, hp, indicator_of_notMem (show p ∉ hardEnergyEvent h j (Iic b) from hbp.not_ge)]

private theorem HardEnergySupported.cut_eq {j : ℕ} {h b : ℝ} {u : Lp ℂ 2 (dm j)}
    (hu : HardEnergySupported h b u) : hardEnergyCut (B := Iic b) measurableSet_Iic h j u = u := by
  apply Lp.ext
  filter_upwards [hardModeCut_ae (hardEnergyEvent_measurable (B := Iic b) measurableSet_Iic h j) u, hu]
    with p hp hzero
  rw [hardEnergyCut, hp]
  by_cases hb : (freeTotal h p.1).1 ≤ b
  · exact indicator_of_mem (show p ∈ hardEnergyEvent h j (Iic b) from hb) _
  · rw [indicator_of_notMem (show p ∉ hardEnergyEvent h j (Iic b) from hb)]
    exact (hzero (lt_of_not_ge hb)).symm

private theorem hardMixedSeparatedProduct_support {a l : ℕ} (I : Finset (Fin (a+1)))
    (hI : I.Nonempty) {r : ℝ} (hr : 0 < r) {h b : ℝ} {u : HardSpectatorL2 a l}
    (hu : HardEnergySupported h b u) :
    HardEnergySupported h (b + 4 * |h| * l * r ^ (-1/2 : ℝ))
      (hardMixedSeparatedProduct I r u) := by
  let e := b + 4 * |h| * l * r ^ (-1/2 : ℝ)
  have hz := hardMixedSeparatedProduct_energy I hI hr h
    (S := Iic b) (T := Ioi e) measurableSet_Ioi
    (fun x hx y hy => by
      have hxy : 4 * |h| * l * r ^ (-1/2 : ℝ) < x - y := by
        change e < x at hx
        change y ≤ b at hy
        dsimp only [e] at hx
        linarith
      exact hxy.trans_le (le_abs_self _))
    (hu.mono fun _ hp hb => hp (lt_of_not_ge hb))
  let v := hardMixedSeparatedProduct I r u
  have hzero := Lp.ext_iff.mp hz
  filter_upwards [hzero, hardModeCut_ae (hardEnergyEvent_measurable (B := Ioi e) measurableSet_Ioi h
    ((a+1)+l)) v, Lp.coeFn_zero ℂ 2 (dm ((a+1)+l))] with p hp hcut h0 hgt
  change hardModeCut (hardEnergyEvent_measurable (B := Ioi e) measurableSet_Ioi h
    ((a+1)+l)) v p = (0 : HardSpectatorL2 a l) p at hp
  rw [hcut, indicator_of_mem (show p ∈ hardEnergyEvent h ((a+1)+l) (Ioi e) from hgt), h0] at hp
  exact hp

private def hardAppendedEnergy {j l : ℕ} (h : ℝ) (z : Modes l × Shell j) : ℝ :=
  (freeTotal h (Fin.append z.2 z.1.1)).1

private theorem hardAppendedEnergy_eq {j l : ℕ} (h : ℝ) (z : Modes l × Shell j) :
    hardAppendedEnergy h z = h * (∑ i, ‖z.2 i‖) + (freeTotal h z.1.1).1 := by
  rw [hardAppendedEnergy, freeTotal_time, freeTotal_time, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum]

private theorem hardSpectatorCarrier_support_iff {j l : ℕ} (h b : ℝ)
    (u : Lp ℂ 2 (dm (j+l))) :
    HardEnergySupported h b u ↔
      ∀ᵐ z ∂(dm l).prod (volume : Measure (Shell j)),
        b < hardAppendedEnergy h z → hardSpectatorCarrier j l u z = 0 := by
  constructor
  · intro hu
    filter_upwards [hardSpectatorCarrier_ae j l u, hardSpectatorCarrier_ae_pullback j l hu]
      with z hc hz hb
    ext d
    exact (hc d).trans (hz d hb)
  · intro hu
    let C := hardEnergyCut (B := Iic b) measurableSet_Iic h (j+l)
    have he : C u = u := by
      apply (hardSpectatorCarrier j l).injective
      apply Lp.ext
      filter_upwards [hardSpectatorCarrier_ae j l (C u), hardSpectatorCarrier_ae j l u,
        hardSpectatorCarrier_ae_pullback j l
          (hardModeCut_ae (hardEnergyEvent_measurable (B := Iic b) measurableSet_Iic h (j+l)) u), hu]
        with z hc hU hcut hz
      ext d
      rw [hc d]
      change hardModeCut _ u (Fin.append z.2 z.1.1, Fin.append d z.1.2) = _
      rw [hcut d]
      by_cases hb : hardAppendedEnergy h z ≤ b
      · rw [indicator_of_mem (show (Fin.append z.2 z.1.1, Fin.append d z.1.2) ∈
          hardEnergyEvent h (j+l) (Iic b) from hb), hU d]
      · rw [indicator_of_notMem (show (Fin.append z.2 z.1.1, Fin.append d z.1.2) ∉
          hardEnergyEvent h (j+l) (Iic b) from hb), hz (lt_of_not_ge hb)]
        rfl
    have hs := hardEnergyCut_supported h b u
    change HardEnergySupported h b (C u) at hs
    simpa only [he] using hs

variable {m n l : ℕ} {R C : ℝ} {E : Modes l → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (c : Constants) (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- The outgoing active legs alone pay the upper energy transfer of the
literal Cartesian middle. The unchanged spectator energy cancels for
every spectator momentum without an upper restriction on that measure. -/
private theorem hardSpectatorCartesianRow_support {b : ℝ} {u : HardSpectatorL2 (n+1) l}
    (hu : HardEnergySupported c.hbar b u) :
    HardEnergySupported c.hbar (b + c.hbar * (m+1 : ℕ) * R)
      (hardSpectatorCartesianRow c hE hR hmK hC hK u) := by
  let w := c.hbar * (m+1 : ℕ) * R
  let A : Set (Modes l × Shell (n+2)) := {z | hardAppendedEnergy c.hbar z ≤ b}
  let B : Set (Modes l × Shell (m+1)) := {z | hardAppendedEnergy c.hbar z ≤ b+w}
  let I := hardSpectatorCarrier (n+2) l
  let O := hardSpectatorCarrier (m+1) l
  let T := spatialTrialActiveSpinRow c (dm l) hE hR hmK hC hK 0
  have hA : ∀ᵐ z ∂(dm l).prod volume, z ∉ A → I u z = 0 :=
    ((hardSpectatorCarrier_support_iff c.hbar b u).mp hu).mono
      fun _ h hz => h (lt_of_not_ge hz)
  have hAB (d e) (s : Modes l) (P : Space3) (k : Shell m) (q : Shell (n+1))
      (hne : K d e (atSpatial c P k,atSpatial c P q) ≠ 0)
      (hi : (s,atSpatial c P q) ∈ A) : (s,atSpatial c P k) ∈ B := by
    change hardAppendedEnergy c.hbar (s,atSpatial c P q) ≤ b at hi
    change hardAppendedEnergy c.hbar (s,atSpatial c P k) ≤ b+w
    rw [hardAppendedEnergy_eq] at hi ⊢
    have hIn : 0 ≤ c.hbar * ∑ i, ‖atSpatial c P q i‖ :=
      mul_nonneg c.quantum.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hOut : c.hbar * ∑ i, ‖atSpatial c P k i‖ ≤ w := by
      have hh : (∑ i, ‖atSpatial c P k i‖) ≤ (m+1 : ℕ) * R := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m+1))))
          fun i _ => (hK d e hne).1 i
      simpa only [w, mul_assoc] using mul_le_mul_of_nonneg_left hh c.quantum.le
    linarith
  have hv := spatialTrialActiveSpinRow_support c (dm l) hE hR hmK hC hK 0 (I u) hA hAB
  apply (hardSpectatorCarrier_support_iff c.hbar (b+w) (O.symm (T (I u)))).mpr
  rw [show hardSpectatorCarrier (m+1) l (O.symm (T (I u))) = T (I u) from O.apply_symm_apply _]
  exact hv.mono fun _ hz hout => hz (not_le.mpr hout)

variable {H : Hilbert} {h : ℝ} (F : Fock H h)

private theorem hardFockColumn_energy (j : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    (hardFockColumn F j).comp (F.energy.P B) =
      (hardEnergyCut hB h j).comp (hardFockColumn F j) := by
  ext v : 1
  apply Lp.ext
  have hW := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins j)))).ae
    (F.particles _ (measurable_fst hB) j v)
  rw [← F.totalEnergy B hB] at hW
  filter_upwards [hardFockColumn_ae F j (F.energy.P B v), hardFockColumn_ae F j v,
    hardModeCut_ae (hardEnergyEvent_measurable hB h j) (hardFockColumn F j v), hW]
    with p h₁ h₂ h₃ h₄
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₁, hardEnergyCut, h₃]
  have hp := congrFun h₄ p.2
  by_cases hb : p ∈ hardEnergyEvent h j B
  · rw [indicator_of_mem hb, h₂, hp]
    simp only [ite_eq_left (show freeTotal h p.1 ∈ Prod.fst ⁻¹' B from hb)]
  · rw [indicator_of_notMem hb, hp]
    simp only [ite_eq_right (show freeTotal h p.1 ∉ Prod.fst ⁻¹' B from hb), Pi.zero_apply]

private theorem hardFockColumn_adjoint_energy (j : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    (F.energy.P B).comp (hardFockColumn F j).adjoint =
      (hardFockColumn F j).adjoint.comp (hardEnergyCut hB h j) := by
  have he := congrArg ContinuousLinearMap.adjoint (hardFockColumn_energy F j hB)
  change ContinuousLinearMap.adjoint _ = _ at he
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at he
  have hP : (F.energy.P B).adjoint = F.energy.P B := F.energy.symm B hB
  have hC : (hardEnergyCut hB h j).adjoint = hardEnergyCut hB h j :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (hardModeCut_selfAdjoint (hardEnergyEvent_measurable hB h j))
  rwa [hP, hC] at he


private theorem hardFockCollision_transfer {i o : ℕ} {w : ℝ}
    (T : Lp ℂ 2 (dm i) →L[ℂ] Lp ℂ 2 (dm o))
    (ht : ∀ b u, HardEnergySupported h b u → HardEnergySupported h (b+w) (T u)) :
    TrialTransferUp F.energy (hardFockCollision F T) w := by
  intro b
  ext v : 1
  let u := hardFockColumn F i (F.energy.P (Iic b) v)
  have hu : HardEnergySupported h b u := by
    change HardEnergySupported h b ((hardFockColumn F i).comp (F.energy.P (Iic b)) v)
    rw [hardFockColumn_energy F i measurableSet_Iic]
    exact hardEnergyCut_supported h b (hardFockColumn F i v)
  change ((F.energy.P (Iic (b+w))).comp (hardFockColumn F o).adjoint) (T u) =
    (hardFockColumn F o).adjoint (T u)
  rw [hardFockColumn_adjoint_energy F o measurableSet_Iic, ContinuousLinearMap.comp_apply,
    (ht b u hu).cut_eq]

/-- Upper energy transfer through the complete mixed row, with the
screened Fock compression and both signed spectator averages in place. -/
theorem hardMixedCollisionBlock_transfer (G : Fock H c.hbar) {r : ℝ} (hr : 0 < r)
    (I : Finset (Fin (n+2))) (O : Finset (Fin (m+1)))
    (hI : I.Nonempty) (hO : O.Nonempty) :
    TrialTransferUp G.energy
      (hardMixedCollisionBlock G r I O (hardSpectatorCartesianRow c hE hR hmK hC hK))
      (c.hbar * (m+1 : ℕ) * R + 8 * |c.hbar| * l * r ^ (-1/2 : ℝ)) := by
  let s := 4 * |c.hbar| * l * r ^ (-1/2 : ℝ)
  let w := c.hbar * (m+1 : ℕ) * R
  let Q := hardMixedSeparatedProduct (l := l) O r
  let A := hardSpectatorCartesianRow c hE hR hmK hC hK
  let P := hardMixedSeparatedProduct (l := l) I r
  have hT : TrialTransferUp G.energy (hardFockCollision G (Q.comp (A.comp P))) (w+2*s) := by
    apply hardFockCollision_transfer
    intro b u hu
    have h₁ := hardMixedSeparatedProduct_support I hI hr hu
    have h₂ := hardSpectatorCartesianRow_support c hE hR hmK hC hK h₁
    have h₃ := hardMixedSeparatedProduct_support O hO hr h₂
    change HardEnergySupported c.hbar ((b+s)+w+s) (Q (A (P u))) at h₃
    change HardEnergySupported c.hbar (b+(w+2*s)) (Q (A (P u)))
    rw [show b+(w+2*s) = (b+s)+w+s from by ring]
    exact h₃
  have he : w+2*s = c.hbar * (m+1 : ℕ) * R + 8 * |c.hbar| * l * r ^ (-1/2 : ℝ) := by
    dsimp only [w, s]
    ring
  intro b
  rw [← he]
  simp only [hardMixedCollisionBlock, mul_smul_comm, smul_mul_assoc]
  exact congrArg (_ • ·) (hT b)

variable {c}
namespace MixedCollisionRow

variable {j : ℕ} (A : MixedCollisionRow j) (G : Fock H c.hbar)

/-- The original compact row carries both its active upper transfer
and the exact spectator price through to the physical spectral cut. -/
theorem operator_transfer {r : ℝ} (hr : 0 < r) :
    TrialTransferUp G.energy (A.operator G r)
      (c.hbar * (A.m+2 : ℕ) * A.radius + 8 * |c.hbar| * A.l * r ^ (-1/2 : ℝ)) :=
  hardMixedCollisionBlock_transfer c A.energy_measurable A.radius_nonneg A.kernel_measurable
    A.kernel_bound A.kernel_support G hr A.inputHard A.outputHard A.inputNonempty A.outputNonempty

end MixedCollisionRow

/-- The checked transfers of the measured rows add under the finite
stage sum with the common transfer width. -/
theorem movingHardCollisionSum_transfer {ι : Type*} {j : ℕ} (G : Fock H c.hbar)
    (s : Finset ι) (A : ι → MixedCollisionRow j) {r w : ℝ} (hr : 0 < r)
    (hw : ∀ i ∈ s, c.hbar * ((A i).m+2 : ℕ) * (A i).radius +
      8 * |c.hbar| * (A i).l * r ^ (-1/2 : ℝ) ≤ w) :
    TrialTransferUp G.energy (movingHardCollisionSum G s A r) w := by
  classical
  intro b
  simp only [movingHardCollisionSum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => ((A i).operator_transfer G hr).enlarge b (b+w) (add_le_add_right (hw i hi) b)

/-- The whole collision sum satisfies the manuscript's square-root
transfer budget once the stage radius dominates the fixed active
support and all hard spectator transfers. -/
theorem movingHardCollisionSum_sqrt_transfer {ι : Type*} {j : ℕ} (G : Fock H c.hbar)
    (s : Finset ι) (A : ι → MixedCollisionRow j) {r C₀ : ℝ} (hr : 1 ≤ r) (hC₀ : 0 ≤ C₀)
    (hR₀ : C₀ ^ 2 ≤ r)
    (hA : ∀ i ∈ s, c.hbar * ((A i).m+2 : ℕ) * (A i).radius + 8 * |c.hbar| * (A i).l ≤ C₀) :
    TrialTransferUp G.energy (movingHardCollisionSum G s A r) (Real.sqrt r) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hs : r ^ (-1/2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hC : C₀ ≤ Real.sqrt r := (Real.le_sqrt hC₀ hr₀.le).2 hR₀
  refine movingHardCollisionSum_transfer G s A hr₀ fun i hi => ?_
  apply le_trans _ ((hA i hi).trans hC)
  exact add_le_add (le_refl _) (mul_le_of_le_one_right (by positivity) hs)

open Recognition Canonical.CellRegion Canonical.RadialDelay
open private collisionTaper_borel from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSandwich

/-- The hard projection and free-energy taper preserve the width of
the middle row. This is the upper transfer of the actual collision
sandwich in the ordered trial. -/
theorem movingOrderedWait_collisionSandwich_transfer {M : UpperMesh}
    (x : Realized c) (d : Design c M) (F₀ : Profiles) (a start : ℝ) (i : ℕ)
    {χ : ℝ → ℝ} (hχ : Measurable χ) {C₀ : ℝ} (hC₀ : ∀ e, |χ e| ≤ C₀)
    {V : Op x.H} {w : ℝ} (hV : TrialTransferUp x.F.energy V w) :
    TrialTransferUp x.F.energy (movingOrderedWait_collisionSandwich x d F₀ a start i χ V) w := by
  let hf := collisionTaper_borel i hχ hC₀
  let P := movingOrderedWait_collisionProjection x d F₀ a start i
  let W := x.F.energy.bounded (fun e => (χ (e / scale i) : ℂ))
  have hZero (B : Op x.H) (hB : ∀ b, Commute B (x.F.energy.P (Iic b))) :
      TrialTransferUp x.F.energy B 0 := by
    intro b
    rw [add_zero, ← (hB b).eq, mul_assoc, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hP : TrialTransferUp x.F.energy P 0 := hZero P fun b => by
    rw [← boundedInd x.F.energy (show MeasurableSet (Iic b) from measurableSet_Iic)]
    exact movingOrderedWait_collisionProjection_commutes x d F₀ a start i (indBB measurableSet_Iic)
  have hW : TrialTransferUp x.F.energy W 0 := hZero W fun b => by
    rw [← boundedInd x.F.energy (show MeasurableSet (Iic b) from measurableSet_Iic)]
    apply ContinuousLinearMap.ext
    intro v
    change x.F.energy.bounded _ (x.F.energy.bounded _ v) =
      x.F.energy.bounded _ (x.F.energy.bounded _ v)
    rw [boundedMul _ hf (indBB measurableSet_Iic), boundedMul _ (indBB measurableSet_Iic) hf, mul_comm]
  have h := (((hP.mul hW).mul hV).mul (hW.mul hP))
  simpa only [zero_add, add_zero, movingOrderedWait_collisionSandwich, P, W] using h

end QG.Scalar.Fields
