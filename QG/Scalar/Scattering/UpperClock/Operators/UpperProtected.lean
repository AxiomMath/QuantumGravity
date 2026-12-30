import QG.Scalar.Scattering.UpperClock.Operators.UpperDelayBounds
import QG.Scalar.Scattering.Reserves.ReserveDataDecay
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellReserve
import QG.Scalar.Scattering.UpperClock.Operators.UpperClockAssembly

/-! Orthogonality, occupation and free decay of the protected upper space. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Classical InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay LogMass QG.Scalar.Scattering

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private reserveDataLane reserveDataLane_space reserveDataLane_count from QG.Scalar.Scattering.Reserves.ReserveDataDecay
open private CellReserve.Data.spaceComplete from QG.Canonical.CellReserve

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}

private theorem number_projection_event (x : Realized c) (n : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    x.F.number.P E * CellFrame.numberAt x n =
      if (n : ℝ) ∈ E then CellFrame.numberAt x n else 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let Q := CellFrame.numberAt x n
  change x.F.number.P E (Q v) = _
  have hF : ∀ k, x.F.wave k (Q v) =ᵐ[volume] fun a =>
      if k = n then x.F.wave k v a else 0 := by
    intro k
    filter_upwards [x.F.count _ (measurableSet_singleton (n : ℝ)) k v] with a ha
    simpa only [Q, CellFrame.numberAt, mem_singleton_iff, Nat.cast_inj] using ha
  by_cases hn : (n : ℝ) ∈ E
  · rw [ite_eq_left hn]
    apply wave_extensionality x.F
    intro k
    filter_upwards [hF k, x.F.count E hE k (Q v)] with a ha hb
    by_cases hk : k = n
    · subst k
      rw [hb, ite_eq_left hn]
    · rw [hb, ha, ite_eq_right hk, ite_self]
  · rw [ite_eq_right hn]
    apply Boson.wave_eq_zero x.F
    intro k
    filter_upwards [hF k, x.F.count E hE k (Q v)] with a ha hb
    by_cases hk : k = n
    · subst k
      rw [hb, ite_eq_right hn]
      rfl
    · rw [hb, ha, ite_eq_right hk, ite_self]
      rfl

private theorem number_commute_of_supported (x : Realized c) {Q : Op x.H}
    (hQ : IsSelfAdjoint Q) (n : ℕ) (h : CellFrame.numberAt x n * Q = Q)
    {E : Set ℝ} (hE : MeasurableSet E) : Commute Q (x.F.number.P E) := by
  have hleft : x.F.number.P E * Q = if (n : ℝ) ∈ E then Q else 0 := by
    calc
      _ = (x.F.number.P E * CellFrame.numberAt x n) * Q := by rw [mul_assoc, h]
      _ = _ := by rw [number_projection_event x n hE]; split <;> simp [h]
  have hh := congrArg star hleft
  rw [star_mul, (x.F.number.symm E hE).star_eq, hQ.star_eq] at hh
  change Q * x.F.number.P E = x.F.number.P E * Q
  rw [hleft, hh]
  split <;> simp [hQ.star_eq]

/-- The completed reserve projection commutes with every physical number
projection, including across arbitrarily high occupation counts. -/
theorem reserve_number_commute (V : CellReserve.Data x M ϑ) (j : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) : Commute (V.R j) (x.F.number.P E) := by
  let N := x.F.number.P E
  let S := V.space j
  have hN : N.adjoint = N := (x.F.number.symm E hE).adjoint_eq
  have hInv : ∀ v ∈ S, N v ∈ S := by
    let L := S.comap N.toLinearMap
    have hclosed : IsClosed (L : Set x.H.E) := (Submodule.isClosed_topologicalClosure _).preimage N.continuous
    apply show S ≤ L from ?_
    rw [show S = _ from reserveDataLane_space V j]
    apply Submodule.topologicalClosure_minimal _ _ hclosed
    refine iSup_le fun k v hv => ?_
    have hvS : v ∈ S := by
      rw [show S = _ from reserveDataLane_space V j]
      exact Submodule.le_topologicalClosure _ (le_iSup (reserveDataLane V j) k hv)
    have hcount := reserveDataLane_count V j k hv
    have hNv : N v = if (k : ℝ) ∈ E then v else 0 := by
      by_cases hk : (k : ℝ) ∈ E
      · rw [ite_eq_left hk]
        apply wave_extensionality x.F
        intro l
        by_cases hl : l = k
        · subst l
          filter_upwards [x.F.count E hE k v] with a ha
          rw [ha, ite_eq_left hk]
        · filter_upwards [x.F.count E hE l v, hcount l hl] with a ha hb
          rw [ha, hb]
          simp only [Pi.zero_apply, ite_self]
      · rw [ite_eq_right hk]
        apply Boson.wave_eq_zero x.F
        intro l
        by_cases hl : l = k
        · subst l
          filter_upwards [x.F.count E hE k v] with a ha
          rw [ha, ite_eq_right hk]
          rfl
        · filter_upwards [x.F.count E hE l v, hcount l hl] with a ha hb
          rw [ha, hb]
          simp only [Pi.zero_apply, ite_self]
    change N v ∈ S
    rw [hNv]
    split
    · exact hvS
    · exact S.zero_mem
  apply ContinuousLinearMap.ext
  intro v
  change S.starProjection (N v) = N (S.starProjection v)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hInv _ (S.starProjection_apply_mem v))
  intro w hw
  rw [← map_sub, ← hN, ContinuousLinearMap.adjoint_inner_left]
  exact S.starProjection_inner_eq_zero v _ (hInv w hw)

/-- The three protected projections are mutually orthogonal and their sum
is the canonical protected-space projection in each physical cell. -/
theorem protectedSpace_projection (F : CellFrame.Data x M X) (j : ℕ) :
    CellFrame.IsProjection (protectedSpace V F j) := by
  let Pa := F.Pa
  let Pb := F.Pb
  let P := cellProjection x M j
  let R := V.R j
  let Q := Pa + Pb
  have hPa : star Pa = Pa := F.activeProjection.1.star_eq
  have hPb : star Pb = Pb := F.pairProjection.1.star_eq
  have hR : star R = R := (V.projection j).1.star_eq
  have h3 : star (CellFrame.numberAt x 3) = CellFrame.numberAt x 3 :=
    (x.F.number.symm _ (measurableSet_singleton (3 : ℝ))).star_eq
  have ha : Pa * CellFrame.numberAt x 3 = Pa := by
    have he := congrArg star (show CellFrame.numberAt x 3 * Pa = Pa from F.activeCount)
    simpa only [star_mul, h3, hPa] using he
  have hab : Pa * Pb = 0 := by
    have hb : CellFrame.numberAt x 2 * Pb = Pb := F.pairCount
    conv_lhs => rw [← ha, mul_assoc, ← hb]
    have he := number_projection_event x 2 (measurableSet_singleton (3 : ℝ))
    have hz : CellFrame.numberAt x 3 * CellFrame.numberAt x 2 = 0 := by
      change x.F.number.P {(3 : ℝ)} * CellFrame.numberAt x 2 = 0
      rw [he, ite_eq_right]
      simp only [mem_singleton_iff, Nat.cast_ofNat]
      norm_num
    rw [← mul_assoc (CellFrame.numberAt x 3), hz, zero_mul, mul_zero]
  have hba : Pb * Pa = 0 := by
    simpa only [star_mul, hPa, hPb, star_zero]
      using congrArg star hab
  have hQ : CellFrame.IsProjection Q := ⟨F.activeProjection.1.add F.pairProjection.1, by
    change (Pa + Pb) * (Pa + Pb) = _
    rw [add_mul, mul_add, mul_add, hab, hba, F.activeProjection.2, F.pairProjection.2, add_zero, zero_add]⟩
  have hcomm : Commute Q P := ((F.cells j).2.1.add_left (F.cells j).2.2.1)
  have hPQ : CellFrame.IsProjection (P * Q) := by
    constructor
    · change star (P * Q) = _
      rw [star_mul, (cellProjection_selfAdjoint x M j).star_eq, hQ.1.star_eq, hcomm.eq]
    · calc
        (P * Q) * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
        _ = (P * P) * (Q * Q) := by rw [hcomm.eq]; simp only [mul_assoc]
        _ = P * Q := by rw [show P * P = P from cellProjection_idempotent x M j, hQ.2]
  have hd : P * Q * R = 0 := by
    have he := protectedSpace_reserve V F j
    change (P * Q + R) * R = R at he
    rw [add_mul, (V.projection j).2] at he
    exact add_right_cancel (he.trans (zero_add _).symm)
  have hrd : R * (P * Q) = 0 := by
    simpa only [star_mul, hPQ.1.star_eq, hR, star_zero]
      using congrArg star hd
  change CellFrame.IsProjection (P * Q + R)
  exact ⟨hPQ.1.add (V.projection j).1, by
    have hRR : R * R = R := (V.projection j).2
    calc
      _ = ((P * Q) * (P * Q) + (P * Q) * R) + (R * (P * Q) + R * R) :=
        add_mul _ _ _ |>.trans (congrArg₂ (· + ·) (mul_add _ _ _) (mul_add _ _ _))
      _ = _ := by rw [hd, hrd, hPQ.2, hRR, add_zero, zero_add]⟩

theorem protectedSpace_count (F : CellFrame.Data x M X) (j : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) : Commute (protectedSpace V F j) (x.F.number.P E) :=
  ((energy_number_commute x (cellEvent_measurable c M j) hE).mul_left
    ((number_commute_of_supported x F.activeProjection.1 3 F.activeCount hE).add_left
      (number_commute_of_supported x F.pairProjection.1 2 F.pairCount hE))).add_left
    (reserve_number_commute V j hE)

theorem upperCompression_count (F : CellFrame.Data x M X) : CompressionCount d V F :=
  fun j _ hE => ⟨protectedSpace_count F j hE, delayLI_number_commute x d j hE⟩

theorem protectedSpace_decays (F : CellFrame.Data x M X) (j : ℕ) :
    CellFrame.decaysOnFree x (protectedSpace V F j) := by
  intro out v
  let P := cellProjection x M j
  have ha := (F.activeDecay out v).add (F.pairDecay out v)
  have hP := P.continuous.tendsto (0 : x.H.E)
  rw [zero_add] at ha
  simpa only [protectedSpace, add_apply, mul_apply_eq_comp, Function.comp_apply, map_zero, zero_add]
    using (hP.comp ha).add (reserveData_decays V j out v)

end QG.Canonical.UpperClock
