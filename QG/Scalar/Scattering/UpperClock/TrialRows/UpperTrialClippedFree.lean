import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondRowCut
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRoundedCellPosition
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph

/-! The upper endpoint repair can cross a fine-mesh boundary. The extra
energy tail in the corresponding preimage vanishes on the free coarse row. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open Canonical.UpperClock (cellEvent cellEvent_measurable cellEvent_eq_Ico)
open private event_union event_mul_zero from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
open private complement_upper_cut from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails
open private energyCut_commutes_spatial from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation
open private coarseSpatialCut_commutes_free coarseSpatialCut_freeEnergy
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
open QG.Scalar.Fields (bounded_commutes_of_events)

private def clippedTrialEnergyBelow (q : ℕ → ℝ) (i : ℕ) (p : ℝ) : Set ℝ :=
  if p ≤ Nat.casesOn i 0 q then ∅ else
    if q i - Real.exp (-q i) < p then Iio p ∪ Ici (q i) else Iio p

private theorem clippedTrialEnergyBelow_measurable (q : ℕ → ℝ) (i : ℕ) (p : ℝ) :
    MeasurableSet (clippedTrialEnergyBelow q i p) := by
  unfold clippedTrialEnergyBelow
  split_ifs
  · exact MeasurableSet.empty
  · exact measurableSet_Iio.union measurableSet_Ici
  · exact measurableSet_Iio

private theorem roundedTrial_fineBoundary_preimage (q : ℕ → ℝ)
    (hHeadroom : ∀ k, q k ≤ q (k+1) - Real.exp (-q (k+1)))
    (i : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ q i) :
    coarseRowTrialCharge q i ⁻¹' {u : Four | max u.1 ‖u.2‖ < p} =
      (Prod.fst ⁻¹' clippedTrialEnergyBelow q i p) ∩ {u : Four | ‖u.2‖ < p} := by
  ext u
  have hs : (coarseRowTrialCharge q i u).2 = u.2 := by cases i <;> rfl
  change max (coarseRowTrialCharge q i u).1 (‖(coarseRowTrialCharge q i u).2‖) < p ↔
    u.1 ∈ clippedTrialEnergyBelow q i p ∧ ‖u.2‖ < p
  rw [hs, max_lt_iff]
  by_cases hs : ‖u.2‖ < p
  · rw [and_iff_left hs, and_iff_left hs]
    cases i with
    | zero =>
      change (if q 0 ≤ u.1 then q 0 - Real.exp (-q 0) else u.1) < p ↔
        u.1 ∈ (if p ≤ 0 then ∅ else
          if q 0 - Real.exp (-q 0) < p then Iio p ∪ Ici (q 0) else Iio p)
      rw [ite_eq_right (not_le_of_gt hp)]
      split_ifs <;> simp only [mem_union, mem_Iio, mem_Ici] <;> grind
    | succ k =>
      have hLower := hHeadroom k
      change (if q (k+1) ≤ u.1 then q (k+1) - Real.exp (-q (k+1))
        else if u.1 < q k ∧ ‖u.2‖ < q k then q k else u.1) < p ↔
        u.1 ∈ (if p ≤ q k then ∅ else
          if q (k+1) - Real.exp (-q (k+1)) < p then Iio p ∪ Ici (q (k+1)) else Iio p)
      split_ifs <;> simp only [mem_union, mem_Iio, mem_Ici, mem_empty_iff_false] <;> grind
  · simp only [hs, and_false]

private theorem clippedTrialEnergyBelow_free {H : Hilbert} (S : Spectrum H)
    (q : ℕ → ℝ) (i : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ q i) (v : H.E) :
    let D := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
    S.P (clippedTrialEnergyBelow q i p) (S.P D v) = S.P (Iio p) (S.P D v) := by
  intro D
  have hD : MeasurableSet D := by
    cases i with
    | zero => exact measurableSet_Iio
    | succ _ => exact measurableSet_Ico
  have hUp : D ⊆ Iio (q i) := by
    cases i with
    | zero => exact Subset.rfl
    | succ _ => exact fun _ h => h.2
  have hTail : Disjoint (Ici (q i)) D :=
    Set.disjoint_left.mpr fun e he h => (show e < q i from hUp h).not_ge (show q i ≤ e from he)
  unfold clippedTrialEnergyBelow
  split_ifs with hlo hCap
  · have hCut : Disjoint (Iio p) D := by
      cases i with
      | zero => exact (hp.not_ge hlo).elim
      | succ _ => exact Set.disjoint_left.mpr fun e he h => (show e < p from he).not_ge (hlo.trans (show q _ ≤ e from h.1))
    have h0 := event_mul_zero S measurableSet_Iio hD hCut
    change S.P ∅ (S.P D v) = (S.P (Iio p) * S.P D) v
    rw [h0, zero_apply]
    exact (lawZero S MeasurableSet.empty _).mp measure_empty
  · have hDisj : Disjoint (Iio p) (Ici (q i)) :=
      Set.disjoint_left.mpr fun e he hl => (show e < p from he).not_ge (hp'.trans (show q i ≤ e from hl))
    rw [← event_union S measurableSet_Iio measurableSet_Ici hDisj, add_apply]
    have h0 := DFunLike.congr_fun (event_mul_zero S measurableSet_Ici hD hTail) v
    change S.P (Ici (q i)) (S.P D v) = 0 at h0
    rw [h0, add_zero]
  · rfl


private theorem fittedBoundary_coordinate {c : Constants} {x : Realized c}
    {M : Canonical.RadialDelay.UpperMesh}
    {a : ℝ} {m : ℕ} {d : Canonical.RadialDelay.Design c M} (A : Canonical.CellRegion.Data x d.windows a m)
    (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four)
    (q : ℕ → ℝ) (hHeadroom : ∀ k, q k ≤ q (k+1) - Real.exp (-q (k+1)))
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hCoord : ∀ (i : ℕ) D, MeasurableSet D → ∀ v,
      F.coordinates (E.P D (A.active v)) (some i) =
        (R (some i)).P (coarseRowTrialCharge q i ⁻¹' D) (F.coordinates (A.active v) (some i)))
    (i : ℕ) {p : ℝ} (hp : 0 < p) (hpq : p ≤ q i) (v : x.H.E) :
    F.coordinates (E.P {u : Four | max u.1 ‖u.2‖ < p} (A.active v)) (some i) =
      (R (some i)).P (Prod.fst ⁻¹' clippedTrialEnergyBelow q i p)
        (F.coordinates (coarseSpatialCut x p (A.active v)) (some i)) := by
  let B : Set Space3 := {u | ‖u‖ < p}
  have hB : MeasurableSet B := measurableSet_lt continuous_norm.measurable measurable_const
  have hRadial : {u : Four | ‖u.2‖ < p} = Prod.snd ⁻¹' B := rfl
  have hPre : coarseRowTrialCharge q i ⁻¹' (Prod.snd ⁻¹' B) = Prod.snd ⁻¹' B := by
    cases i <;> rfl
  have hEvent : MeasurableSet {u : Four | max u.1 ‖u.2‖ < p} :=
    (measurable_fst.max measurable_snd.norm) measurableSet_Iio
  rw [hCoord i _ hEvent v,
    roundedTrial_fineBoundary_preimage q hHeadroom i hp hpq, hRadial,
    (R (some i)).inter _ _ (measurable_fst (clippedTrialEnergyBelow_measurable q i p))
      (measurable_snd hB), mul_apply_eq_comp]
  congr 1
  have hCut : coarseSpatialCut x p = x.F.charge.P (Prod.snd ⁻¹' B) := rfl
  rw [hCut, ← hSpatial B hB, hCoord i _ (measurable_snd hB) v, hPre]

variable {c : Constants} (x : Realized c)
variable {W : Canonical.RadialDelay.Windows} {a : ℝ} {m : ℕ}
  (A : Canonical.CellRegion.Data x W a m)

private theorem clippedTrialEnergyBelow_row_limit (F : FixedRowHilbertSum x.H)
    (q : ℕ → ℝ) (i : ℕ) (R : Spectrum (F.block (some i))) {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ q i) (out : Bool) (v : x.H.E)
    (hRow : let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
      Tendsto (fun t => delayFreeConjugate x (F.row i) t v)
        (times out) (𝓝 (x.F.energy.P D v)))
    (hSharp : ∀ u > 0, u ≤ q i →
      let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
      Tendsto (fun t => x.F.free (-t) ((R.P (Iio u) (F.coordinates (x.F.free t v) (some i))).val))
        (times out) (𝓝 (x.F.energy.P (Iio u) (x.F.energy.P D v)))) :
    let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
    Tendsto (fun t => x.F.free (-t)
      ((R.P (clippedTrialEnergyBelow q i p) (F.coordinates (x.F.free t v) (some i))).val))
      (times out) (𝓝 (x.F.energy.P (Iio p) (x.F.energy.P D v))) := by
  intro D
  rw [← clippedTrialEnergyBelow_free x.F.energy q i hp hp' v]
  unfold clippedTrialEnergyBelow
  split_ifs with hlo hCap
  · have h0 {H : Hilbert} (S : Spectrum H) : S.P ∅ = 0 := by
      ext w : 1
      exact (lawZero S MeasurableSet.empty w).mp measure_empty
    rw [h0 R, h0 x.F.energy]
    simpa only [zero_apply, Submodule.coe_zero, map_zero] using
      tendsto_const_nhds (x := (0 : x.H.E))
  · have hDisj : Disjoint (Iio p) (Ici (q i)) :=
      Set.disjoint_left.mpr fun e he hl => (show e < p from he).not_ge (hp'.trans (show q i ≤ e from hl))
    rw [← event_union R measurableSet_Iio measurableSet_Ici hDisj,
      ← event_union x.F.energy measurableSet_Iio measurableSet_Ici hDisj,
      ← complement_upper_cut R, ← complement_upper_cut x.F.energy]
    simp only [add_apply, sub_apply, one_apply_eq_self, Submodule.coe_add, Submodule.coe_sub,
      map_add, map_sub, F.coordinates_some]
    exact (hSharp p hp hp').add (hRow.sub (hSharp (q i) (hp.trans_le hp') le_rfl))
  · exact hSharp p hp hp'

private theorem charge_fittedCell_free {M : Canonical.RadialDelay.UpperMesh} (j : ℕ) :
    Canonical.UpperClock.fittedCell x.F.charge M j = Canonical.RadialDelay.cellProjection x M j := by
  let D : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  let B : Set Four := Prod.fst ⁻¹' cellEvent c M j
  have hD : MeasurableSet D :=
    ((measurable_fst.max measurable_snd.norm).div_const c.mass) measurableSet_Ico
  have hB : MeasurableSet B := measurable_fst (cellEvent_measurable c M j)
  change x.F.charge.P D = x.F.energy.P (cellEvent c M j)
  rw [x.F.totalEnergy _ (cellEvent_measurable c M j)]
  change x.F.charge.P D = x.F.charge.P B
  rw [← boundedInd _ hD, ← boundedInd _ hB]
  ext v : 1
  apply boundedCongr _ (indBB hD) (indBB hB)
  have hc : ∀ᵐ u ∂x.F.charge.law v, u ∈ cone := by
    rw [ae_iff]
    exact (lawZero _ measurableCone.compl v).mpr (by rw [Boson.charge_future x.F c.quantum.le, zero_apply])
  filter_upwards [hc] with u hu
  have he : (u ∈ D) = (u ∈ B) := by
    change (max u.1 ‖u.2‖ / c.mass ∈ M.cell j) = (u.1 / c.mass ∈ M.cell j)
    rw [max_eq_left hu]
  by_cases hb : u ∈ B
  · simp only [ind, indicator_of_mem hb, indicator_of_mem (he.mpr hb)]
  · simp only [ind, indicator_of_notMem hb, indicator_of_notMem (fun h => hb (he.mp h))]

private theorem coarseFreeRow_cell_absorbs {M : Canonical.RadialDelay.UpperMesh}
    (C : Canonical.CellReserve.Blocks M) (j : ℕ) :
    let q := trialPhysicalCoarseEdge c C
    let i := C.block j
    let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
    Canonical.RadialDelay.cellProjection x M j * x.F.energy.P D =
      Canonical.RadialDelay.cellProjection x M j := by
  intro q i D
  let B := cellEvent c M j
  change x.F.energy.P B * x.F.energy.P D = x.F.energy.P B
  have hD : MeasurableSet D := by
    have he (k : ℕ) : MeasurableSet (Nat.casesOn k (Iio (q 0)) (fun n => Ico (q n) (q (n+1)))) := by
      cases k with
      | zero => exact measurableSet_Iio
      | succ _ => exact measurableSet_Ico
    exact he i
  have hsub : B ⊆ D := by
    intro e he
    have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
    have hc := C.cellInBlock j he
    change e ∈ (show Set ℝ from Nat.casesOn (C.block j) (Iio (q 0)) (fun k => Ico (q k) (q (k+1))))
    cases hBlock : C.block j with
    | zero =>
      rw [hBlock] at hc
      change e < q 0
      simpa only [q, trialPhysicalCoarseEdge, mul_comm c.mass] using (div_lt_iff₀ hm).mp hc.2
    | succ k =>
      rw [hBlock] at hc
      exact ⟨(mul_comm _ _).trans_le ((le_div_iff₀ hm).mp hc.1),
        ((div_lt_iff₀ hm).mp hc.2).trans_eq (mul_comm _ _)⟩
  rw [← x.F.energy.inter _ _ (cellEvent_measurable c M j) hD,
    inter_eq_left.mpr hsub]


private theorem roundedTrial_fineBoundary_row_tendsto (F : FixedRowHilbertSum x.H)
    (q : ℕ → ℝ) (hHeadroom : ∀ k, q k ≤ q (k+1) - Real.exp (-q (k+1)))
    (i : ℕ) (E : Spectral x.H Four) (R : Spectral (F.block (some i)) Four)
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hCoordinates : ∀ B, MeasurableSet B → ∀ v,
      F.coordinates (E.P B (A.active v)) (some i) =
        R.P (coarseRowTrialCharge q i ⁻¹' B) (F.coordinates (A.active v) (some i)))
    (out : Bool) {p : ℝ} (hp : 0 < p) (hp' : p ≤ q i) (v : x.H.E)
    (hRow : ∀ w, let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
      Tendsto (fun t => delayFreeConjugate x (F.row i) t w)
        (times out) (𝓝 (x.F.energy.P D w)))
    (hSharp : ∀ u > 0, u ≤ q i → ∀ w,
      let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
      Tendsto (fun t => x.F.free (-t)
        ((R.P (Prod.fst ⁻¹' Iio u) (F.coordinates (x.F.free t w) (some i))).val))
        (times out) (𝓝 (x.F.energy.P (Iio u) (x.F.energy.P D w)))) :
    let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
    Tendsto (fun t => delayFreeConjugate x
      (F.row i * E.P {u : Four | max u.1 ‖u.2‖ < p} * A.active) t v)
      (times out) (𝓝 (x.F.energy.P (Iio p) (x.F.energy.P D (A.active v)))) := by
  intro D
  let S : Set Space3 := {P | ‖P‖ < p}
  let P := coarseSpatialCut x p
  let w := P (A.active v)
  let Q := x.F.energy.P D
  let R₀ : Spectrum (F.block (some i)) := (marginal R measurable_fst).spectral
  have hS : MeasurableSet S := measurableSet_lt continuous_norm.measurable measurable_const
  have hD : MeasurableSet D := by
    cases i with
    | zero => exact measurableSet_Iio
    | succ _ => exact measurableSet_Ico
  have hQ : Commute Q P := energyCut_commutes_spatial x hD hS
  have hAbs : x.F.energy.P (Iio p) * Q * P = x.F.energy.P (Iio p) * Q := by
    have hEQ : Commute (x.F.energy.P (Iio p)) Q := by
      show x.F.energy.P (Iio p) * x.F.energy.P D = x.F.energy.P D * x.F.energy.P (Iio p)
      rw [← x.F.energy.inter _ _ measurableSet_Iio hD,
        ← x.F.energy.inter _ _ hD measurableSet_Iio, inter_comm]
    rw [hEQ.eq, mul_assoc, coarseSpatialCut_freeEnergy, ← hEQ.eq]
  have hAw : Commute A.active P := active_commutes_charge x A (measurable_snd hS)
  have hFreeA (t : ℝ) : Commute A.active (x.F.free t) := by
    apply bounded_commutes_of_events x.F.energy _ _ (forwardBB c.hbar t)
    intro U hU
    rw [x.F.totalEnergy _ hU]
    exact active_commutes_charge x A (measurable_fst hU)
  have hRun (t : ℝ) : A.active (P (x.F.free t v)) = x.F.free t w := by
    have hAP : A.active * P * x.F.free t = x.F.free t * (P * A.active) := by
      rw [hAw.eq, mul_assoc, (hFreeA t).eq, ← mul_assoc, (coarseSpatialCut_commutes_free x p t).eq,
        mul_assoc]
    exact DFunLike.congr_fun hAP v
  have hStart (y : x.H.E) : R.P (Prod.snd ⁻¹' S) (F.coordinates (A.active y) (some i)) =
      F.coordinates (A.active (P y)) (some i) := by
    have h := hCoordinates (Prod.snd ⁻¹' S) (measurable_snd hS) y
    have he : coarseRowTrialCharge q i ⁻¹' (Prod.snd ⁻¹' S) = Prod.snd ⁻¹' S := by
      cases i <;> rfl
    rw [he, hSpatial S hS] at h
    change F.coordinates (P (A.active y)) (some i) = _ at h
    rw [← show A.active (P y) = P (A.active y) from DFunLike.congr_fun hAw.eq y] at h
    exact h.symm
  have h := clippedTrialEnergyBelow_row_limit x F q i R₀ hp hp' out w (hRow w)
    (fun u hu hu' => hSharp u hu hu' w)
  change Tendsto _ (times out) (𝓝 ((x.F.energy.P (Iio p) * Q * P) (A.active v))) at h
  rw [hAbs] at h
  refine h.congr fun t => ?_
  let B : Set Four := {u | max u.1 ‖u.2‖ < p}
  have hB : MeasurableSet B := (measurable_fst.max measurable_snd.norm) measurableSet_Iio
  have hr := hCoordinates B hB (x.F.free t v)
  rw [roundedTrial_fineBoundary_preimage q hHeadroom i hp hp'] at hr
  change F.coordinates (E.P B (A.active (x.F.free t v))) (some i) =
    R.P ((Prod.fst ⁻¹' clippedTrialEnergyBelow q i p) ∩ (Prod.snd ⁻¹' S))
      (F.coordinates (A.active (x.F.free t v)) (some i)) at hr
  rw [R.inter _ _ (measurable_fst (clippedTrialEnergyBelow_measurable q i p)) (measurable_snd hS)] at hr
  change F.coordinates (E.P B (A.active (x.F.free t v))) (some i) =
    R.P (Prod.fst ⁻¹' clippedTrialEnergyBelow q i p)
      (R.P (Prod.snd ⁻¹' S) (F.coordinates (A.active (x.F.free t v)) (some i))) at hr
  rw [hStart, hRun] at hr
  have he := congrArg Subtype.val hr
  rw [F.coordinates_some] at he
  change x.F.free (-t)
      ((R.P (Prod.fst ⁻¹' clippedTrialEnergyBelow q i p) (F.coordinates (x.F.free t w) (some i))).val) =
    x.F.free (-t) (F.row i (E.P B (A.active (x.F.free t v))))
  rw [he]


/-- Each installed rounded fine decision has the original sharp free-cell
strong limit. This uses its literal assigned physical row, including the
lower repair and any upper tail moved across one of its endpoints. -/
theorem roundedTrial_fittedCell_free {M : Canonical.RadialDelay.UpperMesh}
    (C : Canonical.CellReserve.Blocks M) (hFloor : 4/c.mass ≤ C.Eres)
    (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four)
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hOutside : ∀ B, MeasurableSet B → E.P B * (1 - A.active) = x.F.charge.P B * (1 - A.active))
    (hCoordinates : ∀ (i : ℕ) B, MeasurableSet B → ∀ v,
      F.coordinates (E.P B (A.active v)) (some i) =
        (R (some i)).P (coarseRowTrialCharge (trialPhysicalCoarseEdge c C) i ⁻¹' B)
          (F.coordinates (A.active v) (some i)))
    (j : ℕ) (hInside : F.row (C.block j) * (Canonical.UpperClock.fittedCell E M j * A.active) =
      Canonical.UpperClock.fittedCell E M j * A.active) (out : Bool) (v : x.H.E)
    (hRow : ∀ w,
      let q := trialPhysicalCoarseEdge c C
      let i := C.block j
      let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
      Tendsto (fun t => delayFreeConjugate x (F.row i) t w)
        (times out) (𝓝 (x.F.energy.P D w)))
    (hSharp : ∀ u > 0, u ≤ trialPhysicalCoarseEdge c C (C.block j) → ∀ w,
      let q := trialPhysicalCoarseEdge c C
      let i := C.block j
      let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
      Tendsto (fun t => x.F.free (-t) (((R (some i)).P (Prod.fst ⁻¹' Iio u)
        (F.coordinates (x.F.free t w) (some i))).val))
        (times out) (𝓝 (x.F.energy.P (Iio u) (x.F.energy.P D w)))) :
    Tendsto (fun t => delayFreeConjugate x (Canonical.UpperClock.fittedCell E M j) t v)
      (times out) (𝓝 (Canonical.RadialDelay.cellProjection x M j v)) := by
  let q := trialPhysicalCoarseEdge c C
  let i := C.block j
  let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
  let Q := x.F.energy.P D
  let b := c.mass * M.edge j
  let e := c.mass * M.edge (j+1)
  let B : Set Four := {u | max u.1 ‖u.2‖ / c.mass ∈ M.cell j}
  let L : Set Four := {u | max u.1 ‖u.2‖ < b}
  let U : Set Four := {u | max u.1 ‖u.2‖ < e}
  let Z := Canonical.RadialDelay.cellProjection x M j
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hb : 0 < b := mul_pos hm (M.low.trans_le (M.first ▸ M.ordered.monotone (Nat.zero_le j)))
  have hbe : b < e := mul_lt_mul_of_pos_left (M.ordered (Nat.lt_succ_self j)) hm
  have he : e ≤ q i := by
    have hh : M.edge (j+1) ≤ Canonical.CellReserve.coarseEdge C.firstPower i := by
      by_contra! hn
      let r := max (M.edge j) (Canonical.CellReserve.coarseEdge C.firstPower i)
      have hr : r ∈ M.cell j := ⟨le_max_left _ _, max_lt_iff.mpr ⟨M.ordered (Nat.lt_succ_self j), hn⟩⟩
      exact (not_lt_of_ge (le_max_right (M.edge j) (Canonical.CellReserve.coarseEdge C.firstPower i)))
        (C.cellInBlock j hr).2
    exact mul_le_mul_of_nonneg_left hh hm.le
  have hB : MeasurableSet B :=
    ((measurable_fst.max measurable_snd.norm).div_const c.mass) measurableSet_Ico
  have hL : MeasurableSet L := (measurable_fst.max measurable_snd.norm) measurableSet_Iio
  have hSet : L ∪ B = U := by
    ext u
    have hiff : u ∈ B ↔ b ≤ max u.1 ‖u.2‖ ∧ max u.1 ‖u.2‖ < e := by
      change (M.edge j ≤ max u.1 ‖u.2‖ / c.mass ∧ max u.1 ‖u.2‖ / c.mass < M.edge (j+1)) ↔ _
      rw [le_div_iff₀ hm, div_lt_iff₀ hm, mul_comm (M.edge j), mul_comm (M.edge (j+1))]
    change (max u.1 ‖u.2‖ < b ∨ u ∈ B) ↔ max u.1 ‖u.2‖ < e
    rw [hiff]
    exact ⟨fun h => h.elim (fun h => h.trans hbe) And.right,
      fun h => (lt_or_ge (max u.1 ‖u.2‖) b).elim Or.inl (fun hl => Or.inr ⟨hl,h⟩)⟩
  have hDisj : Disjoint L B := by
    refine Set.disjoint_left.mpr fun u hu hv => ?_
    have h := (le_div_iff₀ hm).mp hv.1
    exact (show max u.1 ‖u.2‖ < b from hu).not_ge (by simpa only [b, mul_comm c.mass] using h)
  have hDiff : E.P U - E.P L = E.P B := by
    rw [← hSet, ← event_union E hL hB hDisj]
    abel
  obtain ⟨_, _, _, _, hHeadroom, _⟩ := trialPhysicalCoarseEdge_spec c C hFloor
  have hUpper := roundedTrial_fineBoundary_row_tendsto x A F q hHeadroom i E (R (some i))
    hSpatial (hCoordinates i) out (hb.trans hbe) he v hRow hSharp
  have hLower := roundedTrial_fineBoundary_row_tendsto x A F q hHeadroom i E (R (some i))
    hSpatial (hCoordinates i) out hb (hbe.le.trans he) v hRow hSharp
  have hFreeDiff : x.F.energy.P (Iio e) - x.F.energy.P (Iio b) = Z := by
    have hd : Disjoint (Iio b) (Ico b e) :=
      Set.disjoint_left.mpr fun z hz h => (show z < b from hz).not_ge h.1
    have hUnion : Iio b ∪ Ico b e = Iio e := by
      ext r
      exact ⟨fun h => h.elim (fun h => h.trans hbe) (fun h => h.2),
        fun h => (lt_or_ge r b).elim Or.inl (fun hr => Or.inr ⟨hr,h⟩)⟩
    change _ = x.F.energy.P (cellEvent c M j)
    rw [cellEvent_eq_Ico, ← hUnion, ← event_union x.F.energy measurableSet_Iio measurableSet_Ico hd]
    abel
  have hTrial : Tendsto (fun t => delayFreeConjugate x (E.P B * A.active) t v)
      (times out) (𝓝 (Z (A.active v))) := by
    have h := hUpper.sub hLower
    have hVal : x.F.energy.P (Iio e) (Q (A.active v)) - x.F.energy.P (Iio b) (Q (A.active v)) =
        Z (A.active v) := by
      rw [← sub_apply, hFreeDiff]
      exact DFunLike.congr_fun (coarseFreeRow_cell_absorbs x C j) (A.active v)
    change Tendsto _ (times out) (𝓝 (x.F.energy.P (Iio e) (Q (A.active v)) -
      x.F.energy.P (Iio b) (Q (A.active v)))) at h
    rw [hVal] at h
    refine h.congr fun t => ?_
    rw [delayFreeConjugate_apply, delayFreeConjugate_apply, delayFreeConjugate_apply, ← map_sub]
    have hT : F.row i * E.P U * A.active - F.row i * E.P L * A.active = E.P B * A.active := by
      rw [← sub_mul, ← mul_sub, hDiff, mul_assoc]
      exact hInside
    exact congrArg (x.F.free (-t)) (DFunLike.congr_fun hT (x.F.free t v))
  have hInactive : E.P B * (1 - A.active) = Z * (1 - A.active) := by
    rw [hOutside B hB]
    exact congrArg (fun T : Op x.H => T * (1 - A.active)) (charge_fittedCell_free x j)
  have hAfree (t : ℝ) : Commute A.active (x.F.free t) := by
    apply bounded_commutes_of_events x.F.energy _ _ (forwardBB c.hbar t)
    intro U hU
    rw [x.F.totalEnergy _ hU]
    exact active_commutes_charge x A (measurable_fst hU)
  have hZfree (t : ℝ) : Commute Z (x.F.free t) := by
    ext w : 1
    exact delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M j) t w
  have h := hTrial.add (tendsto_const_nhds (x := Z ((1 - A.active) v)))
  have hVal : Z (A.active v) + Z ((1 - A.active) v) = Z v := by
    rw [← map_add, sub_apply, one_apply_eq_self, add_sub_cancel]
  rw [hVal] at h
  refine h.congr fun t => ?_
  have hComm := (hZfree t).mul_left ((Commute.one_left (x.F.free t)).sub_left (hAfree t))
  have hz : delayFreeConjugate x (Z * (1 - A.active)) t v = Z ((1 - A.active) v) := by
    rw [delayFreeConjugate_apply]
    rw [show (Z * (1 - A.active)) (x.F.free t v) =
      x.F.free t ((Z * (1 - A.active)) v) from DFunLike.congr_fun hComm.eq v]
    simpa only [neg_neg, mul_apply_eq_comp] using delay_free_cancel x (-t) (Z ((1 - A.active) v))
  rw [← hz, ← hInactive, delayFreeConjugate_apply, delayFreeConjugate_apply, ← map_add,
    ← add_apply, ← mul_add, show A.active + (1 - A.active) = 1 by abel, mul_one]
  rfl

end QG.Scalar.Scattering
