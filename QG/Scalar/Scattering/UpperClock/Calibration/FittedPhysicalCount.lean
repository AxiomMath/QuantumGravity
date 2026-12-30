import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCountPrice
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupport
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssemblyClasses
import QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! A finite occupation bound on both directions of the installed fit at
a bounded physical free energy, using the frozen small-leg classes. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical Topology

namespace QG.Scalar.Scattering

open RadialDelay UpperClock CellRegion
open QG.Scalar.Binding (FixedRowHilbertSum)
open QG.Scalar.Integration (upperCountClass free_fittedCell_eq)
open private smallLegCount countClass countProjection fitted_projection_eq fitted_reduces_class
  class_reduces_freeCell from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private upperCountClass_wave from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssemblyClasses
open private occupation_supported_by_energy_and_smallLegClass from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCountPrice
open private coarseFreeCell_bounds spectralEvent_mul_subset unitary_fixed_complement
  from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupport
open private event_mul_zero from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private shellSetProjection_commutes_number from QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ}

private theorem fittedClass_kills_lowCounts (C : CellReserve.Blocks M) (j : ℕ)
    {n m : ℕ} (hnm : n < m) {v : x.H.E} (hv : finiteCount x n v) :
    upperCountClass x C j (some m) v = 0 := by
  apply wave_extensionality x.F
  intro r
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  by_cases hr : r ≤ n
  · filter_upwards [upperCountClass_wave x C j (some m) r v, Fields.wave_zero S r] with k hk hz
    have hlen : smallLegCount c (C.d j) k ≤ r :=
      (Finset.card_filter_le _ _).trans (Finset.card_fin _).le
    have hout : k ∉ countClass c (C.d j) (some m) r :=
      fun h => (not_le_of_gt hnm) (h.2 ▸ hlen.trans hr)
    change x.F.wave r 0 k = 0 at hz
    exact hk.trans ((ite_eq_right hout).trans hz.symm)
  · filter_upwards [upperCountClass_wave x C j (some m) r v, Fields.wave_zero S r,
      (finiteCount_iff n v).mp hv r (lt_of_not_ge hr)] with k hk hz hvz
    change x.F.wave r 0 k = 0 at hz
    change x.F.wave r v k = 0 at hvz
    simpa only [hvz, ite_self, hz] using hk

private theorem fittedClass_countBound (C : CellReserve.Blocks M) (j : ℕ) (m : Option ℕ) (n : ℕ)
    (hm : ∀ k, m = some k → k ≤ n) (v : x.H.E)
    (hClass : upperCountClass x C j m v = v)
    (hEnergy : boundedEnergy x (c.mass * (2 * C.d j)) v) :
    finiteCount x (n + ⌊(C.d j)^8 + 2 * (C.d j)^5⌋₊) v := by
  let b := C.d j
  have hb : 0 < b := zpow_pos (by norm_num) _
  let I : Set ℕ := match m with
    | none => {k | (k : ℝ) ≤ b^8}
    | some l => {k | b^8 < (l : ℝ) ∧ k = l}
  have hQ : upperCountClass x C j m =
      shellLegCountProjection x (trialSmallLegRegion_measurable c b) I := by
    unfold upperCountClass shellLegCountProjection
    congr 1
    cases m <;> rfl
  have hI (k : ℕ) (hk : k ∈ I) : (k : ℝ) ≤ (n : ℝ) + b^8 := by
    cases m with
    | none => exact le_trans hk (le_add_of_nonneg_left (Nat.cast_nonneg n))
    | some l =>
      have hl : b^8 < (l : ℝ) ∧ k = l := hk
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hl.2 ▸ hm l rfl)
      exact hkn.trans (le_add_of_nonneg_right (pow_nonneg hb.le _))
  rw [hQ] at hClass
  have hBound := occupation_supported_by_energy_and_smallLegClass x hb (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : 0 ≤ (n : ℝ) + b^8) I hI v hEnergy hClass
  rw [add_assoc, add_comm (n : ℝ), Nat.floor_add_natCast (by positivity), add_comm] at hBound
  exact hBound

private theorem fittedPiece_countBound (F : Fit d V) (j : ℕ) (m : Option ℕ) (n : ℕ)
    (hm : ∀ k, m = some k → k ≤ n) (P : Op x.H) (hXP : Commute F.X P)
    (hQP : Commute (upperCountClass x V.blocks j m) P)
    (hP : x.F.energy.P (Iic (c.mass * (2 * V.blocks.d j))) * P = P) (v : x.H.E) :
    finiteCount x (n + ⌊(V.blocks.d j)^8 + 2 * (V.blocks.d j)^5⌋₊)
      ((F.X * upperCountClass x V.blocks j m * P) v) := by
  let Q := upperCountClass x V.blocks j m
  let Y := F.X * Q * P
  have hXQ := fitted_reduces_class F j m
  have hQ : Q * Y = Y := by
    change Q * (F.X * Q * P) = F.X * Q * P
    rw [← mul_assoc, ← mul_assoc, ← hXQ.eq, mul_assoc F.X, (countProjection x V.blocks j m).2]
  have hY : Y = P * (F.X * Q) := (hXP.mul_left hQP).eq
  have hEY : x.F.energy.P (Iic (c.mass * (2 * V.blocks.d j))) * Y = Y := by
    rw [hY, ← mul_assoc, hP]
  exact fittedClass_countBound V.blocks j m n hm (Y v)
    (DFunLike.congr_fun hQ v) (DFunLike.congr_fun hEY v)

private theorem fittedCount_hasSum_fixed {ι : Type*} (P : Op x.H)
    {f : ι → x.H.E} {v : x.H.E} (hSum : HasSum f v) (h : ∀ i, P (f i) = f i) :
    P v = v :=
  ((hSum.mapL P).congr_fun fun i => (h i).symm).unique hSum

set_option maxHeartbeats 1400000 in
/-- At bounded physical free energy the installed fit and its inverse lose
at most an eighth-power allowance in the total occupation. The constant
is independent of the input vector, its energy cutoff, and its count cutoff. -/
theorem fittedUnitary_finiteCount
    (F : Fit d V) (rows : FixedRowHilbertSum x.H)
    (hUpper : ∀ i, x.F.energy.P (Iio (2 * trialPhysicalCoarseEdge c V.blocks i)) * rows.row i = rows.row i)
    (hRow : ∀ j, rows.row (V.blocks.block j) * (fittedCell F.flat M j * F.region.active) =
      fittedCell F.flat M j * F.region.active)
    (hCount : ∀ j m, Commute (upperCountClass x V.blocks j m) (fittedCell F.flat M j))
    (hTransport : ∀ j m, unitaryOp F.map * (F.X * upperCountClass x V.blocks j m * fittedCell F.flat M j) =
      (F.X * upperCountClass x V.blocks j m * cellProjection x M j) * unitaryOp F.map)
    (hEnergy : ∃ C ≥ (1 : ℝ), ∀ D ≥ (0 : ℝ), ∀ v, boundedEnergy x D v →
      boundedEnergy x (C * (1 + D)) (F.map v) ∧ boundedEnergy x (C * (1 + D)) (F.map.symm v)) :
    ∃ K ≥ (0 : ℝ), ∀ (n : ℕ) (D : ℝ), 0 ≤ D → ∀ v, finiteCount x n v → boundedEnergy x D v →
      finiteCount x (n + ⌊K * (1 + D)^8⌋₊) (F.map v) ∧
      finiteCount x (n + ⌊K * (1 + D)^8⌋₊) (F.map.symm v) := by
  obtain ⟨C, hC, hEnergy⟩ := hEnergy
  let b₀ := CellReserve.coarseEdge V.blocks.firstPower 0
  let L := max 1 (max b₀ (8 * C / c.mass))
  let K := 3 * L^8
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : 0 ≤ L := by linarith
  refine ⟨K, by positivity, ?_⟩
  intro n D hD v hv he
  let E := C * (1 + D)
  let r := L * (1 + D)
  let N := x.F.number.P (Iic ((n + ⌊K * (1 + D)^8⌋₊ : ℕ) : ℝ))
  let X := F.X
  let U := F.map
  let Q := upperCountClass x V.blocks
  let T := fittedCell F.flat M
  let G := cellProjection x M
  let Y j := x.F.energy.P (Iic (c.mass * (2 * V.blocks.d j)))
  let S j m := X * Q j m * T j
  let Z j m := X * Q j m * G j
  have hMass := upperMass_pos c
  have hD₁ : 1 ≤ 1 + D := by linarith
  have hE : D ≤ E := calc
    D ≤ 1 + D := by linarith
    _ ≤ C * (1 + D) := le_mul_of_one_le_left (by positivity) hC
  have hFreeHi (w : x.H.E) (hw : boundedEnergy x E w) (j : ℕ) (hj : r < V.blocks.d j) :
      G j w = 0 := by
    have hDisj : Disjoint (cellEvent c M j) (Iic E) := by
      rw [Set.disjoint_left]
      intro e hcell hcut
      have hBound : V.blocks.d j ≤ r := by
        cases hb : V.blocks.block j with
        | zero =>
          change CellReserve.coarseEdge V.blocks.firstPower (V.blocks.block j) ≤ r
          rw [hb]
          have h₀ : b₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
          exact h₀.trans (le_mul_of_one_le_right hL₀ hD₁)
        | succ k =>
          have hk : trialPhysicalCoarseEdge c V.blocks k ≤ e :=
            (coarseFreeCell_bounds V.blocks j hcell).2 k (by omega)
          have hEdge : V.blocks.d j ≤ 8 * E / c.mass := by
            apply (le_div_iff₀ hMass).mpr
            have hd : c.mass * V.blocks.d j = trialPhysicalCoarseEdge c V.blocks (V.blocks.block j) := rfl
            rw [mul_comm, hd, hb, trialPhysicalCoarseEdge_succ]
            linarith [hk, (show e ≤ E from hcut)]
          have hCoef : 8 * C / c.mass ≤ L := (le_max_right _ _).trans (le_max_right _ _)
          exact hEdge.trans (calc
            _ = (8 * C / c.mass) * (1 + D) := by dsimp only [E]; ring
            _ ≤ r := mul_le_mul_of_nonneg_right hCoef (by positivity))
      exact hj.not_ge hBound
    have hz := event_mul_zero x.F.energy (cellEvent_measurable c M j) measurableSet_Iic hDisj
    change x.F.energy.P (Iic E) w = w at hw
    rw [← hw]
    exact DFunLike.congr_fun hz w
  have hFreeUpper (j : ℕ) : Y j * G j = G j := by
    apply spectralEvent_mul_subset x.F.energy measurableSet_Iic (cellEvent_measurable c M j)
    intro e he'
    have h := (coarseFreeCell_bounds V.blocks j he').1
    change e < c.mass * V.blocks.d j at h
    change e ≤ c.mass * (2 * V.blocks.d j)
    have hd : 0 < V.blocks.d j := zpow_pos (by norm_num) _
    linarith [mul_pos hMass hd]
  have hTrialUpper (j : ℕ) : Y j * T j = T j := by
    let A := F.region.active
    let P := x.F.energy.P (Iio (2 * trialPhysicalCoarseEdge c V.blocks (V.blocks.block j)))
    have hYP : Y j * P = P := by
      apply spectralEvent_mul_subset x.F.energy measurableSet_Iic measurableSet_Iio
      intro e he'
      change e < 2 * (c.mass * V.blocks.d j) at he'
      change e ≤ c.mass * (2 * V.blocks.d j)
      linarith
    have hYRow : Y j * rows.row (V.blocks.block j) = rows.row (V.blocks.block j) := by
      calc
        _ = Y j * (P * rows.row (V.blocks.block j)) := by rw [hUpper]
        _ = _ := by rw [← mul_assoc, hYP, hUpper]
    have hAct : Y j * (T j * A) = T j * A := by
      rw [← hRow j, ← mul_assoc, hYRow]
    have hOutside : T j * (1 - A) = G j * (1 - A) := by
      change _ = cellProjection x M j * (1 - A)
      rw [← free_fittedCell_eq x M j]
      exact F.outside _ (((measurable_fst.max measurable_snd.norm).div_const c.mass) measurableSet_Ico)
    have hSplit : T j * A + G j * (1 - A) = T j := by
      rw [← hOutside, ← mul_add, add_sub_cancel, mul_one]
    calc
      _ = Y j * (T j * A + G j * (1 - A)) := by rw [hSplit]
      _ = _ := by rw [mul_add, hAct, ← mul_assoc, hFreeUpper, hSplit]
  have hFwd (j : ℕ) (m : Option ℕ) (w : x.H.E) : U (S j m w) = Z j m (U w) :=
    DFunLike.congr_fun (hTransport j m) w
  have hInv (j : ℕ) (m : Option ℕ) (w : x.H.E) : U.symm (Z j m w) = S j m (U.symm w) := by
    have h := hFwd j m (U.symm w)
    rw [U.apply_symm_apply] at h
    rw [← h, U.symm_apply_apply]
  have hXG (j : ℕ) : Commute X (G j) := by
    rw [show X = fittedProjection d V F.region from fitted_projection_eq F]
    exact fittedProjection_commutes_energy d V F.region (cellEvent_measurable c M j)
  have hXT (j : ℕ) : Commute X (T j) :=
    F.reduces _ (((measurable_fst.max measurable_snd.norm).div_const c.mass) measurableSet_Ico)
  have hLoss (j : ℕ) (hj : V.blocks.d j ≤ r) :
      n + ⌊(V.blocks.d j)^8 + 2 * (V.blocks.d j)^5⌋₊ ≤ n + ⌊K * (1 + D)^8⌋₊ := by
    have hb : 0 ≤ V.blocks.d j := zpow_nonneg (by norm_num) _
    have hr : 1 ≤ r := hL.trans (le_mul_of_one_le_right hL₀ hD₁)
    apply Nat.add_le_add_left (Nat.floor_mono ?_) n
    calc
      _ ≤ r^8 + 2 * r^5 := add_le_add (pow_le_pow_left₀ hb hj _) (by gcongr)
      _ ≤ 3 * r^8 := by linarith [pow_le_pow_right₀ hr (by decide : 5 ≤ 8)]
      _ = _ := by dsimp only [r, K]; rw [mul_pow]; ring
  have hPieces (j : ℕ) (m : Option ℕ) :
      N (Z j m (U v)) = Z j m (U v) ∧ N (U.symm (Z j m v)) = U.symm (Z j m v) := by
    by_cases hj : V.blocks.d j ≤ r
    · by_cases hm : ∀ k, m = some k → k ≤ n
      · refine ⟨?_, ?_⟩
        · exact finiteCount_mono (hLoss j hj) (fittedPiece_countBound F j m n hm (G j)
            (hXG j) (class_reduces_freeCell x V.blocks j m) (hFreeUpper j) (U v))
        · rw [hInv]
          exact finiteCount_mono (hLoss j hj) (fittedPiece_countBound F j m n hm (T j)
            (hXT j) (hCount j m) (hTrialUpper j) (U.symm v))
      · push Not at hm
        obtain ⟨k, rfl, hk⟩ := hm
        have hQ0 : Q j (some k) v = 0 := fittedClass_kills_lowCounts V.blocks j hk hv
        have hS0 : S j (some k) v = 0 := by
          change (X * Q j (some k) * T j) v = 0
          rw [mul_assoc, (hCount j (some k)).eq]
          change X (T j (Q j (some k) v)) = 0
          rw [hQ0, map_zero, map_zero]
        have hZ0 : Z j (some k) v = 0 := by
          change (X * Q j (some k) * G j) v = 0
          rw [mul_assoc, (class_reduces_freeCell x V.blocks j (some k)).eq]
          change X (G j (Q j (some k) v)) = 0
          rw [hQ0, map_zero, map_zero]
        rw [← hFwd, hS0, hZ0]
        simp only [map_zero, and_self]
    · have hZ0 (w : x.H.E) (hw : boundedEnergy x E w) : Z j m w = 0 := by
        change X (Q j m (G j w)) = 0
        rw [hFreeHi w hw j (lt_of_not_ge hj), map_zero, map_zero]
      rw [hZ0 _ (hEnergy D hD v he).1, hZ0 _ (boundedEnergy_mono hE he)]
      simp only [map_zero, and_self]
  have hSum (j : ℕ) (w : x.H.E) : HasSum (fun m => Z j m w) ((X * G j) w) :=
    (upperCountClass_hasSum x V.blocks j (G j w)).mapL X
  have hCellSum (w : x.H.E) : HasSum (fun j => (X * G j) w) (X w) := by
    simpa only [X, fitted_projection_eq F] using fittedProjection_freeCell_hasSum d V F.region w
  have hForward : N (X (U v)) = X (U v) :=
    fittedCount_hasSum_fixed N (hCellSum (U v)) fun j =>
      fittedCount_hasSum_fixed N (hSum j (U v)) fun m => (hPieces j m).1
  have hBackward : N (U.symm (X v)) = U.symm (X v) :=
    fittedCount_hasSum_fixed N ((hCellSum v).mapL (unitaryOp U.symm)) fun j =>
      fittedCount_hasSum_fixed N ((hSum j v).mapL (unitaryOp U.symm)) fun m => (hPieces j m).2
  have hFix (w : x.H.E) : U ((1 - X) w) = (1 - X) w := by
    simpa only [sub_apply, one_apply_eq_self] using F.support w
  have hOff : (1 - X) (U v) = (1 - X) v :=
    unitary_fixed_complement U F.projection.1 hFix v
  have hOffInv : U.symm ((1 - X) v) = (1 - X) v :=
    (congrArg U.symm (hFix v).symm).trans (U.symm_apply_apply _)
  have hNX : Commute N X := by
    rw [show X = fittedProjection d V F.region from fitted_projection_eq F]
    exact (shellSetProjection_commutes_number x _ _ _ measurableSet_Iic).symm
  have hNv : N v = v := finiteCount_mono (by omega) hv
  have hOffN : N ((1 - X) v) = (1 - X) v := by
    have h := DFunLike.congr_fun hNX.eq v
    change N (X v) = X (N v) at h
    rw [sub_apply, one_apply_eq_self, map_sub, h, hNv]
  have hSplit (w : x.H.E) : X w + (1 - X) w = w := by
    rw [sub_apply, one_apply_eq_self]
    abel
  change N (U v) = U v ∧ N (U.symm v) = U.symm v
  constructor
  · rw [← hSplit (U v), map_add, hForward, hOff, hOffN]
  · have h := congrArg U.symm (hSplit v)
    rw [map_add, hOffInv] at h
    rw [← h, map_add, hBackward, hOffN]

end QG.Scalar.Scattering
