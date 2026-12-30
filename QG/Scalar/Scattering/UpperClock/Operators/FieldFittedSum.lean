import QG.Scalar.Scattering.Transport.FieldFittedTarget
import QG.Scalar.Scattering.Transport.FieldCellPartition
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssembly
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Assemble the fitted field action from the active class actions. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay LogMass UpperClock QG.Scalar.Integration

open private fieldEnergy_family_norm_le from QG.Scalar.Scattering.LowerClock.FieldFamilyCut
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private fittedProjection_wave_region from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupportCells
open private unitary_fixed_complement from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupport
open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private event_mul_zero from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
open private upperCountClass_wave from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssemblyClasses
open private smallLegCount countClass countProjection projection_mul fitted_cell_projection
  fitted_reduces_class fitted_reduces_cell class_reduces_freeCell from QG.Scalar.Integration.SlowRows.RegisteredUpperFit

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {ϑ : Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ}

private theorem fittedSum_fixed_right {H : Hilbert} (U : Unitary H H) {P : Op H}
    (hP : IsSelfAdjoint P) (h : unitaryOp U * P = P) : P * unitaryOp U = P := by
  have hInv : unitaryOp U.symm * P = P := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : U (P v) = P v := DFunLike.congr_fun h v
    change U.symm (P v) = P v
    exact (congrArg U.symm hv.symm).trans (U.symm_apply_apply _)
  simpa only [star_mul, hP.star_eq, show star (unitaryOp U.symm) = unitaryOp U from U.symm.adjoint_eq_symm]
    using congrArg star hInv

private theorem fittedSum_cell_zero {D : ℝ} {v : x.H.E} (hv : boundedEnergy x D v)
    (j : ℕ) (hj : D < c.mass * M.edge j) : cellProjection x M j v = 0 := by
  have hd : Disjoint (cellEvent c M j) (Iic D) := by
    rw [cellEvent_eq_Ico]
    exact disjoint_left.mpr fun _ he hE => hj.not_ge (he.1.trans hE)
  have h := event_mul_zero x.F.energy (cellEvent_measurable c M j) measurableSet_Iic hd
  have he := DFunLike.congr_fun h v
  change cellProjection x M j (x.F.energy.P (Iic D) v) = 0 at he
  rwa [hv] at he

private theorem fittedSum_count_zero {k n : ℕ} (hkn : k < n) (j : ℕ)
    (e : FieldEnergy c k) (v : x.H.E) (t : ℝ) :
    upperCountClass x V.blocks j (some n) (e.family x v t) = 0 := by
  let u := e.family x v t
  apply wave_extensionality x.F
  intro l
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hZero : x.F.wave l 0 =ᵐ[volume] 0 := Fields.wave_zero S l
  by_cases hl : l = k
  · subst l
    filter_upwards [upperCountClass_wave x V.blocks j (some n) k u, hZero] with q hq hz
    have hle : smallLegCount c (V.blocks.d j) q ≤ k :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin k))
    have hn : q ∉ countClass c (V.blocks.d j) (some n) k :=
      fun he => hkn.not_ge (he.2 ▸ hle)
    change x.F.wave k 0 q = (0 : Spins k → ℂ) at hz
    rw [hq, hz, ite_eq_right hn]
  · filter_upwards [upperCountClass_wave x V.blocks j (some n) l u, hZero, e.other x v t hl]
      with q hq hz hu
    change x.F.wave l 0 q = (0 : Spins l → ℂ) at hz
    change x.F.wave l u q = 0 at hu
    rw [hq, hz, hu, ite_self]

theorem fieldFittedProjection (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (fittedProjection d V A) := by
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun q => if q ∈ fittedRegion d V A n then 1 else 0, fun v => ?_⟩
  filter_upwards [fittedProjection_wave_region d V A n v] with q hq
  rw [hq]
  split <;> simp

theorem fieldUpperCountClass (x : Realized c) (C : CellReserve.Blocks M) (j : ℕ)
    (m : Option ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (upperCountClass x C j m) := by
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun q => if q ∈ countClass c (C.d j) m n then 1 else 0, fun v => ?_⟩
  filter_upwards [upperCountClass_wave x C j m n v] with q hq
  rw [hq]
  split <;> simp

/-- Exact active fitted class actions assemble by finite cell and count sums
on each energy-truncated phase family. -/
theorem fieldFittedSum (F : UpperClock.Fit d V) (h : FittedClassMatch F)
    (hX : F.X = fittedProjection d V F.region) (out : Bool)
    (hcell : ∀ j m, V.blocks.active j → m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ)) →
      FieldAction out (fieldFamilies x) (fieldFittedTarget V)
        (unitaryOp F.map * (F.X * upperCountClass x V.blocks j m * fittedCell F.flat M j))) :
    FieldAction out (fieldFamilies x) (fieldFittedTarget V) (unitaryOp F.map) := by
  let U := unitaryOp F.map
  let Q := upperCountClass x V.blocks
  let G := cellProjection x M
  let P := fittedCell F.flat M
  let S (j : ℕ) (m : Option ℕ) := F.X * Q j m * P j
  let Z (j : ℕ) (m : Option ℕ) := F.X * Q j m * G j
  let A (j : ℕ) (m : Option ℕ) := U * S j m - Z j m
  have hComm (j : ℕ) (m : Option ℕ) : Commute (Q j m) (P j) := h.count j m
  have hTransport (j : ℕ) (m : Option ℕ) : U * S j m = Z j m * U := h.transport j m
  have hS (j : ℕ) (m : Option ℕ) : CellFrame.IsProjection (S j m) :=
    projection_mul (projection_mul F.projection (countProjection x V.blocks j m) (fitted_reduces_class F j m))
      (fitted_cell_projection F.flat j) ((fitted_reduces_cell F j).mul_left (hComm j m))
  have hDiagX : FieldAction out (fieldFamilies x) (fieldFamilies x) F.X := by
    rw [hX]
    exact fieldFittedProjection d V F.region out
  have hDiagZ (j : ℕ) (m : Option ℕ) : FieldAction out (fieldFamilies x) (fieldFamilies x) (Z j m) :=
    (hDiagX.mul (fieldUpperCountClass x V.blocks j m out)).mul (fieldFamilies_energy x (cellEvent_measurable c M j) out)
  have hZeroAction : FieldAction out (fieldFamilies x) (fieldFittedTarget V) (0 : Op x.H) :=
    fun _ _ => (fieldClose out (fieldFittedTarget V)).zero_mem
  have hActionA (j : ℕ) (m : Option ℕ) : FieldAction out (fieldFamilies x) (fieldFittedTarget V) (A j m) := by
    by_cases hj : V.blocks.active j
    · by_cases hm : m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ))
      · exact (hcell j m hj hm).sub (fun u hu => fieldFamilies_to_fitted V (hDiagZ j m u hu))
      · have hzero : A j m = 0 := by
          have hQ : Q j m = 0 := upperCountClass_eq_zero_of_not_valid x V.blocks j m hm
          simp only [A, S, Z, hQ, mul_zero, zero_mul, sub_zero]
        exact hzero ▸ hZeroAction
    · have hFixed : U * S j m = S j m := h.inactive j m hj
      have hFixed' : S j m * U = S j m := fittedSum_fixed_right F.map (hS j m).1 hFixed
      have hSZ : S j m = Z j m := by
        apply ContinuousLinearMap.ext
        intro v
        have hv : (S j m * U) (F.map.symm v) = (Z j m * U) (F.map.symm v) :=
          DFunLike.congr_fun (hFixed'.trans (hFixed.symm.trans (hTransport j m))) _
        change S j m (F.map (F.map.symm v)) = Z j m (F.map (F.map.symm v)) at hv
        simpa only [F.map.apply_symm_apply] using hv
      have hzero : A j m = 0 := by
        change U * S j m - Z j m = 0
        rw [hFixed, hSZ, sub_self]
      exact hzero ▸ hZeroAction
  have hDiff (v : x.H.E) : F.X (U v - v) = U v - v := by
    have hv := unitary_fixed_complement F.map F.projection.1
      (fun w => by simpa only [sub_apply, one_apply_eq_self] using F.support w) v
    have hz : (1 - F.X) (U v - v) = 0 := by
      change (1 - F.X) (F.map v - v) = 0
      rw [map_sub, hv, sub_self]
    exact (sub_eq_zero.mp (show (U v - v) - F.X (U v - v) = 0 from hz)).symm
  have hOnBounded {k : ℕ} (e : FieldEnergy c k) (v : x.H.E) {D : ℝ}
      (hD : 0 ≤ D) (hv : boundedEnergy x D v) :
      (fun t => U (e.family x v t)) ∈ fieldClose out (fieldFittedTarget V) := by
    obtain ⟨C, _, hC⟩ := h.energy
    let D' := max D (C * (1 + D))
    obtain ⟨N, hN⟩ := ((tendsto_atTop.mp M.unbounded) (D' / c.mass + 1)).exists
    let s : Finset (Option ℕ) := insert none ((Finset.range (k+1)).image some)
    let u := e.family x v
    let w (t : ℝ) := U (u t) - u t
    have hEnergy (t : ℝ) : boundedEnergy x D' (w t) := by
      have hu : boundedEnergy x D (u t) := by
        change x.F.energy.P (Iic D) (e.family x v t) = e.family x v t
        rw [← e.energy x measurableSet_Iic, hv]
      have hw : boundedEnergy x D' (U (u t)) :=
        boundedEnergy_mono (le_max_right _ _) (hC D hD (u t) hu).1
      have hu' : boundedEnergy x D' (u t) := boundedEnergy_mono (le_max_left _ _) hu
      change x.F.energy.P (Iic D') (U (u t) - u t) = U (u t) - u t
      rw [map_sub, hw, hu']
    have hCells (j : ℕ) (hj : j ∉ Finset.range N) (t : ℝ) : (F.X * G j) (w t) = 0 := by
      have hNj : N ≤ j := Nat.le_of_not_gt (fun hj' => hj (Finset.mem_range.mpr hj'))
      have he : D' / c.mass < M.edge j :=
        (lt_add_one _).trans_le (hN.trans (M.ordered.monotone hNj))
      have hr : D' < c.mass * M.edge j := by
        simpa only [mul_comm c.mass] using (div_lt_iff₀ (upperMass_pos c)).mp he
      change F.X (G j (w t)) = 0
      rw [fittedSum_cell_zero (hEnergy t) j hr, map_zero]
    have hTerm (j : ℕ) (m : Option ℕ) (t : ℝ) : Z j m (w t) = A j m (u t) := by
      change Z j m (U (u t) - u t) = (U * S j m - Z j m) (u t)
      rw [map_sub, sub_apply, hTransport]
      rfl
    have hCounts (j : ℕ) (m : Option ℕ) (hm : m ∉ s) (t : ℝ) : Z j m (w t) = 0 := by
      rw [hTerm]
      cases m with
      | none => exact (hm (Finset.mem_insert_self _ _)).elim
      | some n =>
        have hkn : k < n := by
          by_contra! hn
          exact hm (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
        have hq : Q j (some n) (u t) = 0 := fittedSum_count_zero (V := V) hkn j e v t
        have hp : Q j (some n) (P j (u t)) = P j (Q j (some n) (u t)) :=
          DFunLike.congr_fun (hComm j (some n)).eq (u t)
        have hg : Q j (some n) (G j (u t)) = G j (Q j (some n) (u t)) :=
          DFunLike.congr_fun (class_reduces_freeCell x V.blocks j (some n)).eq (u t)
        change U (F.X (Q j (some n) (P j (u t)))) - F.X (Q j (some n) (G j (u t))) = 0
        simp only [hp, hg, hq, map_zero, sub_self]
    have hSum (t : ℝ) : w t = ∑ j ∈ Finset.range N, ∑ m ∈ s, A j m (u t) := by
      have hRows : HasSum (fun j => (F.X * G j) (w t)) (w t) := by
        have hs : HasSum (fun j => (F.X * G j) (w t)) (F.X (w t)) := by
          simpa only [hX, G] using fittedProjection_freeCell_hasSum d V F.region (w t)
        have hFixed : F.X (w t) = w t := hDiff (u t)
        rwa [hFixed] at hs
      have hRow (j : ℕ) : (F.X * G j) (w t) = ∑ m ∈ s, A j m (u t) := by
        have hs : HasSum (fun m => Z j m (w t)) ((F.X * G j) (w t)) :=
          (upperCountClass_hasSum x V.blocks j (G j (w t))).mapL F.X
        have hEq := hs.unique (hasSum_sum_of_ne_finset_zero (s := s) (fun m hm => hCounts j m hm t))
        simpa only [hTerm] using hEq
      simpa only [hRow] using hRows.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range N)
        (fun j hj => hCells j hj t))
    have hMembership : (fun t => w t) ∈ fieldClose out (fieldFittedTarget V) := by
      have he : (fun t => w t) = ∑ j ∈ Finset.range N, ∑ m ∈ s, fun t => A j m (u t) := by
        funext t
        simpa only [Finset.sum_apply] using hSum t
      rw [he]
      exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun m _ => hActionA j m u (e.mem x v)
    have hu : u ∈ fieldClose out (fieldFittedTarget V) := fieldClose_base out (FieldFitted.split (e.mem x v))
    have he : (fun t => U (u t)) = u + w := by
      funext t
      change U (u t) = u t + (U (u t) - u t)
      abel
    rw [he]
    exact (fieldClose out (fieldFittedTarget V)).add_mem hu hMembership
  apply FieldAction.families
  intro k e v
  apply fieldClose_approx
  intro ε hε
  have hlim := spectrum_Iic_tendsto x.F.energy v
  obtain ⟨D, hD⟩ := ((Metric.tendsto_nhds.mp hlim) ε hε).exists
  let z := x.F.energy.P (Iic (D : ℝ)) v
  have hz : boundedEnergy x D z := by
    change (x.F.energy.P (Iic (D : ℝ)) * x.F.energy.P (Iic (D : ℝ))) v = _
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  refine ⟨_, hOnBounded e z (Nat.cast_nonneg D) hz, Eventually.of_forall fun t => ?_⟩
  change ‖U (e.family x v t) - U (e.family x z t)‖ ≤ ε
  rw [← map_sub, show e.family x v t - e.family x z t = e.family x (v - z) t from
    (map_sub (fieldSectorPhase x e.measurable t) v z).symm]
  change ‖F.map (e.family x (v - z) t)‖ ≤ ε
  rw [F.map.norm_map]
  exact (fieldEnergy_family_norm_le x e (v - z) t).trans (by
    simpa only [dist_eq_norm, norm_sub_rev] using hD.le)

end QG.Scalar.Scattering
