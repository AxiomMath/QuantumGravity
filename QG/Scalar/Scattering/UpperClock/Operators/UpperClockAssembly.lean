import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionFlow
import QG.Scalar.Scattering.Delay.DelaySectorLimit

/-! Assembly of the physical upper clock on its signed collision realization. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Classical

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay LogMass RadialGroup QG.Scalar.Scattering

open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private emptyEnergyProjection from QG.Scalar.Scattering.UpperClock.Operators.UpperCellAssembly

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ}

private theorem energyBelow_wave (x : Realized c) (b : ℝ) (n : ℕ) (v : x.H.E) :
    x.F.wave n (x.F.energy.P (Iio (c.mass * b)) v) =ᵐ[volume]
      fun k => if energy c k < b then x.F.wave n v k else 0 := by
  let E := Iio (c.mass * b)
  have hE : MeasurableSet E := measurableSet_Iio
  change x.F.wave n (x.F.energy.P E v) =ᵐ[volume] _
  rw [x.F.totalEnergy E hE]
  filter_upwards [x.F.particles (Prod.fst ⁻¹' E) (measurable_fst hE) n v] with k hk
  have he : freeTotal c.hbar k ∈ Prod.fst ⁻¹' E ↔ energy c k < b := by
    change (freeTotal c.hbar k).1 < c.mass * b ↔ (freeTotal c.hbar k).1 / c.mass < b
    rw [div_lt_iff₀ (upperMass_pos c), mul_comm b]
  simpa only [he] using hk

private theorem reserveStart_ge_threshold (C : CellReserve.Blocks M) : M.B ≤ C.Eres := by
  obtain ⟨j, hj⟩ := C.reserveBoundary
  rw [show C.Eres = M.edge j from hj.symm, ← M.first]
  exact M.ordered.monotone (Nat.zero_le j)

private theorem activeSet_energy (R : Fit d V) {n : ℕ} {k : Shell n}
    (hk : k ∈ CellRegion.activeSet c d.windows R.region.profiles V.blocks.a
      R.region.carrierStart V.blocks.trialPower n) : M.B ≤ energy c k := by
  obtain ⟨i, hi, hdyad⟩ := hk
  have hweak : V.blocks.a / 2 ≤ energy c k / (2 : ℝ)^i := hdyad.2.2.2.1.1
  have hscale : (2 : ℝ)^V.blocks.trialPower ≤ (2 : ℝ)^i :=
    pow_le_pow_right₀ (by norm_num) hi
  have ha := V.blocks.a_pos
  have hl := mul_le_mul_of_nonneg_left hscale (show 0 ≤ V.blocks.a / 2 by positivity)
  have hE := (le_div_iff₀ (show 0 < (2 : ℝ)^i by positivity)).mp hweak
  apply (reserveStart_ge_threshold V.blocks).trans
  change V.blocks.a * (2 : ℝ)^V.blocks.trialPower / 4 ≤ energy c k
  calc
    _ ≤ V.blocks.a / 2 * (2 : ℝ)^V.blocks.trialPower := by
      nlinarith [mul_nonneg ha.le (show 0 ≤ (2 : ℝ)^V.blocks.trialPower by positivity)]
    _ ≤ _ := hl.trans hE

/-- The fitted particle identification is exactly the identity below the
first mesh edge. Both the free reserve and the active dyads lie above it. -/
theorem Fit.fixes_below (R : Fit d V) (v : x.H.E) :
    R.map (x.F.energy.P (Iio (c.mass * M.B)) v) = x.F.energy.P (Iio (c.mass * M.B)) v := by
  let u := x.F.energy.P (Iio (c.mass * M.B)) v
  have hu : R.X u = 0 := by
    apply wave_extensionality x.F
    intro n
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    have h0 : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
      simpa [S] using S.wave_smul n 0 v
    have huw : x.F.wave n u =ᵐ[volume] fun k =>
        if energy c k < M.B then x.F.wave n v k else 0 := energyBelow_wave x M.B n v
    filter_upwards [R.union n u, R.region.wave n u, huw, h0] with k hX hA hw hz
    rw [hX, hA, hw, hz]
    by_cases hb : energy c k < M.B
    · have hr : ¬freeReserve c V.blocks k := by
        rintro ⟨j, _, hj, _⟩
        have he : M.B ≤ M.edge j := M.first ▸ M.ordered.monotone (Nat.zero_le j)
        exact hb.not_ge (he.trans hj.1)
      have ha : k ∉ CellRegion.activeSet c d.windows R.region.profiles V.blocks.a
          R.region.carrierStart V.blocks.trialPower n := fun h => hb.not_ge (activeSet_energy R h)
      simp only [hr, ha, ite_false, Pi.zero_apply]
    · simp only [hb, ite_false, ite_self, Pi.zero_apply]
  simpa only [hu, sub_zero] using R.support u

private theorem high_mul_below (x : Realized c) {b t : ℝ} (hbt : b ≤ t) :
    CellFrame.upperCut x t * x.F.energy.P (Iio (c.mass * b)) = 0 := by
  unfold CellFrame.upperCut
  have hm : MeasurableSet {e : ℝ | t ≤ e / c.mass} :=
    measurableSet_le measurable_const (measurable_id.div_const c.mass)
  have hi : {e : ℝ | t ≤ e / c.mass} ∩ Iio (c.mass * b) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro e ⟨he, hl⟩
    have hE := (le_div_iff₀ (upperMass_pos c)).mp he
    have hb := mul_le_mul_of_nonneg_right hbt (upperMass_pos c).le
    change e < c.mass * b at hl
    exact (not_le_of_gt (by simpa only [mul_comm c.mass] using hl)) (hb.trans hE)
  rw [← x.F.energy.inter _ _ hm measurableSet_Iio, hi, emptyEnergyProjection x]

/-- The frame exchange leaves the lower interval fixed. The conjugate
source range has the same physical high-energy support as the source. -/
theorem frame_swap_fixes_below {X : Op x.H} (F : CellFrame.Data x M X) (v : x.H.E) :
    F.swap (x.F.energy.P (Iio (c.mass * M.B)) v) = x.F.energy.P (Iio (c.mass * M.B)) v := by
  let Q := x.F.energy.P (Iio (c.mass * M.B))
  let U := CellFrame.upperCut x F.high
  have hU : U.adjoint = U :=
    (x.F.energy.symm _ (measurableSet_le measurable_const (measurable_id.div_const c.mass))).adjoint_eq
  have hQa : F.Qa * U = F.Qa := by
    have he := congrArg star F.sourceHigh
    rwa [star_mul, F.sourceProjection.1.star_eq, ContinuousLinearMap.star_eq_adjoint, hU] at he
  have hzero : U * Q = 0 := high_mul_below x F.highAboveThreshold.le
  have hQaQ : F.Qa * Q = 0 := by rw [← hQa, mul_assoc, hzero, mul_zero]
  have hcomm : Commute F.injection.map U := by
    let E : Set ℝ := {e | F.high ≤ e / c.mass}
    have hE : MeasurableSet E := measurableSet_le measurable_const (measurable_id.div_const c.mass)
    change Commute F.injection.map (x.F.energy.P E)
    rw [x.F.totalEnergy E hE]
    exact F.injection.charge _ (measurable_fst hE)
  have hcomm' : Commute F.injection.map.adjoint U := by
    have he := congrArg star hcomm.eq.symm
    rwa [star_mul, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, hU] at he
  have hPaU : F.Pa * U = F.Pa := by
    simp only [F.activeRange, mul_assoc, hcomm'.eq, ← mul_assoc F.Qa U, hQa]
  have hPaQ : F.Pa * Q = 0 := by rw [← hPaU, mul_assoc, hzero, mul_zero]
  have he := DFunLike.congr_fun F.exchange (Q v)
  change F.swap (Q v) = _ at he
  simpa only [add_apply, sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    show F.Qa (Q v) = 0 from DFunLike.congr_fun hQaQ v,
    show F.Pa (Q v) = 0 from DFunLike.congr_fun hPaQ v, map_zero, zero_add, sub_zero] using he

/-- Use the prescribed occupation-dependent widths and the constructed
closed signed insertion. The fit, frame and the protected-space estimates
are supplied at the original common mesh. -/
def upperFullData {p : Packets x} {A : CollisionData} (h : FullCollisionCoreBounds p A)
    {d : Design c M} {V : CellReserve.Data h.fullSignedRealization M ϑ}
    (R : Fit d V) (F : CellFrame.Data h.fullSignedRealization M R.X)
    (hc : CompressionCount d V F)
    (hP : ∀ j, CellFrame.IsProjection (protectedSpace V F j))
    (hdelay : ∀ j, let L := LI h.fullSignedRealization d j
      0 ≤ L ∧ L ≤ 1 ∧ L * protectedSpace V F j = 0)
    (hdecay : ∀ j, CellFrame.decaysOnFree h.fullSignedRealization (protectedSpace V F j)) :
    Data d V := by
  let z := h.fullSignedRealization
  let T := occupationRadialCarrier z ϑ (fun n => some (d.d n)) (fun n => by
    exact ⟨(d.d_bounds n).1, (d.d_bounds n).2.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg n)))⟩)
  refine {
    fit := R
    frame := F
    total := T
    insert := upperFullFlow h F hc T
    compression := upperFullFlow_entries h F hc T
    fixed := fun j => upperFullGroup_fixes_protected h F hc T j (hP j).2 1
    cells := ?_
    below := fun v => ⟨upperFullGroup_fixes_below h F hc T 1 v,
      frame_swap_fixes_below F v, R.fixes_below v⟩
    delay := ?_ }
  · intro j
    obtain ⟨hL, h1, hLP⟩ := hdelay j
    refine ⟨hP j, hL, h1, hLP, hc j, hdecay j, fun out v => ?_⟩
    exact (delayLI_free_tendsto z d j v).mono_left
      (by cases out; exacts [atBot_le_cocompact, atTop_le_cocompact])
  · intro j
    apply ContinuousLinearMap.ext
    intro v
    exact (upperFullGroup_on_cell h F hc T j 1 v).trans (upperFullGroup_projection h F hc T j 1 v).symm

end QG.Canonical.UpperClock
