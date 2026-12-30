import QG.Scalar.Fields.Flight.Columns.FlightFrameMoment

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

variable {l : ℝ} {p : Space3} {m n : ℕ} {u v : FourierLp} {B C : ℝ}

theorem FlightFrameMoment.zero :
    FlightFrameMoment l p m 0 0 := by
  refine (FlightFrameMoment.coe_iff (Lp.coeFn_zero ℂ 2 (volume : Measure Space3))).2 ?_
  simp only [Pi.zero_apply, smul_zero]
  exact ⟨MemLp.zero, (lpNorm_zero 2 volume).le⟩

theorem FlightFrameMoment.add (h : FlightFrameMoment l p m u B) (g : FlightFrameMoment l p m v C) :
    FlightFrameMoment l p m (u+v) (B+C) := by
  let U (k : Space3) := (flightFrameOffset l p k)^m • u k
  let V (k : Space3) := (flightFrameOffset l p k)^m • v k
  refine (FlightFrameMoment.coe_iff (Lp.coeFn_add u v)).2 ?_
  have he : (fun k => (flightFrameOffset l p k)^m • (⇑u + ⇑v) k) = U + V := by
    funext k
    change (flightFrameOffset l p k)^m • (u k + v k) = U k + V k
    exact smul_add _ _ _
  rw [he]
  exact ⟨h.1.add g.1, (lpNorm_add_le h.1 (g := V) (by norm_num)).trans (add_le_add h.2 g.2)⟩

theorem FlightFrameMoment.smul (h : FlightFrameMoment l p m u B) (a : ℂ) :
    FlightFrameMoment l p m (a • u) (‖a‖ * B) := by
  let U (k : Space3) := (flightFrameOffset l p k)^m • u k
  refine (FlightFrameMoment.coe_iff (Lp.coeFn_smul a u)).2 ?_
  have he : (fun k => (flightFrameOffset l p k)^m • (a • ⇑u) k) = a • U := by
    funext k
    change (flightFrameOffset l p k)^m • (a • u k) = a • ((flightFrameOffset l p k)^m • u k)
    exact smul_comm _ _ _
  rw [he]
  refine ⟨h.1.const_smul a, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg a)

theorem FlightFrameMoment.sum {ι : Type*} (s : Finset ι)
    {x : ι → FourierLp} {b : ι → ℝ} (h : ∀ i ∈ s, FlightFrameMoment l p m (x i) (b i)) :
    FlightFrameMoment l p m (∑ i ∈ s, x i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (FlightFrameMoment.zero (l := l) (p := p) (m := m))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem FlightFrameMoment.lower (h : FlightFrameMoment l p m u B) (hn : n ≤ m) :
    FlightFrameMoment l p n u B := by
  let U (k : Space3) := (flightFrameOffset l p k)^n • u k
  let V (k : Space3) := (flightFrameOffset l p k)^m • u k
  have hOffset : Continuous (flightFrameOffset l p) :=
    continuous_const.add ((continuous_id.sub (continuous_const (y := l^2 • p))).const_smul l⁻¹).norm
  have hU : AEStronglyMeasurable U volume :=
    ((hOffset.pow n).measurable.smul (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
  have hPoint (k : Space3) : ‖U k‖ ≤ ‖V k‖ := by
    have hw : 1 ≤ flightFrameOffset l p k := le_add_of_nonneg_right (norm_nonneg _)
    have hw₀ := zero_le_one.trans hw
    change ‖(flightFrameOffset l p k)^n • u k‖ ≤ ‖(flightFrameOffset l p k)^m • u k‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hw₀ _),
      Real.norm_of_nonneg (pow_nonneg hw₀ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw hn) (norm_nonneg _)
  refine ⟨h.1.mono hU (.of_forall hPoint), (lpNorm_mono_real h.1.norm hPoint).trans ?_⟩
  rw [lpNorm_norm h.1.aestronglyMeasurable]
  exact h.2

theorem FlightFrameMoment.norm (h : FlightFrameMoment l p m u B) :
    ‖u‖ ≤ B := by
  have h₀ := (h.lower (Nat.zero_le m)).2
  change lpNorm (fun k => (flightFrameOffset l p k)^0 • u k) 2 volume ≤ B at h₀
  exact (by simpa only [pow_zero, one_smul] using h₀ : lpNorm (⇑u) 2 volume ≤ B)

theorem flight_frame_moment_zero_iff :
    FlightFrameMoment l p 0 u B ↔ ‖u‖ ≤ B := by
  refine ⟨fun h => h.norm, fun h => ?_⟩
  simp only [FlightFrameMoment, pow_zero, one_smul]
  exact ⟨Lp.memLp u, h⟩

end QG.Scalar.Fields
