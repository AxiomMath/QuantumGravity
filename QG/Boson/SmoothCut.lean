import QG.Boson.GraphEstimates

/-! Smooth spaces for the two full graph scales. Every positive integer
order is propagated uniformly on bounded sets of the label seminorms. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Boson
open ScalarModel Removal
open QG.Spectral (powerZero powerDomainAnti graphUnique)

variable {c : Constants} {H : Hilbert} {S : Sectors H} {A : Spectrum H}
  {ι : Type} [TopologicalSpace ι] {z : ι → Label} {x y : ι → H.E}

theorem SmoothFamily.mem_power (hx : SmoothFamily A x) (ha : A.nonnegative) (p : ℝ) (i : ι) :
    x i ∈ (A.power p).domain := by
  obtain ⟨q,hq⟩ := exists_nat_ge p
  obtain ⟨_,_,h⟩ := hx q
  exact powerDomainAnti ha hq (h i).choose

theorem SmoothFamily.comp {κ : Type} [TopologicalSpace κ] {f : κ → ι}
    (hx : SmoothFamily A x) (hf : Continuous f) : SmoothFamily A (x ∘ f) := by
  intro m
  obtain ⟨u,hu,h⟩ := hx m
  exact ⟨_,hu.comp hf,fun i => h (f i)⟩

namespace Shear
variable (a : Shear c) (b : WhiteBasis) (ha : PowerScale S c.hbar A)
include ha

theorem field_bound (m : ℕ) :
    ∃ B : Label → ℝ, Continuous B ∧ B 0 = 0 ∧ ∀ z v u y,
      Graph (A.power ((m+1 : ℕ) : ℝ)) v u → Graph (a.field S b z).operator v y →
      A.graphBound m y (B z * ‖u‖) := by
  obtain ⟨B,hB,h0,h⟩ := a.graph_estimates b ha m
  refine ⟨B,hB,h0,fun z v u y hu hy => ?_⟩
  obtain ⟨T,U,Q,_,hU,_,hg,ht,_⟩ := h z
  have hv := (graphInverse_iff ha.nonnegative (m+1) _ _).mp hu
  rw [Nat.add_comm, graphInverse_add ha.nonnegative] at hv
  rw [hv] at hy
  rw [graphUnique hy (hg _), ht]
  exact ⟨U u, (graphInverse_iff ha.nonnegative m _ _).mpr rfl,
    (U.le_opNorm u).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))⟩

theorem W_bound (m : ℕ) :
    ∃ B : Label → ℝ, Continuous B ∧ B 0 = 0 ∧ ∀ z t v u,
      Graph (A.power m) v u →
      A.graphBound m ((a.cutField S b).W (t • z) v) (Real.exp (B z * |t|) * ‖u‖) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨fun _ => 0, continuous_const, rfl, fun z t v u hu => ?_⟩
    rw [Nat.cast_zero, powerZero] at hu
    refine ⟨(a.cutField S b).W (t • z) v, ?_, ?_⟩
    · rw [Nat.cast_zero, powerZero]
    · rw [LinearIsometryEquiv.norm_map, hu, zero_mul, Real.exp_zero, one_mul]
  obtain ⟨B,hB,h0,h⟩ := a.graph_estimates b ha m
  refine ⟨B,hB,h0,fun z t v u hu => ?_⟩
  obtain ⟨T,_,Q,_,_,hQ,hg,_,hc⟩ := h z
  obtain ⟨w,hw,hn⟩ := propagate_inverse ha.nonnegative (a.stone S b z) (a.W_line S b z)
    m (Nat.pos_of_ne_zero hm) T Q hg hc t u
  rw [(graphInverse_iff ha.nonnegative m v u).mp hu]
  refine ⟨w, (graphInverse_iff ha.nonnegative m _ _).mpr hw, hn.trans ?_⟩
  gcongr

theorem smooth_field (hz : Continuous z) (hx : SmoothFamily A x) :
    ∃ y : ι → H.E, SmoothFamily A y ∧ ∀ i, Graph (a.field S b (z i)).operator (x i) (y i) := by
  obtain ⟨T,hT,hg,_⟩ := a.regularized b ha
  obtain ⟨v,hv,h⟩ := hx 1
  let y (i : ι) := T (z i) (v i)
  have hy (i : ι) : Graph (a.field S b (z i)).operator (x i) (y i) := by
    rw [(graphInverse_iff ha.nonnegative 1 _ _).mp (h i)]
    exact hg _ _
  have hc : Continuous y := (hT.comp hz).clm_apply hv
  refine ⟨y, smooth_of_bounds ha.nonnegative hc ?_, hy⟩
  intro m
  obtain ⟨B,hB,_,hb⟩ := a.field_bound b ha m
  obtain ⟨u,hu,hw⟩ := hx (m+1)
  exact ⟨_, (hB.comp hz).mul hu.norm, fun i => hb _ _ _ _ (hw i) (hy i)⟩

theorem smooth_W (hz : Continuous z) (hx : SmoothFamily A x) :
    SmoothFamily A (fun i => (a.cutField S b).W (z i) (x i)) := by
  have hc : Continuous (fun i => (a.cutField S b).W (z i) (x i)) :=
    continuous_iff_continuousAt.mpr fun i =>
      unitary_tendsto_apply (U := fun j => (a.cutField S b).W (z j))
        (V := (a.cutField S b).W (z i)) (fun v => ((a.strong S b v).comp hz).tendsto i)
        (hx.continuous.tendsto i)
  apply smooth_of_bounds ha.nonnegative hc
  intro m
  obtain ⟨B,hB,_,hb⟩ := a.W_bound b ha m
  obtain ⟨u,hu,hw⟩ := hx m
  refine ⟨_, (hB.comp hz).rexp.mul hu.norm, fun i => ?_⟩
  simpa only [one_smul, abs_one, mul_one, Pi.mul_apply, Function.comp_apply] using hb (z i) 1 _ _ (hw i)

theorem smooth_displaced :
    SmoothFamily A (fun z => (a.cutField S b).W z S.vac) :=
  a.smooth_W b ha continuous_id ha.vacuum

end Shear
end QG.Boson
