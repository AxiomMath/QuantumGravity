import QG.Scalar.Geometry.ForwardRates.ForwardSlabContinuity
import QG.Scalar.Geometry.Dirichlet.MetricCoefficientJets

/-! Finite product estimates with one common norm bound over the dates. -/

noncomputable section
open Filter MeasureTheory Set
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry
open private radial_memLp_mul_of_sup from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private add_spatial sub_spatial from QG.Scalar.Geometry.Dirichlet.SpatialLpJets

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

inductive JetNorm where
  | sup
  | l2

def UniformSpatialBound (K : Set ℝ) (p : JetNorm) (F : ℝ → Function3) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ s ∈ K, match p with
    | .sup => ∀ x, ‖F s x‖ ≤ C
    | .l2 => MemLp (F s) 2 volume ∧ lpNorm (F s) 2 volume ≤ C

namespace UniformSpatialBound
variable {K : Set ℝ} {p : JetNorm} {F G : ℝ → Function3}

theorem zero : UniformSpatialBound K p (fun _ _ => 0) := by
  cases p
  · exact ⟨0, le_rfl, fun _ _ _ => norm_zero.le⟩
  · exact ⟨0, le_rfl, fun _ _ => ⟨MemLp.zero, by simp⟩⟩

theorem add (hF : UniformSpatialBound K p F) (hG : UniformSpatialBound K p G) :
    UniformSpatialBound K p (fun s x => F s x + G s x) := by
  obtain ⟨A,hA,hF⟩ := hF
  obtain ⟨B,hB,hG⟩ := hG
  refine ⟨A+B, add_nonneg hA hB, fun s hs => ?_⟩
  cases p
  · exact fun x => (norm_add_le _ _).trans (add_le_add (hF s hs x) (hG s hs x))
  · exact ⟨(hF s hs).1.add (hG s hs).1,
      (lpNorm_add_le (hF s hs).1 (by norm_num)).trans (add_le_add (hF s hs).2 (hG s hs).2)⟩

theorem sub (hF : UniformSpatialBound K p F) (hG : UniformSpatialBound K p G) :
    UniformSpatialBound K p (fun s x => F s x - G s x) := by
  obtain ⟨A,hA,hF⟩ := hF
  obtain ⟨B,hB,hG⟩ := hG
  refine ⟨A+B, add_nonneg hA hB, fun s hs => ?_⟩
  cases p
  · exact fun x => (norm_sub_le _ _).trans (add_le_add (hF s hs x) (hG s hs x))
  · exact ⟨(hF s hs).1.sub (hG s hs).1,
      (lpNorm_sub_le (hF s hs).1 (by norm_num)).trans (add_le_add (hF s hs).2 (hG s hs).2)⟩

theorem sum {ι : Type*} (J : Finset ι) {H : ι → ℝ → Function3}
    (h : ∀ i ∈ J, UniformSpatialBound K p (H i)) :
    UniformSpatialBound K p (fun s x => ∑ i ∈ J, H i s x) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (K := K) (p := p)
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mulLeft (hF : UniformSpatialBound K .sup F) (hG : UniformSpatialBound K p G)
    (hc : ∀ s ∈ K, Continuous (F s)) :
    UniformSpatialBound K p (fun s x => F s x * G s x) := by
  obtain ⟨A,hA,hF⟩ := hF
  obtain ⟨B,hB,hG⟩ := hG
  refine ⟨A*B, mul_nonneg hA hB, fun s hs => ?_⟩
  cases p
  · intro x
    rw [norm_mul]
    exact mul_le_mul (hF s hs x) (hG s hs x) (norm_nonneg _) hA
  · exact radial_memLp_mul_of_sup (hc s hs) (hG s hs).1 hA (hF s hs) (hG s hs).2

end UniformSpatialBound

structure UniformSpatialJets (K : Set ℝ) (p : JetNorm) (n : ℕ) (F : ℝ → Function3) : Prop where
  smooth (s : ℝ) (hs : s ∈ K) (m : ℕ) : ContDiff ℝ m (F s)
  bound (a : List Axis) (ha : a.length ≤ n) :
    UniformSpatialBound K p (fun s => spatialDerivative (F s) a)

namespace UniformSpatialJets

variable {K : Set ℝ} {p : JetNorm} {n m : ℕ} {F G : ℝ → Function3}

theorem value (h : UniformSpatialJets K p n F) : UniformSpatialBound K p F := h.bound [] (by simp)

theorem lower (h : UniformSpatialJets K p n F) (hm : m ≤ n) : UniformSpatialJets K p m F :=
  ⟨h.smooth, fun a ha => h.bound a (ha.trans hm)⟩

theorem diff (h : UniformSpatialJets K p (n+1) F) (i : Axis) :
    UniformSpatialJets K p n (fun s => partialD (F s) i) := by
  refine ⟨fun s hs m => partialD_smooth (h.smooth s hs (m+1)) i, fun a ha => ?_⟩
  simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
    h.bound (a ++ [i]) (by simpa using ha)

theorem of_value_diff (hs : ∀ s ∈ K, ∀ m : ℕ, ContDiff ℝ m (F s))
    (hv : UniformSpatialBound K p F)
    (hd : ∀ i, UniformSpatialJets K p n (fun s => partialD (F s) i)) :
    UniformSpatialJets K p (n+1) F := by
  refine ⟨hs, fun a ha => ?_⟩
  rcases a.eq_nil_or_concat' with rfl | ⟨a, i, rfl⟩
  · exact hv
  · simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
      (hd i).bound a (by simpa using ha)

theorem congrOn (h : UniformSpatialJets K p n F) (he : ∀ s ∈ K, F s = G s) :
    UniformSpatialJets K p n G := by
  refine ⟨fun s hs => he s hs ▸ h.smooth s hs, fun a ha => ?_⟩
  obtain ⟨C,hC,hB⟩ := h.bound a ha
  refine ⟨C,hC, fun s hs => ?_⟩
  dsimp only
  rw [← he s hs]
  exact hB s hs

theorem add (hF : UniformSpatialJets K p n F) (hG : UniformSpatialJets K p n G) :
    UniformSpatialJets K p n (fun s x => F s x + G s x) := by
  refine ⟨fun s hs m => (hF.smooth s hs m).add (hG.smooth s hs m), fun a ha => ?_⟩
  obtain ⟨C,hC,hB⟩ := (hF.bound a ha).add (hG.bound a ha)
  refine ⟨C,hC, fun s hs => ?_⟩
  simpa only [add_spatial (hF.smooth s hs) (hG.smooth s hs)] using hB s hs

theorem sub (hF : UniformSpatialJets K p n F) (hG : UniformSpatialJets K p n G) :
    UniformSpatialJets K p n (fun s x => F s x - G s x) := by
  refine ⟨fun s hs m => (hF.smooth s hs m).sub (hG.smooth s hs m), fun a ha => ?_⟩
  obtain ⟨C,hC,hB⟩ := (hF.bound a ha).sub (hG.bound a ha)
  refine ⟨C,hC, fun s hs => ?_⟩
  simpa only [sub_spatial (hF.smooth s hs) (hG.smooth s hs)] using hB s hs

theorem zero : UniformSpatialJets K p n (fun _ _ => 0) :=
  ⟨fun _ _ _ => contDiff_const, fun a _ => by
    change UniformSpatialBound K p (fun _ => spatialDerivative (0 : Function3) a)
    simp only [spatialDerivative_zero]
    exact UniformSpatialBound.zero⟩

theorem constant (K : Set ℝ) (n : ℕ) (r : ℝ) :
    UniformSpatialJets K .sup n (fun _ _ => r) := by
  have hv : UniformSpatialBound K .sup (fun _ _ => r) := ⟨‖r‖, norm_nonneg _, fun _ _ _ => le_rfl⟩
  cases n with
  | zero =>
    exact ⟨fun _ _ _ => contDiff_const, fun a ha => by
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp ha)]; exact hv⟩
  | succ n =>
    apply of_value_diff (fun _ _ _ => contDiff_const) hv
    intro i
    rw [show partialD (fun _ : Space3 => r) i = 0 by funext x; simp [partialD]]
    exact zero

theorem sum {ι : Type*} (J : Finset ι) {H : ι → ℝ → Function3}
    (h : ∀ i ∈ J, UniformSpatialJets K p n (H i)) :
    UniformSpatialJets K p n (fun s x => ∑ i ∈ J, H i s x) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (K := K) (p := p) (n := n)
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mulLeft (hF : UniformSpatialJets K .sup n F) (hG : UniformSpatialJets K p n G) :
    UniformSpatialJets K p n (fun s x => F s x * G s x) := by
  refine ⟨fun s hs m => (hF.smooth s hs m).mul (hG.smooth s hs m), fun a ha => ?_⟩
  let H (i : Fin (productLists a).length) (s : ℝ) (x : Space3) :=
    spatialDerivative (F s) (productLists a)[i].1 x * spatialDerivative (G s) (productLists a)[i].2 x
  have hb (i : Fin (productLists a).length) : UniformSpatialBound K p (H i) := by
    obtain ⟨h₁,h₂,_⟩ := productLists_spec (List.getElem_mem (l := productLists a) i.isLt)
    exact (hF.bound _ (h₁.length_le.trans ha)).mulLeft (hG.bound _ (h₂.length_le.trans ha))
      (fun s hs => (spatial_smooth (hF.smooth s hs) _ 0).continuous)
  obtain ⟨C,hC,hB⟩ := UniformSpatialBound.sum Finset.univ (fun i _ => hb i)
  refine ⟨C,hC, fun s hs => ?_⟩
  simpa only [spatial_product (hF.smooth s hs) (hG.smooth s hs), sum_map_eq_finset, H] using hB s hs

theorem mulRight (hF : UniformSpatialJets K p n F) (hG : UniformSpatialJets K .sup n G) :
    UniformSpatialJets K p n (fun s x => F s x * G s x) := by
  simpa only [mul_comm] using hG.mulLeft hF

theorem scale (hF : UniformSpatialJets K p n F) (r : ℝ) :
    UniformSpatialJets K p n (fun s x => r * F s x) := (constant K n r).mulLeft hF

theorem divConst (hF : UniformSpatialJets K p n F) (r : ℝ) :
    UniformSpatialJets K p n (fun s x => F s x / r) := by
  simpa only [div_eq_mul_inv] using hF.mulRight (constant K n r⁻¹)

end UniformSpatialJets

end QG.Scalar.Geometry.Dirichlet
