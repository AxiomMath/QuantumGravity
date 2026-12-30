import QG.Witness.Kraus
import QG.Recognition.JointReadings

/-! Assembly and disassembly of a normal event on a full Hilbert space.
The discarded environment can include all Kraus indices. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology ComplexOrder
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {α : Type}

/-- Reindex nonzero squares only, padding the remaining slots with zeros. -/
theorem countSquares {v : α → K.E} (hs : Summable (fun i => ‖v i‖ ^ 2)) :
    ∃ w : ℕ → K.E, HasSum (fun n => ‖w n‖ ^ 2) (∑' i, ‖v i‖ ^ 2) ∧
      ∀ T : Op K, HasSum (fun n => ⟪w n,T (w n)⟫_ℂ) (∑' i, ⟪v i,T (v i)⟫_ℂ) := by
  have hc : (Function.support v).Countable :=
    hs.countable_support.mono fun i hi =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (Function.mem_support.mp hi))
  let _ := hc.to_subtype
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Function.support v)
  let w := Function.extend f (v ∘ Subtype.val) (fun _ => (0 : K.E))
  have changeIndex {V : Type} [AddCommMonoid V] [TopologicalSpace V] (g : K.E → V)
      (hz : g 0 = 0) (h : Summable (fun i => g (v i))) :
      HasSum (fun n => g (w n)) (∑' i, g (v i)) := by
    have ho : ∀ i ∉ Set.range f, g (w i) = 0 :=
      fun i hi => (congrArg g (Function.extend_apply' _ _ i hi)).trans hz
    have supp : Function.support (fun i => g (v i)) ⊆ Function.support v := by
      intro i hi he
      exact hi ((congrArg g he).trans hz)
    apply (hf.hasSum_iff ho).mp
    apply ((hasSum_subtype_iff_of_support_subset supp).mpr h.hasSum).congr_fun
    intro i
    simp only [Function.comp_apply, w, hf.extend_apply]
  exact ⟨w, changeIndex (fun x => ‖x‖ ^ 2) (by simp) hs, fun T =>
    changeIndex (fun x => ⟪x,T x⟫_ℂ) (by simp)
      (Summable.of_norm_bounded (hs.mul_left ‖T‖) fun i => diagonalBound le_rfl (v i))⟩

def stack (V : α → Between H K) (hs : ∀ x, Summable (fun i => ‖V i x‖ ^ 2))
    (hb : ∀ x, (∑' i, ‖V i x‖ ^ 2) ≤ ‖x‖ ^ 2) : H.E →L[ℂ] Idle K α :=
  let L : H.E →ₗ[ℂ] Idle K α := {
    toFun x := ⟨fun i => V i x, (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
      (by simpa using hs x)⟩
    map_add' _ _ := lp.ext (funext fun _ => map_add _ _ _)
    map_smul' _ _ := lp.ext (funext fun _ => map_smul _ _ _) }
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    exact le_of_sq_le_sq ((idleSquare (L x)).tsum_eq.symm.trans_le (hb x)) (norm_nonneg x)

theorem stackBound (V : α → Between H K) (hs hb) : ‖stack V hs hb‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact le_of_sq_le_sq ((idleSquare (stack V hs hb x)).tsum_eq.symm.trans_le (hb x))
    (norm_nonneg x)

variable (V : H.E →L[ℂ] Idle K α) (hv : ‖V‖ ≤ 1)

def dilatedPull : Op K →L[ℂ] Op H :=
  let L : Op K →ₗ[ℂ] Op H := {
    toFun T := V.adjoint.comp ((amplify α T).comp V)
    map_add' T W := by
      have ha : amplify α (T + W) = amplify α T + amplify α W :=
        ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
      rw [ha, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    map_smul' c T := by
      have he : amplify α (c • T) = c • amplify α T :=
        ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
      rw [he, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      rfl }
  L.mkContinuous (‖V‖ * ‖V‖) fun T => by
    refine (ContinuousLinearMap.opNorm_comp_le V.adjoint ((amplify α T).comp V)).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, mul_assoc, mul_comm ‖V‖ ‖T‖]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (amplifyBound _ _) (norm_nonneg _))) (norm_nonneg _)

theorem dilatedPair (T : Op K) (x y : H.E) :
    HasSum (fun i => ⟪V x i,T (V y i)⟫_ℂ) ⟪x,dilatedPull V T y⟫_ℂ := by
  change HasSum _ ⟪x,V.adjoint (amplify α T (V y))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact lp.hasSum_inner _ _

include hv in
theorem dilatedBound (T : Op K) : ‖dilatedPull V T‖ ≤ ‖T‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le V.adjoint ((amplify α T).comp V)).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  apply (mul_le_of_le_one_left (norm_nonneg _) hv).trans
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (amplifyBound _ _))

def dilation (V : H.E →L[ℂ] Idle K α) (hv : ‖V‖ ≤ 1) : Operation H K where
  pull := dilatedPull V
  cp _ B h x := by
    have hs := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ)
      fun j _ => dilatedPair V (B i j) (x i) (x j)
    exact hs.nonneg fun k => h (fun i => V (x i) k)
  normal ρ := by
    let f := fun p : ℕ × α => V (ρ.vec p.1) p.2
    have hvρ (n : ℕ) : ‖V (ρ.vec n)‖ ^ 2 ≤ ‖ρ.vec n‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((V.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hv)) 2
    have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hvρ ρ.trace_one.summable
    have hf : Summable (fun p => ‖f p‖ ^ 2) := by
      refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
        ⟨fun n => (idleSquare (V (ρ.vec n))).summable, ?_⟩
      exact hs.congr fun n => (idleSquare _).tsum_eq.symm
    obtain ⟨w,hw,he⟩ := countSquares hf
    refine ⟨w,hw.summable,?_,fun T => ?_⟩
    · rw [hw.tsum_eq, hf.tsum_prod]
      simp only [f, (idleSquare _).tsum_eq]
      exact hasSum_le hvρ hs.hasSum ρ.trace_one
    · have ht := Summable.of_norm_bounded (hf.mul_left ‖T‖)
        fun p => diagonalBound (T := T) le_rfl (f p)
      rw [(he T).tsum_eq, ht.tsum_prod]
      exact tsum_congr fun n => (dilatedPair _ _ _ _).tsum_eq.symm

namespace Kraus
variable {M : Operation H K} (k : Kraus M)

theorem pair (T : Op K) (x y : H.E) :
    HasSum (fun i => ⟪k.V i x,T (k.V i y)⟫_ℂ) ⟪x,M.pull T y⟫_ℂ := by
  let V := stack k.V k.sum k.bound
  have he : M.pull T = dilatedPull V T := operatorDiag fun v =>
    (k.reading T v).unique (dilatedPair V T v v)
  rw [he]
  exact dilatedPair V T x y

end Kraus

theorem pullNorm (M : Operation H K) (T : Op K) : ‖M.pull T‖ ≤ ‖T‖ := by
  obtain ⟨k⟩ := hasKraus M
  let V := stack k.V k.sum k.bound
  have he : M.pull T = dilatedPull V T := operatorDiag fun v =>
    (k.reading T v).unique (dilatedPair V T v v)
  rw [he]
  exact dilatedBound _ (stackBound _ _ _) _

end QG.Witness
