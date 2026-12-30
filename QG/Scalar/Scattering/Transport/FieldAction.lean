import QG.Scalar.Scattering.Products.FieldApproximation

/-! Eventual norm closure of finite phased families and its operator calculus. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Approximation at one end by families in a fixed linear subspace. -/
def fieldClose (out : Bool) (P : Submodule ℂ (ℝ → E)) : Submodule ℂ (ℝ → E) where
  carrier := {u | ∀ ε : ℝ, 0 < ε → ∃ v ∈ P, ∀ᶠ t in times out, ‖u t - v t‖ ≤ ε}
  zero_mem' := fun _ he => ⟨0,P.zero_mem,.of_forall fun _ => by simp [he.le]⟩
  add_mem' := by
    intro u v hu hv ε he
    obtain ⟨u',hu',ha⟩ := hu _ (half_pos he)
    obtain ⟨v',hv',hb⟩ := hv _ (half_pos he)
    refine ⟨u'+v',P.add_mem hu' hv',?_⟩
    filter_upwards [ha, hb] with t ht hs
    simp only [Pi.add_apply, add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add ht hs).trans_eq (add_halves ε))
  smul_mem' := by
    intro z u hu ε he
    have hpos : 0 < ‖z‖ + 1 := by positivity
    obtain ⟨v,hv,ha⟩ := hu _ (div_pos he hpos)
    refine ⟨z • v,P.smul_mem z hv,?_⟩
    filter_upwards [ha] with t ht
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)).trans ((le_div_iff₀' hpos).mp ht)

variable {P : Submodule ℂ (ℝ → E)} {Q : Submodule ℂ (ℝ → F)}
  {R : Submodule ℂ (ℝ → G)} {out : Bool} {u v : ℝ → E}

theorem fieldClose_base (out : Bool) (hu : u ∈ P) : u ∈ fieldClose out P :=
  fun _ he => ⟨u,hu,.of_forall fun t => by simp [he.le]⟩

theorem fieldClose_zero (P : Submodule ℂ (ℝ → E)) (hu : Tendsto u (times out) (𝓝 0)) :
    u ∈ fieldClose out P := by
  intro ε he
  refine ⟨0,P.zero_mem,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hu ε he] with t ht
  simpa only [dist_eq_norm, Pi.zero_apply] using ht.le

theorem fieldClose_of_sub (hv : v ∈ fieldClose out P)
    (h : Tendsto (fun t => u t - v t) (times out) (𝓝 0)) : u ∈ fieldClose out P := by
  have hd : u - v ∈ fieldClose out P := fieldClose_zero P h
  exact sub_add_cancel u v ▸ (fieldClose out P).add_mem hd hv

theorem fieldClose_idem (out : Bool) (P : Submodule ℂ (ℝ → E)) :
    fieldClose out (fieldClose out P) = fieldClose out P := by
  apply le_antisymm _ (fun _ h => fieldClose_base out h)
  intro u hu ε he
  obtain ⟨v,hv,h₁⟩ := hu _ (half_pos he)
  obtain ⟨w,hw,h₂⟩ := hv _ (half_pos he)
  refine ⟨w,hw,?_⟩
  filter_upwards [h₁,h₂] with t ht hs
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v t) _).trans
    ((add_le_add ht hs).trans_eq (add_halves ε))

/-- A bounded map can be checked just on the original finite families. -/
def FieldAction (out : Bool) (P : Submodule ℂ (ℝ → E)) (Q : Submodule ℂ (ℝ → F))
    (T : E →L[ℂ] F) : Prop :=
  ∀ u ∈ P, (fun t => T (u t)) ∈ fieldClose out Q

variable {T U : E →L[ℂ] F}

theorem FieldAction.close (hT : FieldAction out P Q T) (hu : u ∈ fieldClose out P) :
    (fun t => T (u t)) ∈ fieldClose out Q := by
  rw [← fieldClose_idem]
  intro ε he
  have hpos : 0 < ‖T‖ + 1 := by positivity
  obtain ⟨v,hv,ha⟩ := hu _ (div_pos he hpos)
  refine ⟨_, hT v hv, ?_⟩
  filter_upwards [ha] with t ht
  rw [← map_sub]
  exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans ((le_div_iff₀' hpos).mp ht))

theorem FieldAction.comp {A : F →L[ℂ] G} (hA : FieldAction out Q R A)
    (hT : FieldAction out P Q T) : FieldAction out P R (A.comp T) :=
  fun _ hu => hA.close (hT _ hu)

theorem FieldAction.add (hT : FieldAction out P Q T) (hU : FieldAction out P Q U) :
    FieldAction out P Q (T+U) :=
  fun _ hu => (fieldClose out Q).add_mem (hT _ hu) (hU _ hu)

theorem FieldAction.sub (hT : FieldAction out P Q T) (hU : FieldAction out P Q U) :
    FieldAction out P Q (T-U) :=
  fun _ hu => (fieldClose out Q).sub_mem (hT _ hu) (hU _ hu)

theorem FieldAction.smul (hT : FieldAction out P Q T) (z : ℂ) :
    FieldAction out P Q (z • T) :=
  fun _ hu => (fieldClose out Q).smul_mem z (hT _ hu)

theorem FieldAction.sum {ι : Type*} (s : Finset ι) (A : ι → E →L[ℂ] F)
    (h : ∀ i ∈ s, FieldAction out P Q (A i)) : FieldAction out P Q (∑ i ∈ s, A i) := by
  intro u hu
  have ha := (fieldClose out Q).sum_mem (t := s) (f := fun i t => A i (u t))
    (fun i hi => h i hi u hu)
  convert ha using 1
  ext t
  simp only [sum_apply, Finset.sum_apply]

theorem FieldAction.span {s : Set (ℝ → E)}
    (h : ∀ u ∈ s, (fun t => T (u t)) ∈ fieldClose out Q) :
    FieldAction out (Submodule.span ℂ s) Q T := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact (fieldClose out Q).zero_mem
  | add u v _ _ hu hv =>
    simp only [Pi.add_apply, map_add]
    exact (fieldClose out Q).add_mem hu hv
  | smul z u _ hu =>
    simp only [Pi.smul_apply, map_smul]
    exact (fieldClose out Q).smul_mem z hu

end QG.Scalar.Scattering
