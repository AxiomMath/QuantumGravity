import QG.Scalar.Scattering.LowerClock.FieldFamilyCut

/-! Bounded exponentials and norm limits on positive field families. -/

noncomputable section
open Filter NormedSpace
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : Submodule ℂ (ℝ → E)} {out : Bool} {T R : E →L[ℂ] E}

theorem FieldAction.one (out : Bool) (P : Submodule ℂ (ℝ → E)) :
    FieldAction out P P 1 := fun _ h => fieldClose_base out h

theorem FieldAction.mul (hT : FieldAction out P P T) (hR : FieldAction out P P R) :
    FieldAction out P P (T*R) := hT.comp hR

theorem FieldAction.pow (hT : FieldAction out P P T) (n : ℕ) :
    FieldAction out P P (T^n) := by
  induction n with
  | zero => rw [pow_zero]; exact FieldAction.one _ _
  | succ n ih => rw [pow_succ]; exact ih.mul hT

theorem fieldClose_approx {u : ℝ → E} (h : ∀ ε : ℝ, 0 < ε →
    ∃ v ∈ fieldClose out P, ∀ᶠ t in times out, ‖u t - v t‖ ≤ ε) :
    u ∈ fieldClose out P := by
  rw [← fieldClose_idem]
  exact h

variable {c : Constants} {x : Realized c}

/-- Uniform boundedness of the finite inputs suffices for convergence in
operator norm. No pointwise compactness of an escaping orbit is needed. -/
theorem fieldFamilies_limit {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Op x.H}
    {B : Op x.H} (h : Tendsto A l (𝓝 B))
    (ha : ∀ i, FieldAction out (fieldFamilies x) (fieldFamilies x) (A i)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) B := by
  intro u hu
  obtain ⟨C,hC⟩ := fieldFamilies_bounded hu
  apply fieldClose_approx
  intro ε he
  have hd := (tendsto_iff_dist_tendsto_zero.mp h).mul_const C
  rw [zero_mul] at hd
  obtain ⟨i,hi⟩ := (hd.eventually (gt_mem_nhds he)).exists
  refine ⟨_, ha i u hu, .of_forall fun t => ?_⟩
  rw [dist_comm, dist_eq_norm] at hi
  rw [← sub_apply]
  exact ((B-A i).le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hC t)
    (norm_nonneg _)).trans hi.le)

theorem fieldFamilies_hasSum {ι : Type*} {A : ι → Op x.H} {B : Op x.H} (h : HasSum A B)
    (ha : ∀ i, FieldAction out (fieldFamilies x) (fieldFamilies x) (A i)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) B :=
  fieldFamilies_limit h fun s => FieldAction.sum s A (fun i _ => ha i)

private local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op H)

theorem fieldFamilies_exp {A : Op x.H} (ha : FieldAction out (fieldFamilies x) (fieldFamilies x) A) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (exp A) :=
  fieldFamilies_hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) A)
    (fun j => (ha.pow j).smul _)

end QG.Scalar.Scattering
