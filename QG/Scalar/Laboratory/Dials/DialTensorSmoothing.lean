import QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

/-! Bounded strong finite tensor powers of the local smoothing maps. -/

noncomputable section

open Filter UniformSpace
open scoped TensorProduct Topology

namespace QG.Scalar.Laboratory

open private InnerSpace InnerSpace.mk InnerSpace.E tensorPower tensorMap tensorPoint tensorMap_point
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev dialInnerSpace (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  InnerSpace.mk E

abbrev dialAlgebraicTensor (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n : ℕ) := InnerSpace.E (tensorPower (dialInnerSpace E) n)

/-- The completed ordered tensor power built from the existing tensor coordinates. -/
abbrev DialTensorPower (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℕ) :=
  Completion (dialAlgebraicTensor E n)

/-- A pure product in the completed ordered tensor power. -/
def dialTensorPoint (n : ℕ) (f : Fin n → E) : DialTensorPower E n :=
  (tensorPoint (V := dialInnerSpace E) n f : dialAlgebraicTensor E n)

/-- The same map on all slots, extended to the ordered completion. -/
def dialTensorMap (A : E →L[ℂ] E) (n : ℕ) : DialTensorPower E n →L[ℂ] DialTensorPower E n :=
  (Completion.toComplL.comp (tensorMap (V := dialInnerSpace E) (W := dialInnerSpace E) A n)).extend
    Completion.toComplL

private theorem dialTensorMap_coe (A : E →L[ℂ] E) (n : ℕ)
    (v : dialAlgebraicTensor E n) :
    dialTensorMap A n v = ↑(tensorMap (V := dialInnerSpace E) (W := dialInnerSpace E) A n v) := by
  let I : dialAlgebraicTensor E n →L[ℂ] DialTensorPower E n := Completion.toComplL
  let F := I.comp (tensorMap (V := dialInnerSpace E) (W := dialInnerSpace E) A n)
  change (F.extend I) (I v) = F v
  exact F.extend_eq Completion.denseRange_coe
    (Completion.isUniformInducing_coe (dialAlgebraicTensor E n)) v

theorem dialTensorMap_point (A : E →L[ℂ] E) (n : ℕ) (f : Fin n → E) :
    dialTensorMap A n (dialTensorPoint n f) = dialTensorPoint n (A ∘ f) := by
  exact (dialTensorMap_coe A n _).trans (congrArg ((↑) : _ → DialTensorPower E n)
    (tensorMap_point (V := dialInnerSpace E) (W := dialInnerSpace E) A n f))

private theorem dialTensorMap_algebraic_norm_le (A : E →L[ℂ] E) (n : ℕ) :
    ‖tensorMap (V := dialInnerSpace E) (W := dialInnerSpace E) A n‖ ≤ ‖A‖ ^ n := by
  induction n with
  | zero => simpa only [tensorMap, pow_zero] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := ℂ))
  | succ n ih =>
    rw [pow_succ']
    exact (TensorProduct.norm_mapL_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem dialTensorMap_norm_le (A : E →L[ℂ] E) (n : ℕ) :
    ‖dialTensorMap A n‖ ≤ ‖A‖ ^ n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  refine isClosed_property Completion.denseRange_coe ?_ fun v => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · rw [dialTensorMap_coe, Completion.norm_coe, Completion.norm_coe]
    exact ((tensorMap (V := dialInnerSpace E) (W := dialInnerSpace E) A n).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (dialTensorMap_algebraic_norm_le A n) (norm_nonneg v))

variable {α : Type*} {l : Filter α} {M : α → E →L[ℂ] E}

private theorem dialTensorMap_algebraic_tendsto
    (hM : ∀ v, Tendsto (fun j => M j v) l (𝓝 v)) (n : ℕ)
    (v : dialAlgebraicTensor E n) :
    Tendsto (fun j => tensorMap (V := dialInnerSpace E) (W := dialInnerSpace E) (M j) n v)
      l (𝓝 v) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    change E ⊗[ℂ] dialAlgebraicTensor E n at v
    induction v using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [tensorMap, TensorProduct.mapL_tmul]
      exact TensorProduct.continuous_tmul.continuousAt.tendsto.comp ((hM u).prodMk_nhds (ih v))
    | add u v hu hv =>
      simpa only [map_add] using hu.add hv

/-- Uniformly bounded strong convergence on one-body states gives strong
convergence on each completed ordered finite tensor power. -/
theorem dialTensorMap_tendsto {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ j, ‖M j‖ ≤ C)
    (hM : ∀ v, Tendsto (fun j => M j v) l (𝓝 v)) (n : ℕ)
    (v : DialTensorPower E n) :
    Tendsto (fun j => dialTensorMap (M j) n v) l (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (3 * (C ^ n + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ :=
    Metric.mem_closure_iff.mp (Completion.denseRange_coe v) δ hδ
  have hLift : Tendsto (fun j => dialTensorMap (M j) n (w : DialTensorPower E n)) l
      (𝓝 (w : DialTensorPower E n)) := by
    have h := (Completion.continuous_coe (dialAlgebraicTensor E n)).continuousAt.tendsto.comp
      (dialTensorMap_algebraic_tendsto hM n w)
    simp_rw [dialTensorMap_coe]
    exact h
  filter_upwards [(Metric.tendsto_nhds.mp hLift) (ε / 3) (by positivity)] with j hj
  let T := dialTensorMap (M j) n
  have hT : ‖T‖ ≤ C ^ n :=
    (dialTensorMap_norm_le (M j) n).trans (pow_le_pow_left₀ (norm_nonneg _) (hBound j) n)
  have hErr₁ : ‖T (v - (w : DialTensorPower E n))‖ ≤ C ^ n * δ := by
    exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hw.le) (pow_nonneg hC _)))
  have hErr₂ : ‖T (w : DialTensorPower E n) - (w : DialTensorPower E n)‖ < ε / 3 := by
    simpa only [T, dist_eq_norm] using hj
  have hErr₃ : ‖(w : DialTensorPower E n) - v‖ < δ := by
    rw [norm_sub_rev]
    simpa only [dist_eq_norm] using hw
  have hSum : C ^ n * δ + ε / 3 + δ < ε := by
    have hδEq : δ * (3 * (C ^ n + 1)) = ε :=
      div_mul_cancel₀ _ (by positivity : 3 * (C ^ n + 1) ≠ 0)
    linarith
  rw [dist_eq_norm]
  change ‖T v - v‖ < ε
  rw [show T v - v = T (v - (w : DialTensorPower E n)) +
    (T (w : DialTensorPower E n) - (w : DialTensorPower E n)) + ((w : DialTensorPower E n) - v) by
      rw [map_sub]; abel]
  calc
    _ ≤ ‖T (v - (w : DialTensorPower E n)) + (T (w : DialTensorPower E n) - (w : DialTensorPower E n))‖
        + ‖(w : DialTensorPower E n) - v‖ := norm_add_le _ _
    _ ≤ ‖T (v - (w : DialTensorPower E n))‖ +
        ‖T (w : DialTensorPower E n) - (w : DialTensorPower E n)‖ +
        ‖(w : DialTensorPower E n) - v‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < _ := (add_lt_add (add_lt_add_of_le_of_lt hErr₁ hErr₂) hErr₃).trans hSum

end QG.Scalar.Laboratory
