import QG.Scalar.Scattering.PairComparison.PairGenerator

/-! Bounded occupation compressions of the signed pair lift. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- Energy followed by count can be applied in either order. -/
theorem number_energy_commute (x : Realized c) (N : ℕ) (D : ℝ) :
    Commute (x.F.number.P (Iic (N : ℝ))) (x.F.energy.P (Iic D)) := by
  apply ContinuousLinearMap.ext
  intro v
  change x.F.number.P (Iic (N : ℝ)) (x.F.energy.P (Iic D) v) =
    x.F.energy.P (Iic D) (x.F.number.P (Iic (N : ℝ)) v)
  rw [x.F.totalEnergy _ measurableSet_Iic]
  apply wave_extensionality x.F
  intro n
  let U : Set Four := Prod.fst ⁻¹' Iic D
  have hU : MeasurableSet U := measurable_fst measurableSet_Iic
  filter_upwards [
    x.F.count (Iic (N : ℝ)) measurableSet_Iic n (x.F.charge.P U v),
    x.F.particles U hU n v,
    x.F.particles U hU n (x.F.number.P (Iic (N : ℝ)) v),
    x.F.count (Iic (N : ℝ)) measurableSet_Iic n v] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  split <;> split <;> rfl

/-- Joint bounded-energy, bounded-occupation cutoff. -/
def collisionCompressionCut (x : Realized c) (D : ℝ) (N : ℕ) : Op x.H :=
  x.F.energy.P (Iic D) * x.F.number.P (Iic (N : ℝ))

theorem collisionCompressionCut_selfAdjoint (x : Realized c) (D : ℝ) (N : ℕ) :
    IsSelfAdjoint (collisionCompressionCut x D N) := by
  unfold collisionCompressionCut
  change star (_ * _) = _ * _
  rw [star_mul, (x.F.energy.symm _ measurableSet_Iic).star_eq,
    (x.F.number.symm _ measurableSet_Iic).star_eq]
  exact (number_energy_commute x N D).eq

def compressionInput (x : Realized c) (D : ℝ) (N : ℕ) :
    x.H.E →ₗ[ℂ] collisionCoreSubmodule x :=
  ((collisionCompressionCut x D N).toLinearMap).codRestrict (collisionCoreSubmodule x)
    (collisionCore_project_mem x N D)

theorem compressionInput_energy (D : ℝ) (N : ℕ) (v : x.H.E) :
    boundedEnergy x D (compressionInput x D N v) := by
  change x.F.energy.P (Iic D) (x.F.energy.P (Iic D) (x.F.number.P (Iic (N : ℝ)) v)) = _
  rw [← mul_apply_eq_comp, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  rfl

theorem compressionInput_count (D : ℝ) (N : ℕ) (v : x.H.E) :
    finiteCount x N (compressionInput x D N v) := by
  change x.F.number.P (Iic (N : ℝ))
      (x.F.energy.P (Iic D) (x.F.number.P (Iic (N : ℝ)) v)) = _
  let P := x.F.number.P (Iic (N : ℝ))
  have hP : P (P v) = P v := by
    rw [← mul_apply_eq_comp, ← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  rw [← mul_apply_eq_comp, (number_energy_commute x N D).eq]
  change x.F.energy.P (Iic D) (P (P v)) = x.F.energy.P (Iic D) (P v)
  rw [hP]

theorem collisionCompressionCut_contract (D : ℝ) (N : ℕ) (v : x.H.E) :
    ‖collisionCompressionCut x D N v‖ ≤ ‖v‖ :=
  ((Recognition.fromSpectral x.F.energy).toEvents.contract measurableSet_Iic
    (x.F.number.P (Iic (N : ℝ)) v)).trans
    ((Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Iic v)

theorem collisionCompressionCut_fixed {D : ℝ} {N : ℕ} {v : x.H.E}
    (hvD : boundedEnergy x D v) (hvN : finiteCount x N v) :
    collisionCompressionCut x D N v = v := by
  change x.F.energy.P (Iic D) (x.F.number.P (Iic (N : ℝ)) v) = v
  rw [show x.F.number.P (Iic (N : ℝ)) v = v from hvN]
  exact hvD

private theorem number_preserves_energy {D : ℝ} (N : ℕ) {v : x.H.E}
    (h : boundedEnergy x D v) : boundedEnergy x D (x.F.number.P (Iic (N : ℝ)) v) := by
  change x.F.energy.P (Iic D) (x.F.number.P (Iic (N : ℝ)) v) = _
  rw [← mul_apply_eq_comp, ← (number_energy_commute x N D).eq, mul_apply_eq_comp]
  exact congrArg (x.F.number.P (Iic (N : ℝ))) h

/-- A symmetric collision core that preserves lab energy and raises
upper occupation by at most one, with a linear bound in occupation. -/
structure OneStepCollisionLift (x : Realized c) where
  operator : collisionCoreSubmodule x →ₗ[ℂ] x.H.E
  symmetric : ∀ u v : collisionCoreSubmodule x, ⟪operator u, (v : x.H.E)⟫_ℂ = ⟪(u : x.H.E), operator v⟫_ℂ
  energy : ∀ D (u : collisionCoreSubmodule x), boundedEnergy x D u → boundedEnergy x D (operator u)
  count : ∀ {n : ℕ} (u : collisionCoreSubmodule x), finiteCount x n u → finiteCount x (n+1) (operator u)
  norm : ∀ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ N (u : collisionCoreSubmodule x), boundedEnergy x D u → finiteCount x N u →
    ‖operator u‖ ≤ C * ((N : ℝ) + 1) * ‖u‖

namespace OneStepCollisionLift

variable (L : OneStepCollisionLift x)

private theorem positive_bound (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N (u : collisionCoreSubmodule x),
      boundedEnergy x D u → finiteCount x N u →
      ‖L.operator u‖ ≤ C * ((N : ℝ) + 1) * ‖u‖ := by
  obtain ⟨C, hC, hbound⟩ := L.norm D
  refine ⟨C+1, by positivity, fun N u huD huN => (hbound N u huD huN).trans ?_⟩
  gcongr
  linarith

def compressionConstant (D : ℝ) : ℝ :=
  (L.positive_bound D).choose

theorem compressionConstant_pos (D : ℝ) : 0 < compressionConstant L D :=
  (L.positive_bound D).choose_spec.1

private def compressionLinear (D : ℝ) (N : ℕ) : x.H.E →ₗ[ℂ] x.H.E :=
  (collisionCompressionCut x D N).toLinearMap.comp
    (L.operator.comp (compressionInput x D N))

private theorem compressionLinear_bound (D : ℝ) (N : ℕ) (v : x.H.E) :
    ‖compressionLinear L D N v‖ ≤
      compressionConstant L D * ((N : ℝ) + 1) * ‖v‖ := by
  let C := compressionConstant L D
  let u := compressionInput x D N v
  let T := L.operator
  calc
    ‖compressionLinear L D N v‖ ≤ ‖T u‖ :=
      collisionCompressionCut_contract D N (T u)
    _ ≤ C * ((N : ℝ) + 1) * ‖u‖ :=
      (L.positive_bound D).choose_spec.2 N u
        (compressionInput_energy D N v) (compressionInput_count D N v)
    _ ≤ C * ((N : ℝ) + 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_left (collisionCompressionCut_contract D N v)
        (by positivity [compressionConstant_pos L D])

/-- The bounded symmetric compression is the canonical column with both
its input and output projected to the same finite energy and count. -/
def compression (D : ℝ) (N : ℕ) : Op x.H :=
  (compressionLinear L D N).mkContinuous _
    (compressionLinear_bound L D N)

theorem compression_norm_le (D : ℝ) (N : ℕ) :
    ‖compression L D N‖ ≤ compressionConstant L D * ((N : ℝ) + 1) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity [compressionConstant_pos L D])
    (compressionLinear_bound L D N)

theorem compression_selfAdjoint (D : ℝ) (N : ℕ) :
    IsSelfAdjoint (compression L D N) := by
  let P := collisionCompressionCut x D N
  let B := compression L D N
  let T := L.operator
  have hP : P.adjoint = P := (collisionCompressionCut_selfAdjoint x D N).adjoint_eq
  change B.adjoint = B
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  calc
    ⟪w, B.adjoint v⟫_ℂ = ⟪B w, v⟫_ℂ := B.adjoint_inner_right w v
    _ = ⟪T (compressionInput x D N w), P v⟫_ℂ := by
      change ⟪P (T (compressionInput x D N w)), v⟫_ℂ = _
      rw [← P.adjoint_inner_right, hP]
    _ = ⟪P w, T (compressionInput x D N v)⟫_ℂ :=
      L.symmetric (compressionInput x D N w) (compressionInput x D N v)
    _ = ⟪w, B v⟫_ℂ := by
      change _ = ⟪w, P (T (compressionInput x D N v))⟫_ℂ
      rw [← hP, P.adjoint_inner_right, hP]

theorem compression_preserves_energy {d D : ℝ} (h : d ≤ D) (N : ℕ)
    {v : x.H.E} (hv : boundedEnergy x d v) :
    boundedEnergy x d (compression L D N v) := by
  have hcut (w : x.H.E) (hw : boundedEnergy x d w) :
      collisionCompressionCut x D N w = x.F.number.P (Iic (N : ℝ)) w :=
    boundedEnergy_mono h (number_preserves_energy N hw)
  have hin : boundedEnergy x d (compressionInput x D N v) := by
    change boundedEnergy x d (collisionCompressionCut x D N v)
    rw [hcut v hv]
    exact number_preserves_energy N hv
  let w : x.H.E := L.operator (compressionInput x D N v)
  have ho : boundedEnergy x d w := L.energy d _ hin
  change boundedEnergy x d (collisionCompressionCut x D N w)
  rw [hcut w ho]
  exact number_preserves_energy N ho

theorem compression_eq_smaller_energy {d D : ℝ} (h : d ≤ D) (N : ℕ)
    {v : x.H.E} (hv : boundedEnergy x d v) :
    compression L D N v = compression L d N v := by
  have hcut (w : x.H.E) (hw : boundedEnergy x d w) :
      collisionCompressionCut x D N w = collisionCompressionCut x d N w :=
    (boundedEnergy_mono h (number_preserves_energy N hw)).trans
      (number_preserves_energy N hw).symm
  have he : compressionInput x D N v = compressionInput x d N v := Subtype.ext (hcut v hv)
  change collisionCompressionCut x D N (L.operator (compressionInput x D N v)) =
      collisionCompressionCut x d N (L.operator (compressionInput x d N v))
  rw [he]
  exact hcut _ (L.energy d _ (compressionInput_energy d N v))

/-- On the core the cutoff acts as the uncompressed lift as soon as the
output of the first count-raising step is included. -/
theorem compression_eq_core {D : ℝ} {N n : ℕ} (u : collisionCoreSubmodule x)
    (huD : boundedEnergy x D u) (huN : finiteCount x n u) (h : n + 1 ≤ N) :
    compression L D N u = L.operator u := by
  let T := L.operator
  have he : compressionInput x D N u = u :=
    Subtype.ext (collisionCompressionCut_fixed huD
      (finiteCount_mono (Nat.le_trans (Nat.le_succ _) h) huN))
  change collisionCompressionCut x D N (T (compressionInput x D N u)) = T u
  rw [he]
  exact collisionCompressionCut_fixed (L.energy D u huD)
    (finiteCount_mono h (L.count u huN))

theorem compression_apply_energyCut (D : ℝ) (N : ℕ) (v : x.H.E) :
    compression L D N (x.F.energy.P (Iic D) v) = compression L D N v := by
  change collisionCompressionCut x D N
    (L.operator (compressionInput x D N (x.F.energy.P (Iic D) v))) = _
  have he : compressionInput x D N (x.F.energy.P (Iic D) v) =
      compressionInput x D N v := by
    apply Subtype.ext
    change x.F.energy.P (Iic D) (x.F.number.P (Iic (N : ℝ)) (x.F.energy.P (Iic D) v)) =
      x.F.energy.P (Iic D) (x.F.number.P (Iic (N : ℝ)) v)
    have hcomm := DFunLike.congr_fun (number_energy_commute x N D).eq v
    change x.F.number.P (Iic (N : ℝ)) (x.F.energy.P (Iic D) v) =
      x.F.energy.P (Iic D) (x.F.number.P (Iic (N : ℝ)) v) at hcomm
    rw [hcomm, ← mul_apply_eq_comp, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  rw [he]
  rfl

end OneStepCollisionLift

variable (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)

theorem pairLiftCoreOperator_energy (D : ℝ) (u : collisionCoreSubmodule x)
    (hu : boundedEnergy x D u) : boundedEnergy x D (pairLiftCoreOperator p A hA u) :=
  collisionLiftCoreOperator_energy _ _ _ D u hu

theorem pairLiftCoreOperator_count {n : ℕ} (u : collisionCoreSubmodule x)
    (hu : finiteCount x n u) : finiteCount x (n+1) (pairLiftCoreOperator p A hA u) :=
  signedCollisionLiftCoreOperator_count _ _ _ u hu

def pairOneStepCollisionLift : OneStepCollisionLift x where
  operator := (pairLiftCoreOperator p A hA).toFun
  symmetric := collisionLiftCoreOperator_symmetric _ _ _
  energy := pairLiftCoreOperator_energy p A hA
  count := pairLiftCoreOperator_count p A hA
  norm := collisionLiftCoreOperator_norm_le _ _ _

def pairCompressionConstant (D : ℝ) : ℝ :=
  (pairOneStepCollisionLift p A hA).compressionConstant D

theorem pairCompressionConstant_pos (D : ℝ) : 0 < pairCompressionConstant p A hA D :=
  (pairOneStepCollisionLift p A hA).compressionConstant_pos D

def pairCompression (D : ℝ) (N : ℕ) : Op x.H :=
  (pairOneStepCollisionLift p A hA).compression D N

theorem pairCompression_norm_le (D : ℝ) (N : ℕ) :
    ‖pairCompression p A hA D N‖ ≤ pairCompressionConstant p A hA D * ((N : ℝ) + 1) :=
  (pairOneStepCollisionLift p A hA).compression_norm_le D N

theorem pairCompression_selfAdjoint (D : ℝ) (N : ℕ) :
    IsSelfAdjoint (pairCompression p A hA D N) :=
  (pairOneStepCollisionLift p A hA).compression_selfAdjoint D N

theorem pairCompression_preserves_energy {d D : ℝ} (h : d ≤ D) (N : ℕ)
    {v : x.H.E} (hv : boundedEnergy x d v) :
    boundedEnergy x d (pairCompression p A hA D N v) :=
  (pairOneStepCollisionLift p A hA).compression_preserves_energy h N hv

theorem pairCompression_eq_smaller_energy {d D : ℝ} (h : d ≤ D) (N : ℕ)
    {v : x.H.E} (hv : boundedEnergy x d v) :
    pairCompression p A hA D N v = pairCompression p A hA d N v :=
  (pairOneStepCollisionLift p A hA).compression_eq_smaller_energy h N hv

theorem pairCompression_eq_core {D : ℝ} {N n : ℕ} (u : collisionCoreSubmodule x)
    (huD : boundedEnergy x D u) (huN : finiteCount x n u) (h : n + 1 ≤ N) :
    pairCompression p A hA D N u = pairLiftCoreOperator p A hA u :=
  (pairOneStepCollisionLift p A hA).compression_eq_core u huD huN h

theorem pairCompression_apply_energyCut (D : ℝ) (N : ℕ) (v : x.H.E) :
    pairCompression p A hA D N (x.F.energy.P (Iic D) v) = pairCompression p A hA D N v :=
  (pairOneStepCollisionLift p A hA).compression_apply_energyCut D N v

end QG.Scalar.Scattering
