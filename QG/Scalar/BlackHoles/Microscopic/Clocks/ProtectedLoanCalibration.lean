import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanRadial
import QG.Registration.Complement

/-! An isometric reached-to-kit installation using the actual return gate and literal
unarmed record columns for the invisible complement. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.ScalarModel.BH.Driven QG.Canonical.BH.Driven
open QG.Scalar.Binding
open QG.Scalar.Records (returnGate returnGate_apply returnedColumn returnedColumn_vector)
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic.ProtectedLoanReturn

open private reached from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
open private columnEquipment from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanReturn

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {F : Barrier}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
  {C δ : ℝ} {G : Housing M d R s₀ C δ} {W : Ports E t}
  {H : HousingTensor G} {P : PortBank W}

/-- The whole closed span of the installed literal record products. -/
def jointColumnSpan (H : HousingTensor G) (P : PortBank W) : Submodule ℂ E.kit.H.E :=
  (Submodule.span ℂ (Set.range (fun a : JointColumn H P => a.vector))).topologicalClosure

/-- The adjoint of the mounted return is an isometry because it uses a unit equipment
vector and the actual involutive record gate. -/
def returnInstall (H : HousingTensor G) (P : PortBank W) (e : E.kit.equipment.E)
    (he : ‖e‖ = 1) : Iso x.H E.kit.H :=
  (returnGate H P).toLinearIsometry.comp ((equipmentInstall E e he).comp x.J.toLinearIsometry)

theorem returnInstall_adjoint_eq (e : E.kit.equipment.E) (he : ‖e‖ = 1) :
    (returnInstall H P e he).toContinuousLinearMap = (mountedReturn H P e he).adjoint := by
  rw [mountedReturn_adjoint]
  rfl

theorem mountedReturn_returnInstall (e : E.kit.equipment.E) (he : ‖e‖ = 1) (v : x.H.E) :
    mountedReturn H P e he (returnInstall H P e he v) = v := by
  have h := (returnInstall H P e he).adjoint_comp_self
  rw [returnInstall_adjoint_eq e he, adjoint_adjoint] at h
  change mountedReturn H P e he ((returnInstall H P e he).toContinuousLinearMap v) = v
  rw [returnInstall_adjoint_eq e he]
  simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun h v

private theorem isometric_extend_norm {X Y Z : Hilbert}
    (U : Iso X Y) (V : Iso X Z) (J₀ : Iso Y Z)
    (hJ₀ : ∀ v w, ⟪V v, J₀ w⟫_ℂ = 0) (z : Y.E) :
    ‖V (U.toContinuousLinearMap.adjoint z) + J₀ (z - U (U.toContinuousLinearMap.adjoint z))‖ = ‖z‖ := by
  let y := U.toContinuousLinearMap.adjoint z
  let r := z - U y
  have hy : U.toContinuousLinearMap.adjoint (U y) = y := DFunLike.congr_fun U.adjoint_comp_self y
  have h : ⟪U y, r⟫_ℂ = 0 := by
    change ⟪U.toContinuousLinearMap y, z - U y⟫_ℂ = 0
    rw [← U.toContinuousLinearMap.adjoint_inner_right, map_sub, hy]
    change ⟪y, y - y⟫_ℂ = 0
    rw [sub_self, inner_zero_right]
  have h₁ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (U y) r h
  have h₂ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (V y) (J₀ r) (hJ₀ y r)
  have hadd : U y + r = z := by dsimp [r]; abel
  rw [hadd, U.norm_map] at h₁
  rw [V.norm_map, J₀.norm_map] at h₂
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [pow_two] using h₂.trans h₁.symm

/-- Extend the physical main installation off the range of the reached
isometry, using a norm-preserving placement in the kernel of the same
mounted read. -/
def returnPut {Y : Hilbert} (U : Iso x.H Y)
    (e : E.kit.equipment.E) (he : ‖e‖ = 1) (J₀ : Iso Y E.kit.H)
    (hJ₀ : ∀ z, mountedReturn H P e he (J₀ z) = 0) : Iso Y E.kit.H where
  toLinearMap := ((returnInstall H P e he).toContinuousLinearMap.comp U.toContinuousLinearMap.adjoint +
    J₀.toContinuousLinearMap.comp (1 - U.toContinuousLinearMap.comp U.toContinuousLinearMap.adjoint)).toLinearMap
  norm_map' z := by
    change ‖returnInstall H P e he (U.toContinuousLinearMap.adjoint z) +
      J₀ (z - U (U.toContinuousLinearMap.adjoint z))‖ = ‖z‖
    apply isometric_extend_norm
    intro v w
    change ⟪(returnInstall H P e he).toContinuousLinearMap v, J₀ w⟫_ℂ = 0
    rw [returnInstall_adjoint_eq e he, ContinuousLinearMap.adjoint_inner_left, hJ₀, inner_zero_right]

theorem returnPut_apply {Y : Hilbert} (U : Iso x.H Y)
    (e : E.kit.equipment.E) (he : ‖e‖ = 1) (J₀ : Iso Y E.kit.H)
    (hJ₀ : ∀ z, mountedReturn H P e he (J₀ z) = 0) (z : Y.E) :
    returnPut U e he J₀ hJ₀ z = returnInstall H P e he (U.toContinuousLinearMap.adjoint z) +
      J₀ (z - U (U.toContinuousLinearMap.adjoint z)) := rfl

theorem mountedReturn_returnPut {Y : Hilbert} (U : Iso x.H Y)
    (e : E.kit.equipment.E) (he : ‖e‖ = 1) (J₀ : Iso Y E.kit.H)
    (hJ₀ : ∀ z, mountedReturn H P e he (J₀ z) = 0) (z : Y.E) :
    mountedReturn H P e he (returnPut U e he J₀ hJ₀ z) = U.toContinuousLinearMap.adjoint z := by
  rw [returnPut_apply, map_add, hJ₀, mountedReturn_returnInstall, add_zero]

private def stockColumn (u : t.Port) (n : ℕ) : JointColumn H P where
  level := none
  armed := false
  number := onePort t u 0 n
  soft := H.softVacuum
  rest := P.blank
  rotor := E.frame.initial

private theorem stockColumn_orthonormal (u : t.Port) :
    Orthonormal ℂ (fun n => (stockColumn (H := H) (P := P) u n).vector) := by
  have hs : ‖H.softVacuum‖ = 1 := by
    rw [← H.softIso.norm_map, H.vacuum]
    exact QG.Cutoffs.vacuumNorm x.C.D
  have hn : ∀ n m : ℕ, onePort t u 0 n = onePort t u 0 m ↔ n = m := by
    intro n m
    constructor
    · intro h
      simpa [onePort] using congrFun (congrFun h u) 0
    · rintro rfl
      rfl
  apply orthonormal_iff_ite.mpr
  intro n m
  rw [QG.Scalar.Records.jointColumn_inner]
  simp [stockColumn, hn, inner_self_eq_norm_sq_to_K, hs, P.blankNorm, E.frame.prepared.1]

private theorem stockColumn_mounted_zero (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (a₀ : JointColumn H P) (hm : e = E.extras.pair (P.sector true true a₀.number a₀.rest) a₀.rotor)
    (u : t.Port) (n : ℕ) :
    mountedReturn H P e he (stockColumn (H := H) (P := P) u n).vector = 0 := by
  rw [mountedReturn_column, show returnedColumn (stockColumn (H := H) (P := P) u n) =
    stockColumn (H := H) (P := P) u n by simp [returnedColumn, stockColumn]]
  rw [hm, columnEquipment, E.extras.inner]
  have hzero := P.separated true true a₀.number false true (onePort t u 0 n)
    a₀.rest P.blank (by simp)
  change (⟪P.sector true true a₀.number a₀.rest, P.sector false true (onePort t u 0 n) P.blank⟫_ℂ *
    ⟪a₀.rotor, E.frame.initial⟫_ℂ) • _ = 0
  rw [hzero, zero_mul, zero_smul]

private theorem exists_separable_isometry {Y Z : Hilbert} [TopologicalSpace.SeparableSpace Y.E]
    (v : ℕ → Z.E) (hv : Orthonormal ℂ v) : Nonempty (Iso Y Z) := by
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℂ Y.E
  let _ : Countable I := QG.Registration.countableBasisIndex b
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat I
  exact ⟨((hv.comp g hg).orthogonalFamily.linearIsometry).comp b.repr.toLinearIsometry⟩

/-- The invisible placement can be made entirely inside literal unarmed record columns, at
countably many distinct occupation numbers of one port. -/
theorem exists_unarmed_return_reserve {Y : Hilbert} [TopologicalSpace.SeparableSpace Y.E]
    (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (a₀ : JointColumn H P) (hm : e = E.extras.pair (P.sector true true a₀.number a₀.rest) a₀.rotor)
    (u : t.Port) :
    ∃ J₀ : Iso Y E.kit.H,
      (∀ z, mountedReturn H P e he (J₀ z) = 0) ∧ (∀ z, J₀ z ∈ jointColumnSpan H P) := by
  let K := (mountedReturn H P e he).ker ⊓ jointColumnSpan H P
  have hc : IsClosed (K : Set E.kit.H.E) :=
    (mountedReturn H P e he).isClosed_ker.inter (Submodule.isClosed_topologicalClosure _)
  let _ : CompleteSpace K := hc.completeSpace_coe
  let Z : Hilbert := { E := K }
  let v (n : ℕ) : Z.E := ⟨(stockColumn (H := H) (P := P) u n).vector,
    stockColumn_mounted_zero e he a₀ hm u n,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)⟩
  have hv : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro n m
    exact orthonormal_iff_ite.mp (stockColumn_orthonormal (H := H) (P := P) u) n m
  obtain ⟨J₁⟩ := exists_separable_isometry (Y := Y) v hv
  let incl : Iso Z E.kit.H := ⟨K.subtype, fun _ => rfl⟩
  exact ⟨incl.comp J₁, fun z => (J₁ z).property.1, fun z => (J₁ z).property.2⟩

/-- The closed ordinary field span of the literal products with both
returned equipment bits up. -/
def returnedFieldSpan (H : HousingTensor G) (P : PortBank W) : Submodule ℂ x.H.E :=
  (Submodule.span ℂ {v | ∃ a : JointColumn H P,
    a.armed = true ∧ loanUp d R a.level = true ∧ x.J.symm a.field = v}).topologicalClosure

section Matched

variable (e : E.kit.equipment.E) (he : ‖e‖ = 1)
  (a₀ : JointColumn H P) (hm : e = E.extras.pair (P.sector true true a₀.number a₀.rest) a₀.rotor)

include hm

/-- Installing a returned field with matching equipment and applying the literal gate lands
in the closed span of literal record kit products. -/
theorem returnInstall_mem_jointColumnSpan {v : x.H.E} (hv : v ∈ returnedFieldSpan H P) :
    returnInstall H P e he v ∈ jointColumnSpan H P := by
  let V := (returnInstall H P e he).toContinuousLinearMap
  apply (Submodule.topologicalClosure_minimal _ (t := (jointColumnSpan H P).comap V.toLinearMap) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage V.continuous)) hv
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, hl, rfl⟩
  let a' := { a with number := a₀.number, rest := a₀.rest, rotor := a₀.rotor }
  change returnGate H P (equipmentInstall E e he (x.J (x.J.symm a.field))) ∈ jointColumnSpan H P
  rw [x.J.apply_symm_apply, equipmentInstall_apply]
  have hpair : E.placed (E.kit.split.pair a.field e) = a'.vector := by
    rw [hm, JointColumn.vector]
    change _ = E.placed (E.kit.split.pair a.field (E.extras.pair
      (P.sector a.armed (loanUp d R a.level) a₀.number a₀.rest) a₀.rotor))
    rw [ha, hl]
  rw [hpair, returnGate_apply, ← returnedColumn_vector]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)

/-- On the closed literal kit span, the mounted read can keep only the
ordinary fields of the returned products with both bits up. -/
theorem mountedReturn_mem_returnedFieldSpan {u : E.kit.H.E} (hu : u ∈ jointColumnSpan H P) :
    mountedReturn H P e he u ∈ returnedFieldSpan H P := by
  let A := mountedReturn H P e he
  apply (Submodule.topologicalClosure_minimal _ (t := (returnedFieldSpan H P).comap A.toLinearMap) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage A.continuous)) hu
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  change A a.vector ∈ returnedFieldSpan H P
  rw [show A = mountedReturn H P e he from rfl, mountedReturn_column]
  let a' := returnedColumn a
  by_cases h : a'.armed = true ∧ loanUp d R a'.level = true
  · exact (returnedFieldSpan H P).smul_mem _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a', h.1, h.2, rfl⟩))
  · have hd : (true, true, a₀.number) ≠ (a'.armed, loanUp d R a'.level, a'.number) := by
      intro heq
      exact h ⟨(congrArg Prod.fst heq).symm,
        (congrArg (fun q : Bool × Bool × PortOccupations t => q.2.1) heq).symm⟩
    have hzero := P.separated true true a₀.number a'.armed (loanUp d R a'.level)
      a'.number a₀.rest a'.rest hd
    change ⟪e, columnEquipment a'⟫_ℂ • x.J.symm a'.field ∈ returnedFieldSpan H P
    rw [hm, columnEquipment, E.extras.inner, hzero, zero_mul, zero_smul]
    exact (returnedFieldSpan H P).zero_mem

/-- The chosen reserve is in the closed kit span. For this extension
placement in that span is equivalent to placement of its mounted read
in the returned field span. -/
theorem returnPut_mem_jointColumnSpan_iff {Y : Hilbert} (U : Iso x.H Y)
    (J₀ : Iso Y E.kit.H) (hJ₀ : ∀ z, mountedReturn H P e he (J₀ z) = 0)
    (hSpan : ∀ z, J₀ z ∈ jointColumnSpan H P) (z : Y.E) :
    returnPut U e he J₀ hJ₀ z ∈ jointColumnSpan H P ↔
      U.toContinuousLinearMap.adjoint z ∈ returnedFieldSpan H P := by
  constructor
  · intro hz
    rw [← mountedReturn_returnPut U e he J₀ hJ₀ z]
    exact mountedReturn_mem_returnedFieldSpan e he a₀ hm hz
  · intro hz
    rw [returnPut_apply]
    exact (jointColumnSpan H P).add_mem (returnInstall_mem_jointColumnSpan e he a₀ hm hz) (hSpan _)

end Matched

section Reached

variable {w : Field x} {J : ℝ} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} [TopologicalSpace.SeparableSpace (ReachedPositiveAnalysis.Carrier a R)]
  (e : E.kit.equipment.E) (he : ‖e‖ = 1) (S : OnInputs a) (i l : Bool) (ε : ℝ)

private theorem successfulReturn_apply_reached (z : (ReachedCarrier (a := a) (R := R)).E) :
    successfulReturn (R := R) S i l ε z =
      (reached (R := R) S).toContinuousLinearMap.adjoint (success i l ε z) :=
  DFunLike.congr_fun (ReachedStoppedCriterion.successfulAnalysis_adjoint (R := R) (i := i)
    (l := l) (ε := ε) S) z

/-- The installation calibrated against the actual successful return, using the successful
event already present in the contract. -/
theorem calibratedReturn_returnPut (J₀ : Iso (ReachedCarrier (a := a) (R := R)) E.kit.H)
    (hJ₀ : ∀ z, mountedReturn H P e he (J₀ z) = 0) :
    CalibratedReturn (H := H) (P := P) e he S i l ε (returnPut (reached (R := R) S) e he J₀ hJ₀) := by
  intro z
  rw [mountedReturn_returnPut, successfulReturn_apply_reached]

/-- A single isometry both calibrates the original successful event and
gives the exact placement criterion for its successful inputs. -/
theorem exists_calibratedReturn_placement
    (a₀ : JointColumn H P) (hm : e = E.extras.pair (P.sector true true a₀.number a₀.rest) a₀.rotor)
    (hR : 0 < R) :
    ∃ put : Iso (ReachedCarrier (a := a) (R := R)) E.kit.H,
      CalibratedReturn (H := H) (P := P) e he S i l ε put ∧
        ∀ z, put (success i l ε z) ∈ jointColumnSpan H P ↔
          successfulReturn (R := R) S i l ε z ∈ returnedFieldSpan H P := by
  have hτ : 0 < τ₀ d := by
    unfold τ₀
    have hδ := d.positive.2.1
    have hv := d.positive.2.2.2.2.1.1
    positivity
  have hrounds : 0 < t.rounds :=
    (Nat.ceil_pos.mpr (div_pos (mul_pos (sub_pos.mpr t.solution.1) (pow_pos hR 2)) hτ)).trans_le
      t.floorRounds
  let u : t.Port := ⟨0, Nat.mul_pos t.nonempty hrounds⟩
  obtain ⟨J₀, hJ₀, hSpan⟩ :=
    exists_unarmed_return_reserve (Y := ReachedCarrier (a := a) (R := R)) e he a₀ hm u
  refine ⟨returnPut (reached (R := R) S) e he J₀ hJ₀,
    calibratedReturn_returnPut e he S i l ε J₀ hJ₀, ?_⟩
  intro z
  rw [successfulReturn_apply_reached]
  exact returnPut_mem_jointColumnSpan_iff e he a₀ hm (reached (R := R) S) J₀ hJ₀ hSpan _

/-- For a selected physical installation, calibration is exactly agreement
with the constructed placement modulo the mounted kernel, on the
original successful inputs. -/
theorem calibratedReturn_iff_sub_mem_mountedReturn_ker
    (put : Iso (ReachedCarrier (a := a) (R := R)) E.kit.H)
    (J₀ : Iso (ReachedCarrier (a := a) (R := R)) E.kit.H)
    (hJ₀ : ∀ z, mountedReturn H P e he (J₀ z) = 0) :
    CalibratedReturn (H := H) (P := P) e he S i l ε put ↔
      ∀ z, put (success i l ε z) - returnPut (reached (R := R) S) e he J₀ hJ₀ (success i l ε z)
        ∈ (mountedReturn H P e he).ker := by
  unfold CalibratedReturn
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
  refine forall_congr' fun z => ?_
  rw [calibratedReturn_returnPut e he S i l ε J₀ hJ₀ z]

end Reached

end QG.Scalar.Microscopic.ProtectedLoanReturn
