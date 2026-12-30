import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPositiveExtension

/-! The cutoff part of the unused store is exactly the physical reserve. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open private cut cutProject cut_commutes_left from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private lateIso from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private appliedBlockProjection pullLeftProject from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

private abbrev D (B : QG.Canonical.BH.System w f J F) (j : ℕ) := cut (B := B) j
private abbrev N := (B.clockEntry.reversal j hj).negativeJoined
private abbrev V (B : QG.Canonical.BH.System w f J F) (j : ℕ) := (lateIso B.clock j).toContinuousLinearMap
private abbrev S (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) := (a.released.completed j hj).store

private theorem negative_sq (u : (B.clock.H j).E) :
    N (hj := hj) (N (hj := hj) u) = N (hj := hj) u := by
  let K := B.clockEntry.reversal j hj
  exact DFunLike.congr_fun (pullLeftProject (B.clock.join j) K.negativeProjection).2 u

private theorem sourceCommute :
    Commute (D B j) (N (hj := hj)) :=
  cut_commutes_left (B := B) j (B.clockEntry.reversal j hj).negative

include hj in
private theorem apply_signedPositive (z : x.H.E) :
    signedLateProjection B true j z = (V B j) ((D B j) ((V B j).adjoint z)) := by
  unfold signedLateProjection appliedBlockProjection
  rw [ite_eq_left hj]
  rfl

private theorem orthogonal_iff_read_zero (z : x.H.E) :
    z ∈ (nativePhysicalEmbedding (a := a) (hj := hj)).toLinearMap.rangeᗮ ↔
      lateRead a hj ((V B j).adjoint z) = 0 := by
  rw [Submodule.mem_orthogonal]
  have he (g : LateRange a hj) :
      ⟪nativePhysicalEmbedding g, z⟫_ℂ = ⟪g.val, lateRead a hj ((V B j).adjoint z)⟫_ℂ := by
    change ⟪(V B j) ((lateRead a hj).adjoint g.val), z⟫_ℂ = _
    rw [← (V B j).adjoint_inner_right, (lateRead a hj).adjoint_inner_left]
  constructor
  · intro h
    let v := (V B j).adjoint z
    let g : LateRange a hj := ⟨lateRead a hj v, v, rfl⟩
    have h' := h (nativePhysicalEmbedding g) ⟨g,rfl⟩
    rw [he] at h'
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp h'
  · rintro h _ ⟨g,rfl⟩
    change ⟪nativePhysicalEmbedding g, z⟫_ℂ = 0
    rw [he, h, inner_zero_right]

/-- The literal physical reserve is the cutoff unused left multiplicity. -/
theorem physicalPositiveReserve_iff_unused (z : x.H.E) :
    z ∈ physicalPositiveReserve a hj ↔
      signedLateProjection B true j z = z ∧ N (hj := hj) ((V B j).adjoint z) = (V B j).adjoint z := by
  change (z ∈ PhysicalPositive B j ∧
    z ∈ (nativePhysicalEmbedding (a := a) (hj := hj)).toLinearMap.rangeᗮ) ↔ _
  rw [mem_physicalPositive, orthogonal_iff_read_zero]
  apply and_congr_right
  intro hz
  have hd : (D B j) ((V B j).adjoint z) = (V B j).adjoint z := by
    rw [apply_signedPositive (hj := hj)] at hz
    have h := congrArg (V B j).adjoint hz
    rwa [show (V B j).adjoint ((V B j) ((D B j) ((V B j).adjoint z))) = (D B j) ((V B j).adjoint z) from adjointIso _ _] at h
  rw [← norm_eq_zero, lateRead_norm]
  change ‖(1 - N (hj := hj)) ((D B j) ((V B j).adjoint z))‖ = 0 ↔ _
  rw [hd, sub_apply, one_apply_eq_self, norm_eq_zero, sub_eq_zero, eq_comm]

private theorem store_absorbs_negative (u : (B.clock.H j).E) :
    S a hj (N (hj := hj) u) = S a hj u := by
  have hn : N (hj := hj) (N (hj := hj) u - u) = 0 := by
    rw [map_sub, negative_sq, sub_self]
  have hs : ‖S a hj (N (hj := hj) u - u)‖ = 0 := by
    rw [(a.released.completed j hj).unusedNorm, hn, norm_zero]
  exact sub_eq_zero.mp (by simpa only [map_sub] using norm_eq_zero.mp hs)

/-- The unused store restricted by the actual clock-line cutoff. -/
def cutoffUnusedStore (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) :
    Submodule ℂ (a.released.completed j hj).unused.E :=
  ((S a hj).comp (D B j)).toLinearMap.range

private def storeRead : physicalPositiveReserve a hj →ₗᵢ[ℂ] cutoffUnusedStore a hj where
  toFun z := ⟨(S a hj) ((V B j).adjoint z.val), by
    have hz := (physicalPositiveReserve_iff_unused z.val).mp z.property
    use (V B j).adjoint z.val
    change S a hj (D B j ((V B j).adjoint z.val)) = S a hj ((V B j).adjoint z.val)
    have he := congrArg (V B j).adjoint ((apply_signedPositive (hj := hj) z.val).symm.trans hz.1)
    rw [show (V B j).adjoint ((V B j) ((D B j) ((V B j).adjoint z.val))) = (D B j) ((V B j).adjoint z.val) from adjointIso _ _] at he
    exact congrArg (S a hj) he⟩
  map_add' z y := Subtype.ext (by
    change (S a hj) ((V B j).adjoint (z.val + y.val)) = (S a hj) ((V B j).adjoint z.val) + (S a hj) ((V B j).adjoint y.val)
    rw [map_add, map_add])
  map_smul' k z := Subtype.ext (by
    change (S a hj) ((V B j).adjoint (k • z.val)) = k • (S a hj) ((V B j).adjoint z.val)
    rw [map_smul, map_smul])
  norm_map' z := by
    have hz := (physicalPositiveReserve_iff_unused z.val).mp z.property
    have he := (apply_signedPositive (hj := hj) z.val).symm.trans hz.1
    have hd := congrArg (V B j).adjoint he
    rw [show (V B j).adjoint ((V B j) ((D B j) ((V B j).adjoint z.val))) = (D B j) ((V B j).adjoint z.val) from adjointIso _ _] at hd
    change ‖(S a hj) ((V B j).adjoint z.val)‖ = ‖z.val‖
    rw [(a.released.completed j hj).unusedNorm, hz.2]
    calc
      ‖(V B j).adjoint z.val‖ = ‖V B j ((V B j).adjoint z.val)‖ :=
        ((lateIso B.clock j).norm_map _).symm
      _ = ‖z.val‖ := congrArg norm ((congrArg (V B j) hd).symm.trans he)

private theorem storeRead_surjective : Function.Surjective (storeRead (a := a) (hj := hj)) := by
  intro y
  obtain ⟨u,hu⟩ := y.property
  let v := N (hj := hj) ((D B j) u)
  have hd : (D B j) v = v := by
    change (D B j) (N (hj := hj) ((D B j) u)) = _
    rw [show (D B j) (N (hj := hj) ((D B j) u)) = N (hj := hj) ((D B j) ((D B j) u)) from
      DFunLike.congr_fun (sourceCommute (hj := hj)).eq ((D B j) u)]
    exact congrArg _ (DFunLike.congr_fun (cutProject (B := B) j).isIdempotentElem.eq u)
  have hv : (V B j) v ∈ physicalPositiveReserve a hj := by
    apply (physicalPositiveReserve_iff_unused _).mpr
    rw [apply_signedPositive (hj := hj), show (V B j).adjoint ((V B j) v) = v from adjointIso _ _, hd]
    exact ⟨rfl,negative_sq _⟩
  refine ⟨⟨(V B j) v,hv⟩,Subtype.ext ?_⟩
  change (S a hj) ((V B j).adjoint ((V B j) v)) = y.val
  rw [show (V B j).adjoint ((V B j) v) = v from adjointIso _ _, show v = N (hj := hj) ((D B j) u) from rfl,
    store_absorbs_negative]
  exact hu

/-- The stored coefficient is a unitary onto exactly the cutoff unused store. -/
def physicalReserveToStore : physicalPositiveReserve a hj ≃ₗᵢ[ℂ] cutoffUnusedStore a hj :=
  LinearIsometryEquiv.ofSurjective storeRead storeRead_surjective

theorem physicalReserveToStore_apply (z : physicalPositiveReserve a hj) :
    (physicalReserveToStore z).val = (S a hj) ((V B j).adjoint z.val) := rfl

variable [SFinite (a.released.placement (r j)).labelMeasure]

/-- The remaining reserve comparison has the same content whether its physical target is
presented directly or through the cutoff unused store. -/
def reserveFillThroughStore (code : NativeCode a j) (hKeys : NativeKeySupport a hj) :
    PositiveReserveFill code hKeys ≃
      (packedPositiveReserve code hKeys ≃ₗᵢ[ℂ] cutoffUnusedStore a hj) where
  toFun U := U.trans physicalReserveToStore
  invFun U := U.trans physicalReserveToStore.symm
  left_inv U := by ext z; simp
  right_inv U := by ext z; simp

end QG.Scalar.Microscopic.ReleasedClockResolution
