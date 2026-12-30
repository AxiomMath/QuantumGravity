import QG.Scalar.BlackHoles.Binding.Occupation.NativeSpatialRead
import QG.Scalar.BlackHoles.Binding.Occupation.NativeSpare
import QG.Scalar.BlackHoles.Binding.Receipts.Entrance

/-! A fixed, age-independent code recovering the original physical analysis.
A second infinite family of true high-number modes remains unused at each key. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding LineFibre analyse analysed bandProject blockVector
open QG.Canonical.BH (LineFibre analyse analysed bandProject blockVector)
open QG.Canonical.ClockEntry (originalJoined)
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn (ReleaseIndex CompletedInput)
open QG.Scalar.Microscopic.ReleasedClockResolution
open QG.Scalar.Microscopic.ClockAnalysisDilation (Keys positiveAges positiveAges_measurable)

namespace QG.Scalar.Binding.NativePhysicalCode

open private mem_orthogonal_span_of from QG.Scalar.BlackHoles.Binding.Receipts.Entrance
open private nativeFibreSeparable from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibreCode
open private exists_separable_isometry from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanCalibration

private theorem adjoin_orthogonal_dense {H K : Hilbert} (A : H.E →ₗ[ℂ] K.E) :
    DenseRange (A.coprod A.rangeᗮ.subtype) := by
  let U := A.coprod A.rangeᗮ.subtype
  change Dense (U.range : Set K.E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.orthogonal_closure]
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have he : v ∈ A.rangeᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨z,rfl⟩
    exact (Submodule.mem_orthogonal _ _).mp hv _ ⟨(z,0), by simp [U]⟩
  have h := (Submodule.mem_orthogonal _ _).mp hv v
    ⟨(0,⟨v,he⟩), by simp [U]⟩
  exact inner_self_eq_zero.mp h

private theorem extend_with_spares {H K : Hilbert} (A : H.E →ₗ[ℂ] K.E)
    (T : H.E →ₗ[ℂ] H.E) (hAT : ∀ v, ‖A v‖ = ‖T v‖)
    (e : ℕ → H.E) (he : Orthonormal ℂ e) (heT : ∀ n v, ⟪e n,T v⟫_ℂ = 0) :
    ∃ U : K.E →ₗᵢ[ℂ] H.E, (∀ v, U (A v) = T v) ∧
      ∃ s : ℕ → H.E, Orthonormal ℂ s ∧ ∀ n v, ⟪s n, U v⟫_ℂ = 0 := by
  let s (n : ℕ) := e (2*n + 1)
  let W := (Submodule.span ℂ (Set.range s))ᗮ
  have hT (v : H.E) : T v ∈ W := by
    apply mem_orthogonal_span_of
    rintro _ ⟨n,rfl⟩
    exact heT _ _
  let R := W ⊓ T.rangeᗮ
  have hR (n : ℕ) : e (2*n) ∈ R := by
    constructor
    · apply mem_orthogonal_span_of
      rintro _ ⟨m,rfl⟩
      rw [show s m = e (2*m+1) from rfl, orthonormal_iff_ite.mp he,
        ite_eq_right (show 2*m+1 ≠ 2*n by omega)]
    · apply (Submodule.mem_orthogonal _ _).mpr
      rintro _ ⟨z,rfl⟩
      exact inner_eq_zero_symm.mp (heT _ _)
  have hclosed : IsClosed (R : Set H.E) :=
    (Submodule.isClosed_orthogonal _).inter (Submodule.isClosed_orthogonal _)
  let _ : CompleteSpace R := hclosed.completeSpace_coe
  let Z : Hilbert := { E := R }
  let Y : Hilbert := { E := A.rangeᗮ }
  let even (n : ℕ) : Z.E := ⟨e (2*n),hR n⟩
  have hEven : Orthonormal ℂ even := by
    apply orthonormal_iff_ite.mpr
    intro n m
    exact orthonormal_iff_ite.mp (he.comp (fun n => 2*n) (by intro n m h; dsimp at h; omega)) n m
  obtain ⟨V⟩ := exists_separable_isometry (Y := Y) even hEven
  let L := A.coprod A.rangeᗮ.subtype
  let M : (H.E × A.rangeᗮ) →ₗ[ℂ] H.E := T.coprod (R.subtype.comp V.toLinearMap)
  let N := M.codRestrict W (fun p => W.add_mem (hT p.1) (V p.2).property.1)
  have hnorm (p : H.E × A.rangeᗮ) : ‖N p‖ = ‖L p‖ := by
    have hL : ⟪A p.1,p.2.val⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp p.2.property _ ⟨_,rfl⟩
    have hM : ⟪T p.1,(V p.2).val⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (V p.2).property.2 _ ⟨_,rfl⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖T p.1 + (V p.2).val‖ ^ 2 = ‖A p.1 + p.2.val‖ ^ 2
    have hm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hM
    have hl := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hL
    simp only [← pow_two] at hm hl
    rw [hm, hl, hAT]
    exact congrArg (fun a => ‖T p.1‖ ^ 2 + a ^ 2) (V.norm_map p.2)
  have hd : DenseRange L := adjoin_orthogonal_dense A
  let U := N.extendOfIsometry hd hnorm
  refine ⟨W.subtypeₗᵢ.comp U, ?_, s, he.comp (fun n => 2*n+1) (by intro n m h; dsimp at h; omega), ?_⟩
  · intro v
    have hU : U (L (v,0)) = N (v,0) := LinearMap.extendOfIsometry_eq N hd hnorm (v,0)
    have hv : L (v,0) = A v := by simp [L]
    change (U (A v)).val = T v
    rw [← hv, hU]
    change M (v,0) = T v
    simp [M]
  · intro n v
    exact (Submodule.mem_orthogonal _ _).mp (U v).property _ (Submodule.subset_span ⟨n,rfl⟩)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

variable [SFinite (a.released.placement (r j)).labelMeasure]

private theorem key_inverse (S : OnInputs a) (hj : B.clock.s.floor ≤ j)
    (D : Body.Reserve B.H) (k : Keys B j) :
    ∃ U : NativeFibre a k →ₗᵢ[ℂ] x.H.E,
      (∀ v : x.H.E, ∀ q : NativeFibre a k, q =ᵐ[nativeFibreMeasure a k]
        a.released.spatial.full j k.val.1 k.val.2
          (analyse B.clock B.Y.Z j k.val.1 k.val.2 v) →
        U q = analyse B.clock B.Y.Z j k.val.1 k.val.2 v) ∧
      ∃ s : ℕ → x.H.E, Orthonormal ℂ s ∧ ∀ n v, ⟪s n, U v⟫_ℂ = 0 := by
  let T := (analyse B.clock B.Y.Z j k.val.1 k.val.2).toLinearMap
  choose g hg hnorm using NativeKeyRead.exists_spatial S hj k
  let A : x.H.E →ₗ[ℂ] NativeFibre a k :=
    { toFun := g
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hg (u+v), hg u, hg v, Lp.coeFn_add (g u) (g v)] with p hp hu hv ha
        change g (u+v) p = (g u + g v) p
        rw [ha, hp, Pi.add_apply, hu, hv, map_add, map_add, Pi.add_apply]
      map_smul' := by
        intro r v
        apply Lp.ext
        filter_upwards [hg (r • v), hg v, Lp.coeFn_smul r (g v)] with p hp hv ha
        change g (r • v) p = (r • g v) p
        rw [ha, hp, Pi.smul_apply, hv, map_smul, map_smul, Pi.smul_apply] }
  let _ := nativeFibreSeparable (a := a) k
  let K : Hilbert := { E := NativeFibre a k }
  obtain ⟨e, he, heT⟩ := NativeSpare.nativeSpare B D k.val.1
  obtain ⟨U, hU, hs⟩ := extend_with_spares (H := x.H) (K := K) A T hnorm e he
    (fun n v => heT n j k.val.2 v)
  refine ⟨U, ?_, hs⟩
  intro v q hq
  have h : q = A v := Lp.ext (hq.trans (hg v).symm)
  rw [h]
  exact hU v

/-- An actual fixed multiplicity coding for the original input at every late age.
The complement of every key image contains an infinite orthonormal family. -/
theorem exists_code (S : OnInputs a) (hj : B.clock.s.floor ≤ j) (D : Body.Reserve B.H) :
    ∃ code : NativeCode a j, OriginalNativeReadComparison (hj := hj) code ∧
      ∀ k, ∃ s : ℕ → x.H.E, Orthonormal ℂ s ∧ ∀ n v, ⟪s n, code k v⟫_ℂ = 0 := by
  choose code hInv hs using key_inverse S hj D
  refine ⟨code, (originalNativeReadComparison_iff_fibres code).mpr ?_, hs⟩
  intro v y hy k
  filter_upwards [NativeKeyRead.initial_spatial a hj v hy k] with u hu
  let s := clockSpeed B.clock.s j
  let z := B.clock.data.C.bounded (forward 1 (-u)) (y (s*u))
  have hU : analysed B.clock B.Y.Z j k.val.1 k.val.2 y u =
      analyse B.clock B.Y.Z j k.val.1 k.val.2 (Real.sqrt s • z) :=
    (LinearMapClass.map_smul_of_tower _ _ _).symm
  rw [hU] at hu ⊢
  exact hInv k _ _ hu

end QG.Scalar.Binding.NativePhysicalCode
