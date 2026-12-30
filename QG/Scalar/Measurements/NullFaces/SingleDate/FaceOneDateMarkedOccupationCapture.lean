import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOccupationCapture
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedPositionRead
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPositionTensorModel
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingFixedDegreeRead

/-! The same one-particle projection on the literal marked position sectors. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Boson Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureHardExterior (tensorPower tensorPower_project)
open QG.Scalar.Binding.PressureSymmetricCounts (tensorPower_orderedProduct)
open QG.Scalar.Binding.PressureFillingTensorRead (positionHilbert productWave)
open QG.Scalar.Binding.PressureFillingPositionTensorModel (model equivalence equivalence_productWave vacuum productWave_total)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (PositionSector read)
open QG.Scalar.Binding.PressureFillingClosedTensorRead (Band BandWord positionClosure positionSynthesis
  workingBand read_mem_workingBand)
open QG.Scalar.Binding.PressureFillingFixedDegreeRead (read_norm_eq_of_wave_off)
open QG.Scalar.Binding.MovingBlockSymmetrization (assemble)
open QG.Canonical.ReserveFibre (symmetrization)
open private oneDateAppend_word oneDatePerm_word from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedChart
open private dialAmbientPerm from QG.Scalar.Laboratory.Dials.DialOrderedPermutations
open private positionAmp from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization

/-- Transport the same one-particle operator on every ordered leg back to
the literal product position space. -/
def oneDatePositionPower (P : Op positionHilbert) (n : ℕ) :
    PositionSector n →L[ℂ] PositionSector n :=
  (equivalence n).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((tensorPower model P n).comp (equivalence n).toLinearIsometry.toContinuousLinearMap)

theorem oneDatePositionPower_product (P : Op positionHilbert) (n : ℕ)
    (f : Fin n → positionHilbert.E) :
    oneDatePositionPower P n (productWave f) = productWave (P ∘ f) := by
  apply (equivalence n).injective
  change (equivalence n) ((equivalence n).symm
    (tensorPower model P n (equivalence n (productWave f)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, equivalence_productWave,
    equivalence_productWave, tensorPower_orderedProduct]

private theorem positionProduct_append {n m : ℕ}
    (f : Fin n → positionHilbert.E) (g : Fin m → positionHilbert.E) :
    oneDateAppend (productWave f) (productWave g) = productWave (Fin.append f g) := by
  apply oneDateAppend_word
  · intro j
    exact congrArg positionAmp (Fin.append_left f g j)
  · intro j
    exact congrArg positionAmp (Fin.append_right f g j)

private theorem positionProduct_perm {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Fin n → positionHilbert.E) :
    dialAmbientPerm π (productWave f) = productWave (f ∘ π.symm) :=
  oneDatePerm_word _ _ _

/-- The same projected list acts separately on the ordered blocks, including
a correlated marker and any additional occupied block. -/
theorem oneDatePositionPower_append (P : Op positionHilbert) {n m : ℕ}
    (u : PositionSector n) (v : PositionSector m) :
    oneDatePositionPower P (n+m) (oneDateAppend u v) =
      oneDateAppend (oneDatePositionPower P n u) (oneDatePositionPower P m v) := by
  let F := (oneDatePositionPower P (n+m)).comp (oneDateAppendLeft v)
  let G := (oneDateAppendLeft (oneDatePositionPower P m v)).comp (oneDatePositionPower P n)
  change F u = G u
  refine congrFun (congrArg DFunLike.coe (onTotal (productWave_total n) ?_ : F = G)) u
  intro f
  let F' := (oneDatePositionPower P (n+m)).comp (oneDateAppendRight (productWave f))
  let G' := (oneDateAppendRight (oneDatePositionPower P n (productWave f))).comp
    (oneDatePositionPower P m)
  change F' v = G' v
  refine congrFun (congrArg DFunLike.coe (onTotal (productWave_total m) ?_ : F' = G')) v
  intro g
  change oneDatePositionPower P (n+m) (oneDateAppend (productWave f) (productWave g)) =
    oneDateAppend (oneDatePositionPower P n (productWave f))
      (oneDatePositionPower P m (productWave g))
  simp only [positionProduct_append, oneDatePositionPower_product]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp [Function.comp_apply]

/-- The same occupied list captures an additional block with its own norm
residual. Each block may be internally correlated. -/
theorem oneDatePositionPower_append_rejected_le {Q : Op positionHilbert}
    (hQ : IsStarProjection Q) {n m : ℕ} (u : PositionSector n) (v : PositionSector m) :
    ‖oneDateAppend u v - oneDatePositionPower Q (n+m) (oneDateAppend u v)‖ ≤
      ‖u - oneDatePositionPower Q n u‖ * ‖v‖ +
        ‖u‖ * ‖v - oneDatePositionPower Q m v‖ := by
  let u' := oneDatePositionPower Q n u
  let v' := oneDatePositionPower Q m v
  have hNorm : ‖u'‖ ≤ ‖u‖ := by
    change ‖(equivalence n).symm (tensorPower model Q n (equivalence n u))‖ ≤ ‖u‖
    rw [(equivalence n).symm.norm_map, ← (equivalence n).norm_map u]
    simpa only [one_mul] using (tensorPower model Q n).le_of_opNorm_le
      (tensorPower_project model hQ n).norm_le (equivalence n u)
  rw [oneDatePositionPower_append]
  change ‖oneDateAppend u v - oneDateAppend u' v'‖ ≤ _
  have hDecomp : oneDateAppend u v - oneDateAppend u' v' =
      oneDateAppend (u-u') v + oneDateAppend u' (v-v') := by
    rw [show oneDateAppend (u-u') v = oneDateAppend u v - oneDateAppend u' v from
      (oneDateAppendLeft v).map_sub u u',
      show oneDateAppend u' (v-v') = oneDateAppend u' v - oneDateAppend u' v' from
        (oneDateAppendRight u').map_sub v v']
    abel
  rw [hDecomp]
  refine (norm_add_le _ _).trans ?_
  rw [oneDateAppend_norm, oneDateAppend_norm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

private theorem oneDatePositionPower_perm (P : Op positionHilbert) {n : ℕ}
    (π : Equiv.Perm (Fin n)) (v : PositionSector n) :
    oneDatePositionPower P n (dialAmbientPerm π v) = dialAmbientPerm π (oneDatePositionPower P n v) := by
  let F := (oneDatePositionPower P n).comp (dialAmbientPerm π)
  let G := (dialAmbientPerm π).comp (oneDatePositionPower P n)
  change F v = G v
  refine congrFun (congrArg DFunLike.coe (onTotal (productWave_total n) ?_ : F = G)) v
  intro f
  change oneDatePositionPower P n (dialAmbientPerm π (productWave f)) =
    dialAmbientPerm π (oneDatePositionPower P n (productWave f))
  simp only [positionProduct_perm, oneDatePositionPower_product]
  rfl

/-- The same one-particle projection commutes with the physical bosonic average. -/
theorem oneDatePositionPower_symmetrize (P : Op positionHilbert) (n : ℕ)
    (v : PositionSector n) :
    oneDatePositionPower P n (oneDatePositionSymmetrize n v) =
      oneDatePositionSymmetrize n (oneDatePositionPower P n v) := by
  simp only [oneDatePositionSymmetrize, smul_apply, sum_apply, map_smul, map_sum,
    oneDatePositionPower_perm]

private theorem positionClosure_map {B C : Band} {n m : ℕ}
    (F : PositionSector n →L[ℂ] PositionSector m)
    (h : ∀ f : BandWord B n, F (productWave (fun j => f j)) ∈ positionClosure C m)
    {v : PositionSector n} (hv : v ∈ positionClosure B n) : F v ∈ positionClosure C m := by
  apply closure_minimal (t := {v | F v ∈ positionClosure C m}) _
    ((LinearMap.range (positionSynthesis C m)).isClosed_topologicalClosure.preimage F.continuous) hv
  rintro _ ⟨q, rfl⟩
  change F (positionSynthesis B n q) ∈ positionClosure C m
  simp only [positionSynthesis, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h j)

private theorem positionProduct_mem {B : Band} {n : ℕ} (f : BandWord B n) :
    productWave (fun j => f j) ∈ positionClosure B n := by
  apply (LinearMap.range (positionSynthesis B n)).le_topologicalClosure
  exact ⟨Finsupp.single f 1, by simp [positionSynthesis]⟩

theorem oneDateAppend_mem_positionClosure {B : Band} {n m : ℕ}
    {u : PositionSector n} {v : PositionSector m}
    (hu : u ∈ positionClosure B n) (hv : v ∈ positionClosure B m) :
    oneDateAppend u v ∈ positionClosure B (n+m) := by
  refine positionClosure_map (oneDateAppendLeft v) (fun f => ?_) hu
  refine positionClosure_map (oneDateAppendRight (productWave (fun j => f j))) (fun g => ?_) hv
  change oneDateAppend (productWave (fun j => f j)) (productWave (fun j => g j)) ∈ _
  rw [positionProduct_append]
  convert positionProduct_mem (Fin.append f g) using 2
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

theorem oneDateSymmetrize_mem_positionClosure {B : Band} {n : ℕ}
    {v : PositionSector n} (hv : v ∈ positionClosure B n) :
    oneDatePositionSymmetrize n v ∈ positionClosure B n := by
  simp only [oneDatePositionSymmetrize, smul_apply, sum_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro π _
  refine positionClosure_map (dialAmbientPerm π) (fun f => ?_) hv
  rw [positionProduct_perm]
  exact positionProduct_mem (f ∘ π.symm)

theorem oneDatePositionPower_mem_positionClosure (P : Op positionHilbert) (B : Band)
    (hP : ∀ v, P v ∈ B) (n : ℕ) (v : PositionSector n) :
    oneDatePositionPower P n v ∈ positionClosure B n := by
  refine positionClosure_map (B := Set.univ) (oneDatePositionPower P n) ?_ ?_
  · intro f
    rw [oneDatePositionPower_product]
    exact positionProduct_mem (fun j => ⟨P (f j), hP (f j)⟩)
  · change v ∈ closure (LinearMap.range (positionSynthesis Set.univ n) : Set _)
    apply closure_mono (t := (LinearMap.range (positionSynthesis Set.univ n) : Set _)) _
      ((totalSpan _).mp (productWave_total n) v)
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact ⟨Finsupp.single (fun j => ⟨f j, trivial⟩) 1, by simp [positionSynthesis]⟩

/-- Exact capture of the whole closed product sector follows from fixing its
one-particle generators. -/
theorem oneDatePositionPower_fixed (Q : Op positionHilbert) (B : Band)
    (hQ : ∀ v ∈ B, Q v = v) {n : ℕ} {v : PositionSector n} (hv : v ∈ positionClosure B n) :
    oneDatePositionPower Q n v = v := by
  apply closure_minimal (t := {v | oneDatePositionPower Q n v = v}) _
    (isClosed_eq (oneDatePositionPower Q n).continuous continuous_id) hv
  rintro _ ⟨q, rfl⟩
  change oneDatePositionPower Q n (positionSynthesis B n q) = positionSynthesis B n q
  simp only [positionSynthesis, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    oneDatePositionPower_product]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 2
  exact funext fun i => hQ (f i) (f i).property

/-- Physical input to the common working band, for the literal marked
wave and its original two blocks in the same position chart. -/
theorem oneDateMarked_read_mem_workingBand {c : Constants} (x : Realized c)
    {a K l u : ℝ} (ha : 0 < a) (hK : 0 < K) {n : ℕ} (f marker w : x.H.E)
    (hw : x.F.wave (n+3) w =ᵐ[volume] assemble (n := n) (h := 0) (l := 3)
      (addSlot (x.F.wave n f) (x.F.wave 3 marker)))
    (hf : ∀ᵐ k : Shell n ∂volume, ∀ σ : Spins n, x.F.wave n f k σ ≠ 0 →
      ∀ j, ‖(a / K) • k j‖ ∈ Icc l u)
    (hm : ∀ᵐ k : Shell 3 ∂volume, ∀ σ : Spins 3, x.F.wave 3 marker k σ ≠ 0 →
      ∀ j, ‖(a / K) • k j‖ ∈ Icc l u) :
    read x ha (n+3) w ∈ positionClosure (workingBand K l u) (n+3) := by
  rw [oneDateMarked_read x ha f marker w hw]
  exact Submodule.smul_mem _ _ (oneDateSymmetrize_mem_positionClosure
    (oneDateAppend_mem_positionClosure (read_mem_workingBand x ha hK n f hf)
      (read_mem_workingBand x ha hK 3 marker hm)))

/-- The literal coherent marked wave has one additive marker residual if the
original filling block is fixed by the common occupied projection. -/
theorem oneDateMarked_occupation_rejected {c : Constants} (x : Realized c)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (f marker w : x.H.E)
    (hw : x.F.wave (n+3) w =ᵐ[volume] assemble (n := n) (h := 0) (l := 3)
      (addSlot (x.F.wave n f) (x.F.wave 3 marker)))
    (hoff : ∀ j, j ≠ n+3 → x.F.wave j w =ᵐ[volume] 0)
    {ι : Type*} [Fintype ι] (e : ι → positionHilbert.E) (he : Orthonormal ℂ e)
    {P Q : Op positionHilbert} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hSpan : ∀ v, Q v ∈ Submodule.span ℂ (range e))
    {ε : ℝ} (hε : (∑ i, ‖e i - P (e i)‖ ^ 2) ≤ ε)
    (hf : oneDatePositionPower Q n (read x ha n f) = read x ha n f) :
    ‖read x ha (n+3) w - oneDatePositionPower P (n+3) (read x ha (n+3) w)‖ ≤
      symmetrization n 0 3 * (‖read x ha n f‖ *
        ‖read x ha 3 marker - oneDatePositionPower Q 3 (read x ha 3 marker)‖) +
      Real.sqrt (((n+3 : ℕ) : ℝ) * ε) * ‖w‖ := by
  let v := read x ha (n+3) w
  have hLoss := oneDate_occupied_count_rejected_le model e he hP hQ hSpan hε (n+3)
    (equivalence (n+3) v)
  have hNorm (A : Op positionHilbert) :
      ‖equivalence (n+3) v - tensorPower model A (n+3) (equivalence (n+3) v)‖ =
        ‖v - oneDatePositionPower A (n+3) v‖ := by
    rw [← (equivalence (n+3)).symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [hNorm, hNorm, (equivalence (n+3)).norm_map, read_norm_eq_of_wave_off x ha (n+3) w hoff] at hLoss
  refine hLoss.trans (add_le_add ?_ le_rfl)
  let p := read x ha n f
  let q := read x ha 3 marker
  let S := oneDatePositionSymmetrize (n+3)
  let z : ℂ := symmetrization n 0 3
  change ‖read x ha (n+3) w - oneDatePositionPower Q (n+3) (read x ha (n+3) w)‖ ≤ _
  rw [oneDateMarked_read x ha f marker w hw, map_smul, oneDatePositionPower_symmetrize,
    oneDatePositionPower_append, hf]
  change ‖z • S (oneDateAppend p q) - z • S (oneDateAppend p (oneDatePositionPower Q 3 q))‖ ≤ _
  have hSplit : oneDateAppend p q - oneDateAppend p (oneDatePositionPower Q 3 q) =
      oneDateAppend p (q - oneDatePositionPower Q 3 q) :=
    ((oneDateAppendRight p).map_sub _ _).symm
  rw [← smul_sub, ← map_sub, hSplit, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ symmetrization n 0 3 from Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((oneDatePositionSymmetrize_norm _).trans_eq
    (oneDateAppend_norm _ _)) (Real.sqrt_nonneg _)


end QG.Scalar.Laboratory
