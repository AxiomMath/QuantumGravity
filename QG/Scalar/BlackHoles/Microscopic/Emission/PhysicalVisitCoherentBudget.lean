import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitMovingBudget
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularMarginal

/-! Preserve the visit budget when transporting coherent sums of old
sections with the admitted stationary seed. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical
open QG.Witness QG.Recognition
open QG.Canonical.BH.IdleLaw (Opening Exit Feed Live moving travelling seed)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalVisitCoherentBudget

open QG.Scalar.Records (swapLegs)
open private pull_left_mono from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
open private reInner_mono from QG.Scalar.Fields.Occupation.LocalizerSum
open private op_le_apply free_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2

set_option maxHeartbeats 1000000

private theorem re_inner_self_eq_norm_sq {H : Hilbert} (u : H.E) :
    (⟪u,u⟫_ℂ).re = ‖u‖ ^ 2 :=
  (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

private theorem gramOperator_le_one {K L : Hilbert} {ι : Type*}
    (M : ι → Between K L) (S : Finset ι)
    (h : ∀ u, ∑ i ∈ S, ‖M i u‖ ^ 2 ≤ ‖u‖ ^ 2) :
    (∑ i ∈ S, (M i).adjoint.comp (M i)) ≤ (1 : Op K) := by
  apply ContinuousLinearMap.le_def.mpr
  let A : Op K := ∑ i ∈ S, (M i).adjoint.comp (M i)
  change (1 - A).IsPositive
  have hA : A.IsPositive :=
    ContinuousLinearMap.isPositive_sum S (fun i _ => (M i).isPositive_adjoint_comp_self)
  have hSelf := (IsSelfAdjoint.one (Op K)).sub hA.isSelfAdjoint
  refine ⟨hSelf.isSymmetric, fun u => ?_⟩
  have hEval (i : ι) : ⟪u, (M i).adjoint (M i u)⟫_ℂ = ⟪M i u,M i u⟫_ℂ :=
    (M i).adjoint_inner_right _ _
  rw [ContinuousLinearMap.reApplyInnerSelf]
  change 0 ≤ (⟪(1 - A) u,u⟫_ℂ).re
  rw [← inner_conj_symm, Complex.conj_re]
  simp only [A, sub_apply, one_apply_eq_self, sum_apply, ContinuousLinearMap.comp_apply,
    inner_sub_right, inner_sum, Complex.sub_re, Complex.re_sum, hEval, re_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (h u)

/-- Amplifying a common read by the old Hilbert factor preserves its
single squared budget. The seed Gram fixes the precise coefficient
on the original coherent old columns. -/
theorem tensor_read_sq_le {H K L U V : Hilbert} {α β : Type*} [Fintype α] [DecidableEq α]
    (I : Split H K U) (O : Split H L V) (M : β → Between K L) (S : Finset β)
    (hM : ∀ u, ∑ i ∈ S, ‖M i u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (old : α → H.E) (fresh : α → K.E) (gain : ℝ)
    (hFresh : ∀ j k, ⟪fresh j,fresh k⟫_ℂ = if j = k then (gain : ℂ) else 0) :
    (∑ i ∈ S, ‖∑ j, O.pair (old j) (M i (fresh j))‖ ^ 2) ≤
      gain * ∑ j, ‖old j‖ ^ 2 := by
  let z := ∑ j, I.pair (old j) (fresh j)
  let A (i : β) : Op K := (M i).adjoint.comp (M i)
  have hA : I.right.pull (∑ i ∈ S, A i) ≤ 1 := by
    have h := pull_left_mono (swapLegs I) (gramOperator_le_one M S hM)
    change I.right.pull (∑ i ∈ S, A i) ≤ I.right.pull 1 at h
    rwa [I.right.total] at h
  have hPair (i : β) :
      ⟪z,I.right.pull (A i) z⟫_ℂ =
        ⟪∑ j, O.pair (old j) (M i (fresh j)),∑ j, O.pair (old j) (M i (fresh j))⟫_ℂ := by
    simp only [z, map_sum, I.second, sum_inner, inner_sum, I.inner, O.inner,
      A, ContinuousLinearMap.comp_apply, ← (M i).adjoint_inner_right]
  have hNorm : ‖z‖ ^ 2 = gain * ∑ j, ‖old j‖ ^ 2 := by
    have h : ⟪z,z⟫_ℂ = (gain : ℂ) * ∑ j, ⟪old j,old j⟫_ℂ := by
      simp only [z, sum_inner, inner_sum, I.inner, hFresh, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single j]
      · simp only [ite_true, mul_comm]
      · intro k _ h
        rw [ite_eq_right h, mul_zero]
      · simp
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
      using congrArg Complex.re h
  calc
    _ = (⟪z, I.right.pull (∑ i ∈ S, A i) z⟫_ℂ).re := by
      rw [show I.right.pull (∑ i ∈ S, A i) = ∑ i ∈ S, I.right.pull (A i) from
          map_sum I.right.pull A S, sum_apply, inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hPair, re_inner_self_eq_norm_sq]
    _ ≤ ‖z‖ ^ 2 := by
      simpa only [one_apply_eq_self, re_inner_self_eq_norm_sq] using reInner_mono hA z
    _ = _ := hNorm

section Physical

open PhysicalVisitMovingBudget (ResidentIndex)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {b : Radius} {p : Body.Calibration b}

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

private def movingMap (P : Opening B s) (E : Exit P) (t : ℝ)
    (z : Slot) (l : Option P.partnerFrame.Index) : Between P.transport.K x.H :=
  let W := P.transport
  match z with
  | .resident i m k =>
      if h : 0 < m ∧ k < QG.ScalarModel.BH.IdleLaw.dimension P.d m then
        (W.body m ⟨k,h.2⟩ l).adjoint.comp
          (((1 - projector W.empty).comp (W.energy.bounded (forward 1 t))).comp
            (W.turnComponent P.turn t i))
      else 0
  | .departed i outcome =>
      if l.isSome then 0 else
        ((x.F.free (c.length * t)).comp (E.Z outcome)).comp
          (∑ j : Fin 2,
            ((P.walk.emitted.bounded (fun u =>
              QG.ScalarModel.BH.IdleLaw.lastTurn P.turn (t / QG.ScalarModel.BH.IdleLaw.period P.d) u i j)).comp
                W.empty.toContinuousLinearMap.adjoint).comp (W.turnComponent P.turn t j))

private theorem movingMap_apply (P : Opening B s) (E : Exit P) (t : ℝ)
    (z : Slot) (l : Option P.partnerFrame.Index) (u : P.transport.K.E) :
    movingMap P E t z l u = moving P E z t l u := by
  cases z with
  | resident i m k =>
    by_cases h : 0 < m ∧ k < QG.ScalarModel.BH.IdleLaw.dimension P.d m
    · simp only [movingMap, Canonical.BH.IdleLaw.moving, dite_eq_left h,
        ContinuousLinearMap.comp_apply, PartnerWalk.Data.ongoing]
    · simp only [movingMap, Canonical.BH.IdleLaw.moving, dite_eq_right h, zero_apply]
  | departed i outcome =>
    cases l with
    | none => simp only [movingMap, Canonical.BH.IdleLaw.moving, Option.isSome_none,
        Bool.false_eq_true, ite_false, ContinuousLinearMap.comp_apply, PartnerWalk.Data.lastSector,
        sum_apply]
    | some l => simp only [movingMap, Canonical.BH.IdleLaw.moving, Option.isSome_some,
        ite_true, zero_apply]

/-- The actual coherent old-column sums spend one budget over all
visit axes. The factor `1/4` is the seed Gram for the fixed sign. -/
theorem stationary_travelling_budget (A : PhysicalStationaryOpening.Family B) (key : Live B)
    (G : Feed p (A.table.atKey key)) (v : x.H.E) {g : Mat3} (hg : spinFrame g)
    (e : PartnerFrame.Signs) (q : Four)
    (S : Fin 2 → Finset (ResidentIndex (A.table.atKey key)))
    (D : Fin 3 → Finset (Option ℕ)) :
    (∑ i : Fin 2, ∑ a ∈ S i, ‖travelling G v g e (.resident i a.1 a.2.1) a.2.2 q‖ ^ 2) +
      (∑ i : Fin 3, ∑ a ∈ D i, ‖travelling G v g e (.departed i a) none q‖ ^ 2) ≤
        (1 / 4 : ℝ) * ∑ j, ‖G.precut.apply (G.old j v) q‖ ^ 2 := by
  let P := A.table.atKey key
  let t := q.1 - QG.ScalarModel.BH.IdleLaw.opens key.val
  let I := (Σ _ : Fin 2, ResidentIndex P) ⊕ (Σ _ : Fin 3, Option ℕ)
  let U : Finset I := (Finset.univ.sigma S).disjSum (Finset.univ.sigma D)
  let slot : I → Slot :=
    Sum.elim (fun a => .resident a.1 a.2.1 a.2.2.1) (fun a => .departed a.1 a.2)
  let partner : I → Option P.partnerFrame.Index := Sum.elim (fun a => a.2.2.2) (fun _ => none)
  let M (i : I) : Op x.H := (P.axes.rotate g e).toLinearIsometry.toContinuousLinearMap.comp
    ((movingMap P G.E t (slot i) (partner i)).comp
      P.transport.out.symm.toLinearIsometry.toContinuousLinearMap)
  let old (j : Fin P.orient) := QG.Canonical.BH.OldSource.fly x q.1
    (G.precut.apply (G.old j v) q)
  let fresh (j : Fin P.orient) := P.transport.out (seed G g e j)
  have hM (i : I) (u : x.H.E) : M i u =
      P.axes.rotate g e (moving P G.E (slot i) t (partner i) (P.transport.out.symm u)) := by
    change P.axes.rotate g e (movingMap P G.E t (slot i) (partner i) (P.transport.out.symm u)) = _
    rw [movingMap_apply]
  have hSum (a : I → ℝ) : (∑ i ∈ U, a i) =
      (∑ i : Fin 2, ∑ j ∈ S i, a (.inl ⟨i,j⟩)) +
        (∑ i : Fin 3, ∑ j ∈ D i, a (.inr ⟨i,j⟩)) := by
    exact (Finset.sum_disjSum _ _ a).trans (congrArg₂ (· + ·)
      (Finset.sum_sigma _ _ (a ∘ Sum.inl)) (Finset.sum_sigma _ _ (a ∘ Sum.inr)))
  have hMnorm (u : x.H.E) : ∑ i ∈ U, ‖M i u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [hSum]
    simp only [hM, LinearIsometryEquiv.norm_map, slot, partner, Sum.elim_inl, Sum.elim_inr]
    simpa only [LinearIsometryEquiv.norm_map] using
      PhysicalVisitMovingBudget.stationary_moving_budget A key G.E t S D (P.transport.out.symm u)
  have hFresh (j k : Fin P.orient) : ⟪fresh j,fresh k⟫_ℂ =
      if j = k then (((1 / 4 : ℝ)) : ℂ) else 0 := by
    have h := QG.Scalar.Evaporation.terminalSeed_inner P G hg e (ket j) (ket k)
    change ⟪fresh j,fresh k⟫_ℂ = _ at h
    rw [h, show (ket j : (Dits P.orient).E) = EuclideanSpace.basisFun _ ℂ j from rfl,
      show (ket k : (Dits P.orient).E) = EuclideanSpace.basisFun _ ℂ k from rfl,
      (orthonormal_iff_ite.mp (EuclideanSpace.basisFun _ ℂ).orthonormal)]
    split_ifs <;> norm_num
  have hTravel (i : I) : travelling G v g e (slot i) (partner i) q =
      P.join.mix t (∑ j, P.join.joint.pair (old j) (M i (fresh j))) := by
    simp only [map_sum, hM, fresh, LinearIsometryEquiv.symm_apply_apply]
    rfl
  calc
    _ = ∑ i ∈ U, ‖travelling G v g e (slot i) (partner i) q‖ ^ 2 := by
      rw [hSum]
      rfl
    _ ≤ ∑ i ∈ U, ‖∑ j, P.join.joint.pair (old j) (M i (fresh j))‖ ^ 2 := by
      simp only [hTravel]
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (op_le_apply _ (P.join.Γ t).1 _) 2
    _ ≤ (1 / 4 : ℝ) * ∑ j, ‖old j‖ ^ 2 :=
      tensor_read_sq_le P.join.joint P.join.joint M U hMnorm old fresh (1 / 4) hFresh
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (free_le _ _) 2) (by norm_num)

end Physical

end QG.Scalar.Microscopic.PhysicalVisitCoherentBudget
