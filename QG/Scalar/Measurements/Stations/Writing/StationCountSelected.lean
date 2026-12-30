import QG.Scalar.Measurements.Stations.Readout.StationPassiveWeakCount
import QG.Scalar.Measurements.Stations.Writing.StationCountMove
import QG.Scalar.Measurements.Stations.Readout.StationRowRestriction

/-! Identify the selected reader matrix units after passive unmixing,
with the full reader flags and all other systems left on the split. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness
open QG.Canonical.StationRows QG.Canonical.StationFlags
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator
open private stationFieldStock_axis from QG.Scalar.Measurements.Stations.Readout.StationFieldStock
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem countSelected_axis_sum {α β : Type} [Fintype α] [Fintype β] {Y : Hilbert}
    (R : AxisIndex α → Module.End ℂ Y.E) (c : β → ℝ) (p : β → AxisIndex α → ℝ) (v : Y.E) :
    (∑ j, (c j : ℂ) • stationMomentAxis R (p j) v) =
      stationMomentAxis R (∑ j, c j • p j) v := by
  simp only [stationMomentAxis,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.smul_sum,smul_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]
  exact Finset.sum_comm

private theorem countSelected_pull {H K Y : Hilbert} (J : Split H K Y)
    (U : Unitary H H) (B : Op H) (v : Y.E) :
    J.left.pull (pullOp U B) v =
      (stationPrefixIdleLift J U).symm (J.left.pull B (stationPrefixIdleLift J U v)) := by
  have hAdj : unitaryOp (stationPrefixIdleLift J U).symm = J.left.pull (unitaryOp U.symm) := by
    have adj {H' : Hilbert} (W : Unitary H' H') :
        (unitaryOp W).adjoint = unitaryOp W.symm := W.adjoint_eq_symm
    rw [← adj,stationPrefixIdleLift_op,← pullAdjoint,adj]
  rw [pullOp,← stationLeft_mul,← stationLeft_mul,← hAdj,← stationPrefixIdleLift_op]
  rfl

/-- Every number move on a written, selected disk pulls back to that
very move on the writer input, with no condition on the other disks. -/
theorem stationCountSelected {N : ℕ} {k : Scale N} {A : Layout k} {Q : Mask}
    {H K Y I : Hilbert} {κ : Type} [Fintype κ]
    (T : Columns H (RegisterIndex A)) (J : Split H K Y)
    (U : Unitary H H) (hu : PassiveUndo A T Q U)
    (V : Unitary Y Y)
    (S : ((k.Ports ⊕ κ) → ℕ) → Iso I Y)
    (R : AxisIndex (k.Ports ⊕ κ) → Module.End ℂ Y.E)
    (hR : StationMomentLadder (fun n => S n) R)
    (P : Matrix (AxisIndex (k.Ports ⊕ κ)) (AxisIndex A.Ports) ℝ)
    (l : List (Group k A.rows))
    (hAxes : ∀ g ∈ l, StationCountAxes T J (A.group g) (stationMomentCore (fun n => S n))
      R V (stationRowRestrict P (fun j : ↥(A.group g) => j.val)))
    (i : k.Ports) (hi : i.2.2 ∈ Q) (hr : ∀ r, (i.2.1,i.2.2,r) ∈ l)
    (hp : ∀ s : Bool, (∑ j, A.unmixCoeff Q (A.writtenPort i) j • P.col (j,s)) =
      (stationStockAxes (fun j : k.Ports => (Sum.inl j : k.Ports ⊕ κ))).col (i,s)) :
    let F := fun p z => V (S (Sum.elim p (fun _ => 0)) z)
    ∀ n m (p : k.Ports → ℕ) z,
      J.left.pull (pullOp U (stationNumberMove T (A.writtenPort i) n m)) (F p z) =
        if p i = n then F (changeNumber p i m) z else 0 := by
  intro F n m p z
  let j₀ := A.writtenPort i
  let c := A.unmixCoeff Q j₀
  let L := stationPrefixIdleLift J U
  let b (t : ℕ) := (Sum.elim (changeNumber p i t) (fun _ => 0) : k.Ports ⊕ κ → ℕ)
  let f (t : ℕ) := L (V (S (b t) z))
  have hOther {α : Type} (q : α → ℕ) {i j : α} (h : i ≠ j) (t : ℕ) :
      changeNumber q j t i = q i :=
    @Function.update_of_ne α (fun _ => ℕ) (Classical.decEq α) i j h t q
  have hUp (t u : ℕ) : changeNumber (b t) (.inl i) u = b u := by
    funext a
    rcases a with j | j
    · by_cases h : j = i
      · subst j
        simp only [b,changeNumber,Function.update_self,Sum.elim_inl]
      · have hn : (Sum.inl j : k.Ports ⊕ κ) ≠ Sum.inl i := fun e => h (Sum.inl.inj e)
        rw [hOther _ hn]
        exact (hOther p h t).trans (hOther p h u).symm
    · have hn : (Sum.inr j : k.Ports ⊕ κ) ≠ Sum.inl i := by intro e; cases e
      rw [hOther _ hn]
      rfl
  have hWeak (t : ℕ) (s : Bool) : StationWeakCount T J j₀ s (f t)
      (stationMomentStep s t true • f (t+1) + stationMomentStep s t false • f (t-1)) := by
    let w (j : A.Ports) := V (stationMomentAxis R (P.col (j,s)) (S (b t) z))
    have hw (j : A.Ports) (hj : c j ≠ 0) : StationWeakCount T J j s (V (S (b t) z)) (w j) := by
      have he : i.1.2 = j.1.2 ∧ i.2 = j.2 := by
        by_contra h
        exact hj (by simp only [c,j₀,Layout.unmixCoeff,Layout.writtenPort,hi,ite_true,ite_eq_right h])
      let g := (i.2.1,i.2.2,j.1.1)
      have hMem : j ∈ A.group g :=
        (A.mem_group j g).mpr ⟨(congrArg Prod.fst he.2).symm,(congrArg Prod.snd he.2).symm,rfl⟩
      exact hAxes g (hr j.1.1) (S (b t) z) (Submodule.subset_span ⟨(b t,z),rfl⟩) ⟨j,hMem⟩ s
    have hs := stationPassiveWeakCount T J U hu j₀ s (V (S (b t) z)) w hw
    have hsum : (∑ j, (c j : ℂ) • w j) =
        stationMomentStep s t true • V (S (b (t+1)) z) +
        stationMomentStep s t false • V (S (b (t-1)) z) := by
      dsimp only [w]
      simp only [← map_smul V,← map_sum V]
      rw [countSelected_axis_sum R c (fun j => P.col (j,s))]
      dsimp only [c,j₀]
      rw [hp,stationFieldStock_axis,
        hR (Sum.inl i) s (b t),hUp,hUp,show b t (.inl i) = t by
          simp only [b,Sum.elim_inl,changeNumber,Function.update_self],map_add]
    change StationWeakCount T J j₀ s (f t) (L (∑ j, (c j : ℂ) • w j)) at hs
    rw [hsum,map_add,map_smul,map_smul] at hs
    exact hs
  have hMove := stationCountMove T J j₀ f hWeak n m (p i)
  have hBase : f (p i) = L (F p z) := by
    simp only [f,b,changeNumber,Function.update_eq_self,F]
  rw [hBase] at hMove
  rw [countSelected_pull]
  change L.symm (J.left.pull (stationNumberMove T j₀ n m) (L (F p z))) = _
  rw [hMove]
  split_ifs
  · exact L.symm_apply_apply _
  · exact map_zero _

end QG.Scalar.Measurements.Stations
