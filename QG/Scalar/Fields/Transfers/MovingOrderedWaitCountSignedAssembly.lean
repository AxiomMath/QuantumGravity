import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountJointGraph
import QG.Scalar.Fields.Transfers.MovingOrderedWaitSignedRows

/-! Apply the full wait estimate to the priced signed decompositions. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral Scattering
open Canonical.CellRegion Canonical.RadialDelay

variable {H : Hilbert}

/-- Project each signed row onto the common incoming support of its
shell. The supported decomposition retains the full shell and its price.
The resulting laboratory estimate applies to both signs of the wait. -/
theorem SignedCountRows.full_wait_difference (S : Sectors H) {h L a aN ζ : ℝ}
    (hh : 0 < h) (hL : 1 ≤ L) (W : Windows) (haN : 0 < aN)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    {X : Spectrum H} {A : ℕ → Op H} (D : TrialShellBounds (S.fock h).energy A a ζ)
    (hζ : ζ < 1) (hX : X.operator = D.operator)
    (δ C : ℕ → ℝ) (hRows : ∀ i, SignedCountRows (S.fock h).number (A i) (δ i) (C i))
    (hFloor : ∀ i, A i * (S.fock h).number.P (Ici (trialOccupationFloor W aN i)) = A i)
    (hδ : ∀ i, 0 ≤ δ i) {q K D₀ : ℝ} (hq : 0 ≤ q) (hq₂ : q < 2)
    (hGrow : ∀ᶠ i : ℕ in atTop, δ i ≤ D₀*q^i)
    (hPrice : ∀ᶠ i : ℕ in atTop, C i ≤ K*scale i)
    (F : ℕ → ℝ) (hF : ∀ p, 0 ≤ F p)
    (hEnergy : ∀ p t z, ∃ y,
      (movingOrderedFreeGroup X).U t (graphInverse (S.fock h).energy p z) =
        graphInverse (S.fock h).energy p y ∧ ‖y‖ ≤ F p * ‖z‖) :
    ∃ M : ℕ → ℕ → ℝ, (∀ m p, 0 ≤ M m p) ∧
      ∀ (m k : ℕ) (t : ℝ) {v z : H.E},
        Graph ((S.jointEnergy (L*h) 1).power ((4*m+k : ℕ) : ℝ)) v z →
        let J := S.jointEnergy (L*h) 1
        let V := (movingOrderedFreeGroup (S.fock h).energy).U t
        let U := (movingOrderedFreeGroup X).U t
        let B := L^m * trialCountWaitPrice F M |t| m m
        J.graphBound m (U v-V v) ((B+1)*(((1+L*(a/2))^k)⁻¹*‖z‖)) ∧
          J.graphBound m (U v) ((1+(B+1)*((1+L*(a/2))^k)⁻¹)*‖z‖) := by
  let E := (S.fock h).energy
  let N := (S.fock h).number
  choose rows hRowsSum hShift hNorm using hRows
  let P (i : ℕ) := N.P (Ici (trialOccupationFloor W aN i))
  let Q (i : ℕ) := E.P (trialShell a i)
  let s (i : ℕ) := Finset.range (rows i).length
  let row (i k : ℕ) := (rows i)[k]?.getD (0,0)
  let T (i k : ℕ) := (row i k).2 * P i * Q i
  let d (i k : ℕ) := (row i k).1
  have hIn (i k : ℕ) (hk : k ∈ s i) : row i k ∈ rows i := by
    have hi : k < (rows i).length := Finset.mem_range.mp hk
    simpa only [row,List.getElem?_eq_getElem hi,Option.getD_some] using
      List.getElem_mem (l := rows i) (n := k) hi
  have hSum (i : ℕ) {V : Type} [AddCommMonoid V] (f : ℤ × Op H → V) :
      ∑ k ∈ s i, f (row i k) = ((rows i).map f).sum := by
    rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext k
    simp only [row, List.getElem?_eq_getElem k.isLt, Option.getD_some]
  have hEq (i : ℕ) : (∑ k ∈ s i, T i k) = A i := by
    simp only [T,← Finset.sum_mul,hSum i Prod.snd,hRowsSum]
    rw [show A i * P i = A i from hFloor i]
    exact (D.support i).2
  have hProj (R : Spectrum H) {b : Set ℝ} (hb : MeasurableSet b) : ‖R.P b‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖(fromSpectral R).P b v‖ ≤ 1*‖v‖
    simpa only [one_mul] using (fromSpectral R).toEvents.contract hb v
  have hTotal : ∀ᶠ i : ℕ in atTop, (∑ k ∈ s i, ‖T i k‖) ≤ K*scale i := by
    filter_upwards [hPrice] with i hi
    calc
      _ ≤ ∑ k ∈ s i, ‖(row i k).2‖ := Finset.sum_le_sum fun k _ =>
        ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hProj E measurableSet_Icc))).trans
          ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hProj N measurableSet_Ici)))
      _ ≤ _ := (hSum i (fun z => ‖z.2‖)).trans_le ((hNorm i).trans hi)
  have hDPQ (b : Set ℝ) (hb : MeasurableSet b) (i : ℕ) : Commute (N.P b) (Q i) := by
    have he : MeasurableSet (trialShell a i) := measurableSet_Icc
    change Commute (N.P b) (E.P (trialShell a i))
    rw [← boundedInd N hb, ← boundedInd E he]
    exact ContinuousLinearMap.ext fun v => wickVertexDyadic_energyShell_commute S h
      ShellObservable.number (indBB hb) (indBB he) v
  have hT (i k : ℕ) (hk : k ∈ s i) (b : ℝ) :
      N.P (Iic (b+(d i k : ℝ))) * T i k = T i k * N.P (Iic b) := by
    have hp : Commute (N.P (Iic b)) (P i) :=
      projectionsCommute N measurableSet_Iic measurableSet_Ici
    calc
      _ = (N.P (Iic (b+(d i k : ℝ))) * (row i k).2) * P i * Q i := by
        simp only [T,mul_assoc]
      _ = (row i k).2 * ((N.P (Iic b) * P i) * Q i) := by
        rw [(hShift i _ (hIn i k hk)).2 b]
        simp only [mul_assoc, N]
      _ = _ := by
        rw [hp.eq, mul_assoc (P i), (hDPQ _ measurableSet_Iic i).eq]
        simp only [T,mul_assoc]
  have hN (i k : ℕ) : T i k * P i = T i k := by
    have hp : P i * P i = P i := by
      change N.P _ * N.P _ = _
      rw [← N.inter _ _ measurableSet_Ici measurableSet_Ici, inter_self]
    change ((row i k).2 * P i * Q i) * P i = _
    rw [mul_assoc, ← (hDPQ _ measurableSet_Ici i).eq, ← mul_assoc, mul_assoc (row i k).2, hp]
  have hE (i k : ℕ) : T i k * Q i = T i k := by
    have hp : Q i * Q i = Q i := by
      have he : MeasurableSet (trialShell a i) := measurableSet_Icc
      change E.P _ * E.P _ = _
      rw [← E.inter _ _ he he, inter_self]
    change ((row i k).2 * P i * Q i) * Q i = _
    rw [mul_assoc,hp]
  have heq : (fun i => ∑ k ∈ s i, T i k) = A := funext hEq
  have D' : TrialShellBounds E (fun i => ∑ k ∈ s i, T i k) a ζ := heq.symm ▸ D
  have hOp {B C : ℕ → Op H} (hc : B = C)
      (DB : TrialShellBounds E B a ζ) (DC : TrialShellBounds E C a ζ) : DB.operator = DC.operator := by
    subst C
    rfl
  have hX' : X.operator = D'.operator := hX.trans (hOp heq D' D).symm
  obtain ⟨M,hM,hWait⟩ := trial_full_signed_row_wait S hh W haN hStage s T d hT
    (fun i k _ => hN i k) (fun i k _ => hE i k) δ hδ
    (fun i k hk => (hShift i _ (hIn i k hk)).1) hq hq₂ hGrow hTotal D' hζ hX' F hF hEnergy
  have hB (r : ℝ) (hr : 0 ≤ r) (m p : ℕ) : 0 ≤ trialCountWaitPrice F M r m p := by
    induction m generalizing p with
    | zero => exact hF p
    | succ m ih =>
        exact mul_nonneg (hF p) (add_nonneg zero_le_one
          (mul_nonneg (mul_nonneg hr (hM m p)) (ih (p+2))))
  refine ⟨M,hM, fun m k t v z hv => ?_⟩
  exact trial_signed_wait_difference S hh hL D hX m k t (hB _ (abs_nonneg t) m m)
    (fun u => by simpa only [show m+2*m = 3*m by omega] using hWait m m t u) hv

end QG.Scalar.Fields
