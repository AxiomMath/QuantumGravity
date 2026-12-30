import QG.Scalar.Scattering.Trees.Expansion.FastTreeCons
import QG.Scalar.Scattering.Trees.Expansion.FastTreeLift
import QG.Scalar.Scattering.Trees.Expansion.FastTreePhysical

/-! Free insertion and physical pair opening in an ordered walk. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private fieldJoinAppend fieldJoinAppend_preserving
  from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private fastTreeLift_active_average fastTreeLift_cast_wave fastTreeLift_cast_symm
  fastTreeLift_cast_apply from QG.Scalar.Scattering.Trees.Expansion.FastTreeLift

private theorem fastTreeInsert_one {m : ℕ} (a : Sector 1) (b : Sector m) :
    ((Nat.add_comm 1 m ▸ addSlot a b) : Sector (m+1)) =
      fastTreeCons (fun k i => a (fun _ => k) (fun _ => i)) b := by
  let e := finCongr (Nat.add_comm 1 m)
  have hHead (i : Fin 1) : e (Fin.castAdd m i) = 0 := by
    rw [Subsingleton.elim i 0]
    apply Fin.ext
    rfl
  have hTail (i : Fin m) : e (Fin.natAdd 1 i) = i.succ := by
    apply Fin.ext
    change 1 + i.val = i.val + 1
    omega
  funext k s
  rw [fastTreeLift_cast_apply]
  change addSlot a b (k ∘ e) (s ∘ e) = _
  simp only [addSlot, Function.comp_def, hHead, hTail, fastTreeCons]
  rfl

private theorem fastTreeInsert_split {m : ℕ} (V : FastTreeVertex) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (j : ℕ) (a : Sector 1) (b : Sector m) :
    ((Nat.add_comm 2 m ▸ addSlot (V.row c cut D j a) b) : Sector (m+2)) =
      fastTreeSplit (V.kernel c cut D j)
        (fastTreeCons (fun k i => a (fun _ => k) (fun _ => i)) b) := by
  let e := finCongr (Nat.add_comm 2 m)
  have hZero : e (Fin.castAdd m (0 : Fin 2)) = 0 := by apply Fin.ext; rfl
  have hOne : e (Fin.castAdd m (1 : Fin 2)) = 1 := by apply Fin.ext; rfl
  have hTail (i : Fin m) : e (Fin.natAdd 2 i) = i.succ.succ := by
    apply Fin.ext
    change 2 + i.val = i.val + 1 + 1
    omega
  funext k s
  rw [fastTreeLift_cast_apply]
  change addSlot (V.row c cut D j a) b (k ∘ e) (s ∘ e) = _
  simp only [addSlot, FastTreeVertex.row, Function.comp_def, hZero, hOne, hTail,
    fastTreeSplit, FastTreeVertex.kernel, fastTreeIncident, fastTreeCons, Fin.cons_zero,
    Fin.tail_cons, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

namespace FastTreeWalk

variable {ι : Type} {n m d : ℕ} {c : Constants} {D : RareGapCut}
    {x : Realized c} {S : Sectors x.H} {u : ℕ → ι → Sector n} {r v : ℕ → ι → x.H.E}

/-- Insert the head profile by the adjoint ordered split, with its Bose normalization. -/
theorem insert
    (h : FastTreeWalk c D u d (fun j a => fastTreeCons
      (fun k i => S.wave 1 (r j a) (fun _ => k) (fun _ => i)) (S.wave m (v j a)))) :
    FastTreeWalk c D u d (fun j a =>
      S.wave (m+1) ((orderedSplit S 1 m).adjoint (orderedPure (r j a) (v j a)))) := by
  apply (h.symm.smul (Real.sqrt ((1+m).choose 1 : ℝ) : ℂ)).congr
  intro j a
  have hw := orderedSplit_adjoint_wave S 1 m (r j a) (v j a)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hw
  have hOut := fastTreeLift_cast_wave S (Nat.add_comm 1 m) hw
  rw [fastTreeLift_cast_symm, fastTreeInsert_one] at hOut
  exact hOut.symm

/-- Open the head profile into a physical shear pair and insert it before the spectators. -/
theorem openPair
    (h : FastTreeWalk c D u d (fun j a => fastTreeCons
      (fun k i => S.wave 1 (r j a) (fun _ => k) (fun _ => i)) (S.wave m (v j a))))
    (p : Packets x) (hF : x.F = S.fock c.hbar) {T : Op x.H}
    (hT : OrderedVertex S (lateShear c) T) :
    FastTreeWalk c D u (d+1) (fun j a =>
      S.wave (m+2) ((orderedSplit S 2 m).adjoint (orderedPure (T (r j a)) (v j a)))) := by
  apply ((h.split FastTreeVertex.shear).symm.smul (Real.sqrt ((2+m).choose 2 : ℝ) : ℂ)).congr
  intro j a
  let A := FastTreeVertex.shear.row c (lateShear c).cut D j (S.wave 1 (r j a))
  let B := S.wave m (v j a)
  have hRow : S.wave 2 (T (r j a)) =ᵐ[volume] (1 : ℂ) • symmetrize A := by
    have hw := fastTreePhysical_shear p hT hF D j (r j a)
    rw [hT.input] at hw
    exact hw
  have hProd : addSlot (S.wave 2 (T (r j a))) B =ᵐ[volume]
      addSlot ((1 : ℂ) • symmetrize A) B := by
    have he := (fieldJoinAppend_preserving 2 m).symm (fieldJoinAppend 2 m)
    filter_upwards [(Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving).ae hRow]
      with k hk
    change S.wave 2 (T (r j a)) (k ∘ Fin.castAdd m) =
      ((1 : ℂ) • symmetrize A) (k ∘ Fin.castAdd m) at hk
    funext i
    simp only [addSlot, ← Function.comp_def, hk]
  have hw := (orderedSplit_adjoint_wave S 2 m (T (r j a)) (v j a)).trans
    ((symmetrize_ae_congr hProd).const_smul (Real.sqrt ((2+m).choose 2 : ℝ)))
  rw [fastTreeLift_active_average, one_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)] at hw
  have hOut := fastTreeLift_cast_wave S (Nat.add_comm 2 m) hw
  dsimp only [A, B] at hOut
  rw [fastTreeLift_cast_symm, fastTreeInsert_split] at hOut
  exact hOut.symm

end FastTreeWalk

end QG.Scalar.Scattering
