import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockColumn

/-! Reindexing a labelled row before Bose compression. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields
open private permModes permModes_apply from QG.Boson.Removal
open private hardModePermutation hardModePermutation_adjoint from
  QG.Scalar.Fields.Transfers.MovingHardSpectatorBose

set_option autoImplicit false

private def anchorTailPerm (a : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (a+n)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin a)) σ).trans finSumFinEquiv)

private theorem anchorTailPerm_join {a n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Modes a)
    (r : Modes n) : permModes (anchorTailPerm a σ) (join q r) = join q (permModes σ r) := by
  have hAppend {V : Type} (x : Fin a → V) (y : Fin n → V) :
      Fin.append x y ∘ anchorTailPerm a σ = Fin.append x (y ∘ σ) := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · have hi : anchorTailPerm a σ (i.castAdd n) = i.castAdd n := by
        simp [anchorTailPerm, ← finSumFinEquiv_apply_left]
      simp only [Function.comp_apply, hi, Fin.append_left]
    · have hi : anchorTailPerm a σ (i.natAdd a) = (σ i).natAdd a := by
        simp [anchorTailPerm, ← finSumFinEquiv_apply_right]
      simp only [Function.comp_apply, hi, Fin.append_right]
  rw [permModes_apply, permModes_apply]
  exact Prod.ext (hAppend q.1 r.1) (hAppend q.2 r.2)

private def anchorCastModes {a b : ℕ} (e : a = b) (p : Modes a) : Modes b :=
  (p.1 ∘ Fin.cast e.symm, p.2 ∘ Fin.cast e.symm)

private theorem anchorCastModes_preserving {a b : ℕ} (e : a = b) :
    MeasurePreserving (anchorCastModes e) (dm a) (dm b) := by
  subst b
  convert MeasurePreserving.id (dm a) using 1
  funext p
  exact Prod.ext (by funext l; rfl) (by funext l; rfl)

private theorem anchorCastModes_join_assoc {a b n : ℕ} (q : Modes a) (v : Modes b) (w : Modes n) :
    anchorCastModes (Nat.add_assoc a b n).symm (join q (join v w)) = join (join q v) w :=
  Prod.ext (Fin.append_assoc q.1 v.1 w.1).symm (Fin.append_assoc q.2 v.2 w.2).symm

private def anchorCastLp {a b : ℕ} (e : a = b) :
    Lp ℂ 2 (dm a) →ₗᵢ[ℂ] Lp ℂ 2 (dm b) := by
  subst b
  exact LinearIsometry.id

private theorem anchorCastLp_ae {a b : ℕ} (e : a = b) (u : Lp ℂ 2 (dm a)) :
    ∀ᵐ p ∂dm a, anchorCastLp e u (anchorCastModes e p) = u p := by
  subst b
  exact Eventually.of_forall fun _ => rfl

/-- Slot permutations on either end and reassociation of the output count
leave the physically compressed row unchanged. -/
theorem anchor_relabel_collision {H : Hilbert} {h : ℝ} (F : Fock H h)
    {i o o' : ℕ} (e : o = o') (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin o))
    (A : Lp ℂ 2 (dm i) →L[ℂ] Lp ℂ 2 (dm o)) :
    hardFockCollision F A = hardFockCollision F
      ((anchorCastLp e).toContinuousLinearMap.comp
        ((hardModePermutation τ).toContinuousLinearMap.comp
          (A.comp (hardModePermutation σ).toContinuousLinearMap))) := by
  subst o'
  have hIn (v : H.E) : hardModePermutation σ (hardFockColumn F i v) = hardFockColumn F i v :=
    (hardBoseSymmetrizer_eq_self_iff _).mp (hardFockColumn_bose F i v) σ
  have hOut :
      (hardModePermutation τ⁻¹).toContinuousLinearMap.comp (hardFockColumn F o) =
        hardFockColumn F o :=
    ContinuousLinearMap.ext fun v =>
      (hardBoseSymmetrizer_eq_self_iff _).mp (hardFockColumn_bose F o v) τ⁻¹
  have hAdj := congrArg ContinuousLinearMap.adjoint hOut
  rw [ContinuousLinearMap.adjoint_comp, hardModePermutation_adjoint, inv_inv] at hAdj
  apply ContinuousLinearMap.ext
  intro v
  change (hardFockColumn F o).adjoint (A (hardFockColumn F i v)) =
    (hardFockColumn F o).adjoint (hardModePermutation τ (A (hardModePermutation σ
      (hardFockColumn F i v))))
  rw [hIn]
  exact (DFunLike.congr_fun hAdj (A (hardFockColumn F i v))).symm

end QG.Scalar.Integration.RegisteredSplitting
