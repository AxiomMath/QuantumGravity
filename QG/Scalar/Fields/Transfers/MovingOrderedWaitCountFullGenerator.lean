import QG.Scalar.Fields.Transfers.MovingOrderedWaitSummedGraph
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountDuhamel

/-! Regulator commutators for the unbounded sum on the free graph domain. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral Scattering
open private orbit_graph from QG.Boson.Propagation

variable {H : Hilbert} {E X : Spectrum H} {T : ℕ → Op H} {a ζ : ℝ}

/-- On the complete generator domain, the regulated commutator is the
sum of the shell commutators. The commutator composed with one inverse
energy power is bounded, giving continuity on Stone orbits in the domain. -/
theorem trial_full_regulator_commutator (hE : E.nonnegative)
    (D : TrialShellBounds E T a ζ) (hX : X.operator = D.operator)
    (B : Op H) (hB : Commute B (graphInverse E 1)) :
    ∃ A : Op H, (∀ v, HasSum (fun j => (B * T j - T j * B) (graphInverse E 1 v)) (A v)) ∧
      ∀ v e x, Graph E.operator v e → Graph X.operator v x →
        Graph X.operator (B v) (B x - A (e+v)) := by
  let G := graphInverse E 1
  have hFree (v : H.E) : Graph E.operator (G v) (v-G v) := by
    apply (powerOne E _ _).mp
    rw [sub_add_cancel]
    simpa only [Nat.cast_one] using (graphInverse_iff hE 1 _ v).mpr rfl
  let L : H.E →ₗ[ℂ] E.operator.domain :=
    G.toLinearMap.codRestrict _ fun v => (hFree v).choose
  let R₀ := D.interaction.comp L
  have hR (v : H.E) : ‖R₀ v‖ ≤ (2*ζ)*‖v‖ := by
    have hn := (inversePowerAt hE (p := 1) zero_le_one).2
    have hv : ‖G v‖ ≤ ‖v‖ := by
      exact (G.le_of_opNorm_le (by simpa only [G,graphInverse,Nat.cast_one] using hn) v).trans_eq
        (one_mul _)
    calc
      _ ≤ ζ*‖v-G v‖ := (trialShellSum_relative D.scale_pos D.price_nonneg E T
        D.support D.price (hFree v)).2
      _ ≤ ζ*(‖v‖+‖G v‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) D.price_nonneg
      _ ≤ ζ*(‖v‖+‖v‖) := mul_le_mul_of_nonneg_left
        (add_le_add_right hv ‖v‖) D.price_nonneg
      _ = _ := by ring
  let R := R₀.mkContinuous (2*ζ) hR
  have hSum (v : H.E) : HasSum (fun j => T j (G v)) (R v) :=
    (D.summable (L v)).hasSum
  let A := B * R - R * B
  have hComm (v : H.E) : B (G v) = G (B v) := DFunLike.congr_fun hB.eq v
  refine ⟨A, fun v => ?_, fun v e x he hx => ?_⟩
  · change HasSum (fun j => B (T j (G v)) - T j (B (G v))) (B (R v) - R (B v))
    simpa only [hComm] using ((hSum v).mapL B).sub (hSum (B v))
  · have hv : G (e+v) = v :=
      ((graphInverse_iff hE 1 _ _).mp
        (by simpa only [Nat.cast_one] using (powerOne E _ _).mpr he)).symm
    have hvB : G (B e+B v) = B v := by rw [← map_add, ← hComm, hv]
    have heB := (hFree (B e+B v))
    rw [hvB,add_sub_cancel_right] at heB
    have hBuild (u e' : H.E) (hu : Graph E.operator u e') :
        Graph X.operator u (e' + R (e'+u)) := by
      have huG : G (e'+u) = u :=
        ((graphInverse_iff hE 1 _ _).mp
          (by simpa only [Nat.cast_one] using (powerOne E _ _).mpr hu)).symm
      rw [hX]
      refine ⟨hu.choose, ?_⟩
      change E.operator ⟨u,hu.choose⟩ + (∑' j, T j u) = _
      have hs := hSum (e'+u)
      rw [huG] at hs
      rw [hu.choose_spec, hs.tsum_eq]
    have hx' := graphUnique hx (hBuild _ _ he)
    have hb' := hBuild _ _ heB
    have heq : B x - A (e+v) = B e + R (B e+B v) := by
      rw [hx', map_add, show A (e+v) = B (R (e+v)) - R (B (e+v)) from rfl, B.map_add e v]
      abel
    rwa [heq]

private theorem trial_inverse_graph_transfer (hE : E.nonnegative) (hX : X.nonnegative)
    {K : ℝ} (hCompare : PowerEstimate X E 1 1 K) :
    ∃ V : Op H, graphInverse X 1 = graphInverse E 1 * V := by
  let GX := graphInverse X 1
  let GE := graphInverse E 1
  have hInj : Function.Injective GE := by
    intro u v huv
    exact graphUnique ((graphInverse_iff hE 1 _ u).mpr rfl)
      ((graphInverse_iff hE 1 _ v).mpr huv)
  have hGraph (v : H.E) : ∃ w, GX v = GE w ∧ ‖w‖ ≤ K*‖v‖ := by
    have hx : Graph (X.power 1) (GX v) v := by
      simpa only [Nat.cast_one] using (graphInverse_iff hX 1 _ v).mpr rfl
    obtain ⟨w,hw,hn⟩ := hCompare _ _ hx
    exact ⟨w, (graphInverse_iff hE 1 _ _).mp (by simpa only [Nat.cast_one] using hw), hn⟩
  let f (v : H.E) := (hGraph v).choose
  have hf (v : H.E) : GE (f v) = GX v := (hGraph v).choose_spec.1.symm
  let V : H.E →ₗ[ℂ] H.E :=
    { toFun := f
      map_add' := fun x y => hInj (by simp only [map_add,hf])
      map_smul' := fun c x => hInj (by simp only [RingHom.id_apply, map_smul,hf]) }
  refine ⟨V.mkContinuous K (fun v => (hGraph v).choose_spec.2), ?_⟩
  exact ContinuousLinearMap.ext fun v => (hGraph v).choose_spec.1

/-- The full commutator is a continuous column along the signed orbit and
agrees with the strong shell sum on the entire generator domain. -/
theorem trial_full_regulator_action (hE : E.nonnegative)
    (D : TrialShellBounds E T a ζ) (hζ : ζ < 1) (hX : X.operator = D.operator)
    (G : BoundedInteraction.Group H) (hStone : Stone X G.U)
    (B : Op H) (hB : Commute B (graphInverse E 1)) :
    ∃ C : H.E → H.E,
      (∀ u w, Graph X.operator u w → Graph X.operator (B u) (B w-C u)) ∧
      (∀ u w, Graph X.operator u w → Continuous fun s => C (G.U s u)) ∧
      ∀ u e, Graph E.operator u e → HasSum (fun j => (B*T j-T j*B) u) (C u) := by
  classical
  have hXp := (movingOrderedWait_spectrum_nonnegative hE D hζ.le hX).1
  obtain ⟨V,hV⟩ := trial_inverse_graph_transfer hE hXp
    (movingOrderedWait_powerOne_comparison hE D hζ hX).2
  obtain ⟨A,hA,hGraph⟩ := trial_full_regulator_commutator hE D hX B hB
  have hValue (u w : H.E) (hu : Graph X.operator u w) :
      graphInverse X 1 (w+u) = u :=
    ((graphInverse_iff hXp 1 _ _).mp (by simpa only [Nat.cast_one] using (powerOne X _ _).mpr hu)).symm
  have hInj : Function.Injective (graphInverse E 1) := by
    intro u v huv
    exact graphUnique ((graphInverse_iff hE 1 _ u).mpr rfl)
      ((graphInverse_iff hE 1 _ v).mpr huv)
  let C (u : H.E) := if hu : ∃ w, Graph X.operator u w then A (V (hu.choose+u)) else 0
  have hC (u w : H.E) (hu : Graph X.operator u w) : C u = A (V (w+u)) := by
    let he : ∃ w, Graph X.operator u w := ⟨w,hu⟩
    change (if hd : ∃ z, Graph X.operator u z then A (V (hd.choose+u)) else 0) = _
    rw [dite_eq_left he, graphUnique he.choose_spec hu]
  have hCoord {u e w : H.E} (he : Graph E.operator u e) (hw : Graph X.operator u w) :
      e+u = V (w+u) := by
    apply hInj
    have hu := ((graphInverse_iff hE 1 _ _).mp
        (by simpa only [Nat.cast_one] using (powerOne E _ _).mpr he)).symm
    rw [hu]
    exact ((DFunLike.congr_fun hV (w+u)).symm.trans (hValue _ _ hw)).symm
  refine ⟨C, fun u w hu => ?_,fun u w hu => ?_, fun u e he => ?_⟩
  · have hd := hu.choose
    rw [hX] at hd
    have he : Graph E.operator u (E.operator ⟨u,hd⟩) := ⟨hd, rfl⟩
    rw [hC _ _ hu, ← hCoord he hu]
    exact hGraph _ _ _ he hu
  · have he (s : ℝ) : C (G.U s u) = A (V (G.U s (w+u))) := by
      rw [hC _ _ (orbit_graph hStone G.add hu s).2, (G.U s).map_add]
    simp_rw [he]
    exact A.continuous.comp (V.continuous.comp (G.continuous _))
  · have hd : u ∈ X.operator.domain := by rw [hX]; exact he.choose
    have hw : Graph X.operator u (X.operator ⟨u,hd⟩) := ⟨hd,rfl⟩
    have hh := hA (e+u)
    have hg := (graphInverse_iff hE 1 _ _).mp
        (by simpa only [Nat.cast_one] using (powerOne E _ _).mpr he)
    rw [← hg, hCoord he hw, ← hC _ _ hw] at hh
    exact hh

end QG.Scalar.Fields
