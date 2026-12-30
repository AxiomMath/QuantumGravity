import QG.Scalar.Measurements.Stations.Rays.StationCutProduct
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-! The common exterior collar matched to the interior cut at the rim. -/

noncomputable section

open QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {b d : ℝ} {S : Finset ModeIndex} {P : Finset StationPolarIndex}

abbrev StationCutInside {b : ℝ} (hb : 0 < b) (a : Bool) (S : Finset ModeIndex)
    (P : Finset StationPolarIndex) := ↥(stationCutProduct hb a S P)

private def stationInsideRim (hb : 0 < b) (a : Bool) (i : StationCutSlot S P) :
    StationCutInside hb a S P →L[ℝ] ℝ :=
  (stationCutRim b).comp
    ((PiLp.proj 2 (fun _ : StationCutSlot S P => StationCutMode b) i).comp
      (stationCutProduct hb a S P).subtypeL)

def stationCutCollar {b : ℝ} (hb : 0 < b) (a : Bool)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    Submodule ℝ (StationCutInside hb a S P × StationCutInside (b := 1) zero_lt_one false S P) :=
  ⨅ i : StationCutSlot S P,
    ((stationInsideRim hb a i).comp (ContinuousLinearMap.fst ℝ _ _) -
      (stationInsideRim (b := 1) zero_lt_one false i).comp (ContinuousLinearMap.snd ℝ _ _)).ker

abbrev StationCutJoined {b : ℝ} (hb : 0 < b) (a : Bool) (S : Finset ModeIndex)
    (P : Finset StationPolarIndex) := ↥(stationCutCollar hb a S P)

theorem stationCutCollar_mem (hb : 0 < b) (a : Bool)
    (z : StationCutInside hb a S P × StationCutInside (b := 1) zero_lt_one false S P) :
    z ∈ stationCutCollar hb a S P ↔ ∀ i, stationCutRim b (z.1.val i) = stationCutRim 1 (z.2.val i) := by
  simp only [stationCutCollar, Submodule.mem_iInf, LinearMap.mem_ker]
  apply forall_congr'
  intro i
  change stationCutRim b (z.1.val i) - stationCutRim 1 (z.2.val i) = 0 ↔ _
  exact sub_eq_zero

def stationJoinedForm {hb : 0 < b} {a : Bool} (z w : StationCutJoined hb a S P) : ℝ :=
  z.val.1.val.form w.val.1.val + z.val.2.val.form w.val.2.val

-- The norm on an ordinary product is the maximum of the two coordinate norms.
private theorem collar_norm_bound {A B C : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C]
    {K : ℝ} (hK : 1 ≤ K) (x : A) (y : B) (v : C)
    (h : ‖y‖^2 ≤ K * ‖x‖^2) : ‖(y,v)‖^2 ≤ K * ‖(x,v)‖^2 := by
  have hx : ‖x‖^2 ≤ ‖(x,v)‖^2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le (x,v))
  have hv : ‖v‖^2 ≤ ‖(x,v)‖^2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le (x,v))
  rw [Prod.norm_def (y,v)]
  rcases le_total ‖y‖ ‖v‖ with hle | hle
  · rw [max_eq_right hle]
    exact hv.trans (le_mul_of_one_le_left (sq_nonneg _) hK)
  · rw [max_eq_left hle]
    exact h.trans (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hK))

theorem stationJoinCut {hb : 0 < b} {hd : 0 < d} {K : ℝ} (hK : 1 ≤ K)
    (T : StationCutInside hd false S P ≃L[ℝ] StationCutInside hb true S P)
    (hT : ∀ z, ‖T z‖^2 ≤ K*‖z‖^2) (hU : ∀ w, ‖T.symm w‖^2 ≤ K*‖w‖^2)
    (hForm : ∀ z w, (T z).val.form (T w).val = z.val.form w.val)
    (hRim : ∀ z i, stationCutRim b ((T z).val i) = stationCutRim d (z.val i)) :
    ∃ L : StationCutJoined hd false S P ≃L[ℝ] StationCutJoined hb true S P,
      (∀ z, (L z).val = (T z.val.1,z.val.2)) ∧
      (∀ z, ‖L z‖^2 ≤ K*‖z‖^2) ∧ (∀ w, ‖L.symm w‖^2 ≤ K*‖w‖^2) ∧
      ∀ z w, stationJoinedForm (L z) (L w) = stationJoinedForm z w := by
  let E := T.prodCongr (ContinuousLinearEquiv.refl ℝ
    (StationCutInside (b := 1) zero_lt_one false S P))
  have hMap : (stationCutCollar hd false S P).map (E : _ →ₗ[ℝ] _) =
      stationCutCollar hb true S P := by
    ext z
    rw [Submodule.mem_map_equiv, stationCutCollar_mem, stationCutCollar_mem]
    have hInv (i : StationCutSlot S P) :
        stationCutRim d ((T.symm z.1).val i) = stationCutRim b (z.1.val i) := by
      simpa only [T.apply_symm_apply] using (hRim (T.symm z.1) i).symm
    change (∀ i, stationCutRim d ((T.symm z.1).val i) = stationCutRim 1 (z.2.val i)) ↔ _
    simp only [hInv]
  let L := E.ofSubmodules (stationCutCollar hd false S P) (stationCutCollar hb true S P) hMap
  have hL (z : StationCutJoined hd false S P) : (L z).val = (T z.val.1,z.val.2) := rfl
  have hU' (w : StationCutJoined hb true S P) : (L.symm w).val = (T.symm w.val.1,w.val.2) := rfl
  refine ⟨L, hL, ?_, ?_, ?_⟩
  · intro z
    change ‖(L z).val‖^2 ≤ K * ‖z.val‖^2
    rw [hL]
    exact collar_norm_bound hK z.val.1 (T z.val.1) z.val.2 (hT z.val.1)
  · intro w
    change ‖(L.symm w).val‖^2 ≤ K * ‖w.val‖^2
    rw [hU']
    exact collar_norm_bound hK w.val.1 (T.symm w.val.1) w.val.2 (hU w.val.1)
  · intro z w
    simp only [stationJoinedForm, hL, hForm]

end QG.Scalar.Measurements.Stations
