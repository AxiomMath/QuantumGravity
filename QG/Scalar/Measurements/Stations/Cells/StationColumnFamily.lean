import QG.Scalar.Measurements.Stations.Cells.StationRadialFamily
import QG.Scalar.Measurements.Stations.Cells.StationRadialResolvent

/-! A smooth two-component resolvent with time translation and preservation of a vanishing set. -/

noncomputable section

open Filter Function Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "Profile" => ((ℝ × ℝ) →ᵇ ℝ)
local notation "Column" => (Fin 2 → Profile)

private def stationColumnRow (A B : Profile →L[ℝ] Profile) (q r : Fin 2 → Profile) :
    Column →L[ℝ] Profile :=
  ∑ j, (((ContinuousLinearMap.mul ℝ Profile (q j)).comp A +
    (ContinuousLinearMap.mul ℝ Profile (r j)).comp B).comp (ContinuousLinearMap.proj j))

private def stationColumnAction (A B : Profile →L[ℝ] Profile)
    (q r : Fin 2 → Fin 2 → Profile) : Column →L[ℝ] Column :=
  ContinuousLinearMap.pi fun i => stationColumnRow A B (q i) (r i)

private theorem stationColumnAction_apply (A B : Profile →L[ℝ] Profile)
    (q r : Fin 2 → Fin 2 → Profile) (g : Column) (i : Fin 2) :
    stationColumnAction A B q r g i = ∑ j, (q i j * A (g j) + r i j * B (g j)) := by
  simp only [stationColumnAction, ContinuousLinearMap.pi_apply, stationColumnRow,
    _root_.sum_apply, ContinuousLinearMap.comp_apply, _root_.add_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.mul_apply']

private theorem stationColumnAction_eval (A B : Profile →L[ℝ] Profile)
    (q r : Fin 2 → Fin 2 → Profile) (g : Column) (i : Fin 2) (p : ℝ × ℝ) :
    stationColumnAction A B q r g i p =
      ∑ j, (q i j p * A (g j) p + r i j p * B (g j) p) := by
  rw [stationColumnAction_apply]
  simp [Fin.sum_univ_two]

private theorem stationColumnAction_bound (A B : Profile →L[ℝ] Profile)
    (q r : Fin 2 → Fin 2 → Profile) {M : ℝ} (hM : 0 ≤ M)
    (hcost : ∀ i j, ‖q i j‖ ≤ M ∧ ‖r i j‖ ≤ M) :
    ‖stationColumnAction A B q r‖ ≤ 2 * (M * ‖A‖ + M * ‖B‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hterm (D : Profile →L[ℝ] Profile) (u : Profile) (j : Fin 2) (hu : ‖u‖ ≤ M) :
      ‖u * D (g j)‖ ≤ M * ‖D‖ * ‖g‖ := by
    calc
      ‖u * D (g j)‖ ≤ ‖u‖ * ‖D (g j)‖ := norm_mul_le _ _
      _ ≤ M * (‖D‖ * ‖g‖) := mul_le_mul hu
        ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm g j) (norm_nonneg D)))
        (norm_nonneg _) hM
      _ = M * ‖D‖ * ‖g‖ := (mul_assoc _ _ _).symm
  rw [stationColumnAction_apply]
  calc
    ‖∑ j, (q i j * A (g j) + r i j * B (g j))‖ ≤
        ∑ j, ‖q i j * A (g j) + r i j * B (g j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, (M * ‖A‖ * ‖g‖ + M * ‖B‖ * ‖g‖) := by
      apply Finset.sum_le_sum
      intro j _
      exact (norm_add_le _ _).trans (add_le_add
        (hterm A _ j (hcost i j).1) (hterm B _ j (hcost i j).2))
    _ = 2 * (M * ‖A‖ + M * ‖B‖) * ‖g‖ := by
      rw [Fin.sum_univ_two]
      ring

private theorem stationColumnAction_smooth {d : ℕ} (A B : Profile →L[ℝ] Profile)
    (q r : Fin 2 → Fin 2 → ℝ → Profile)
    (hq : ∀ i j, ContDiff ℝ (↑d : WithTop ℕ∞) (q i j))
    (hr : ∀ i j, ContDiff ℝ (↑d : WithTop ℕ∞) (r i j)) :
    ContDiff ℝ (↑d : WithTop ℕ∞)
      (fun s => stationColumnAction A B (fun i j => q i j s) (fun i j => r i j s)) := by
  let L : Profile →L[ℝ] (Profile →L[ℝ] Profile) := ContinuousLinearMap.mul ℝ Profile
  let P := ContinuousLinearMap.piEquivL ℝ Column (fun _ : Fin 2 => Profile)
  have hL : ContDiff ℝ (↑d : WithTop ℕ∞) (fun x : Profile => L x) := by
    with_unfolding_all exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Profile) (F := Profile →L[ℝ] Profile) L
  have hP : ContDiff ℝ (↑d : WithTop ℕ∞) P := by
    with_unfolding_all
      exact ContinuousLinearEquiv.contDiff (𝕜 := ℝ)
        (E := Fin 2 → Column →L[ℝ] Profile) (F := Column →L[ℝ] Column) P
  have hRows : ContDiff ℝ (↑d : WithTop ℕ∞)
      (fun s i => stationColumnRow A B (fun j => q i j s) (fun j => r i j s)) := by
    apply contDiff_pi.mpr
    intro i
    unfold stationColumnRow
    apply ContDiff.sum
    intro j _
    exact ((((hL.comp (hq i j)).clm_comp (contDiff_const (c := A))).add
      ((hL.comp (hr i j)).clm_comp (contDiff_const (c := B)))).clm_comp
      (contDiff_const (c := ContinuousLinearMap.proj j)))
  exact hP.comp hRows

private theorem stationColumn_resolvent {d : ℕ} (K : ℝ → Column →L[ℝ] Column)
    (f : ℝ → Column) (hK : ContDiff ℝ (↑d : WithTop ℕ∞) K)
    (hf : ContDiff ℝ (↑d : WithTop ℕ∞) f) (hsmall : ∀ s, ‖K s‖ < 1) :
    ∃ z : ℝ → Column, ContDiff ℝ (↑d : WithTop ℕ∞) z ∧
      ∀ s w, w = z s ↔ w = f s - K s w := by
  let T (s : ℝ) : Column →L[ℝ] Column := 1 + K s
  have hT : ContDiff ℝ (↑d : WithTop ℕ∞) T := contDiff_const.add hK
  have hunit (s : ℝ) : IsUnit (T s) := by
    have hneg : ‖-K s‖ = ‖K s‖ := by
      with_unfolding_all exact norm_neg (K s)
    have heq : 1 - (-K s) = T s := by
      with_unfolding_all exact sub_neg_eq_add 1 (K s)
    exact heq ▸ isUnit_one_sub_of_norm_lt_one (R := Column →L[ℝ] Column) (hneg.symm ▸ hsmall s)
  have hinv : ContDiff ℝ (↑d : WithTop ℕ∞) (fun s => Ring.inverse (T s)) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    obtain ⟨u, hu⟩ := hunit s
    have hInvAt : ContDiffAt ℝ (↑d : WithTop ℕ∞) Ring.inverse (T s) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ (R := Column →L[ℝ] Column) u
    exact hInvAt.comp s hT.contDiffAt
  refine ⟨fun s => Ring.inverse (T s) (f s), hinv.clm_apply hf, ?_⟩
  intro s w
  have hleft (v : Column) : Ring.inverse (T s) (T s v) = v := by
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hunit s),
      one_apply_eq_self]
  have hright (v : Column) : T s (Ring.inverse (T s) v) = v := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hunit s),
      one_apply_eq_self]
  calc
    w = Ring.inverse (T s) (f s) ↔ T s w = f s :=
      ⟨fun hw => by rw [hw, hright], fun hw => by rw [← hw, hleft]⟩
    _ ↔ w = f s - K s w := by
      change w + K s w = f s ↔ _
      exact eq_sub_iff_add_eq.symm

/-- A two-row resolvent with a uniform row cost, equivariant under time translation.
The solution at time zero preserves each common vanishing set of the input and operators. -/
theorem stationColumnFamily {d : ℕ} (A B : Profile →L[ℝ] Profile)
    (f : Fin 2 → ℝ → Profile) (q r : Fin 2 → Fin 2 → ℝ → Profile)
    (hf : ∀ i, ContDiff ℝ (↑d : WithTop ℕ∞) (f i))
    (hq : ∀ i j, ContDiff ℝ (↑d : WithTop ℕ∞) (q i j))
    (hr : ∀ i j, ContDiff ℝ (↑d : WithTop ℕ∞) (r i j))
    {M : ℝ} (hM : 0 ≤ M)
    (hcost : ∀ i j s, ‖q i j s‖ ≤ M ∧ ‖r i j s‖ ≤ M)
    (h : 2 * (M * ‖A‖ + M * ‖B‖) < 1)
    (hf' : ∀ i s p, f i s p = f i 0 (p.1+s,p.2))
    (hq' : ∀ i j s p, q i j s p = q i j 0 (p.1+s,p.2))
    (hr' : ∀ i j s p, r i j s p = r i j 0 (p.1+s,p.2))
    (hA : ∀ s : ℝ, ∀ g k : Profile, (∀ p, g p = k (p.1+s,p.2)) → ∀ p, A g p = A k (p.1+s,p.2))
    (hB : ∀ s : ℝ, ∀ g k : Profile, (∀ p, g p = k (p.1+s,p.2)) → ∀ p, B g p = B k (p.1+s,p.2))
    (S : Set (ℝ × ℝ)) (hS : ∀ i, ∀ p ∈ S, f i 0 p = 0)
    (hAS : ∀ g : Profile, (∀ p ∈ S, g p = 0) → ∀ p ∈ S, A g p = 0)
    (hBS : ∀ g : Profile, (∀ p ∈ S, g p = 0) → ∀ p ∈ S, B g p = 0) :
    ∃ z : Fin 2 → ℝ → Profile,
      (∀ i, ContDiff ℝ (↑d : WithTop ℕ∞) (z i)) ∧
      (∀ i, z i 0 = f i 0 - ∑ j, (q i j 0 * A (z j 0) + r i j 0 * B (z j 0))) ∧
      (∀ i s p, z i s p = z i 0 (p.1+s,p.2)) ∧
      (∀ i, ∀ p ∈ S, z i 0 p = 0) := by
  let K (s : ℝ) := stationColumnAction A B (fun i j => q i j s) (fun i j => r i j s)
  let F (s : ℝ) : Column := fun i => f i s
  have hKBound (s : ℝ) : ‖K s‖ ≤ 2 * (M * ‖A‖ + M * ‖B‖) :=
    stationColumnAction_bound A B _ _ hM (fun i j => hcost i j s)
  obtain ⟨z, hz, hfixed⟩ := stationColumn_resolvent K F
    (stationColumnAction_smooth A B q r hq hr) (contDiff_pi.mpr hf)
    (fun s => (hKBound s).trans_lt h)
  have heq (s : ℝ) : z s = F s - K s (z s) := (hfixed s (z s)).mp rfl
  have hEval (s : ℝ) (g : Column) (i : Fin 2) (p : ℝ × ℝ) :
      (F s - K s g) i p = f i s p -
        ∑ j, (q i j s p * A (g j) p + r i j s p * B (g j) p) := by
    change f i s p - K s g i p = _
    exact congrArg (f i s p - ·) (stationColumnAction_eval A B _ _ g i p)
  refine ⟨fun i s => z s i, contDiff_pi.mp hz, ?_, ?_, ?_⟩
  · intro i
    have hi := congrFun (heq 0) i
    change z 0 i = f i 0 - K 0 (z 0) i at hi
    rwa [stationColumnAction_apply] at hi
  · intro i s p
    let w : Column := fun j => (z 0 j).compContinuous ⟨fun x => (x.1+s,x.2), by fun_prop⟩
    have hw (j : Fin 2) (x : ℝ × ℝ) : w j x = z 0 j (x.1+s,x.2) := rfl
    have hwEq : w = F s - K s w := by
      funext j
      ext x
      have hzero := congrArg (fun g : Column => g j (x.1+s,x.2)) (heq 0)
      rw [hEval] at hzero
      rw [hw, hEval, hf']
      rw [hzero]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [hq' j k s x, hr' j k s x, hA s (w k) (z 0 k) (hw k), hB s (w k) (z 0 k) (hw k)]
    have hShift := congrArg (fun g : Column => g i p) ((hfixed s w).mpr hwEq)
    exact hShift.symm.trans (hw i p)
  · let step (g : Column) := F 0 - K 0 g
    let cost : ℝ≥0 := ⟨2 * (M * ‖A‖ + M * ‖B‖), by positivity⟩
    have hcontract : ContractingWith cost step :=
      ⟨h, LipschitzWith.of_dist_le_mul fun g k => by
        rw [dist_eq_norm, dist_eq_norm]
        change ‖(F 0 - K 0 g) - (F 0 - K 0 k)‖ ≤
          (2 * (M * ‖A‖ + M * ‖B‖)) * ‖g-k‖
        rw [sub_sub_sub_cancel_left, ← map_sub]
        exact ((K 0).le_of_opNorm_le (hKBound 0) (k-g)).trans_eq
          (congrArg (_ * ·) (norm_sub_rev k g))⟩
    let D : Set Column := ⋂ i, ⋂ p ∈ S, {g : Column | g i p = 0}
    have hDmem {g : Column} : g ∈ D ↔ ∀ i, ∀ p ∈ S, g i p = 0 := by
      simp only [D, mem_iInter, mem_ofPred_eq]
    have hD : IsClosed D := isClosed_iInter fun i =>
      isClosed_biInter fun p _ => isClosed_eq
        ((BoundedContinuousFunction.lipschitz_eval_const p).continuous.comp (continuous_apply i))
        continuous_const
    have hmap : MapsTo step D D := by
      intro g hg
      apply hDmem.mpr
      intro i p hp
      change (F 0 - K 0 g) i p = 0
      rw [hEval, hS i p hp]
      have hrow (j : Fin 2) :
          q i j 0 p * A (g j) p + r i j 0 p * B (g j) p = 0 := by
        rw [hAS (g j) (hDmem.mp hg j) p hp, hBS (g j) (hDmem.mp hg j) p hp]
        simp
      simp only [hrow, Finset.sum_const_zero, sub_zero]
    have hzero : (0 : Column) ∈ D := hDmem.mpr fun _ _ _ => rfl
    have hzfixed : IsFixedPt step (z 0) := (heq 0).symm
    have ht : Tendsto (fun n : ℕ => step^[n] 0) atTop (𝓝 (z 0)) := by
      rw [hcontract.fixedPoint_unique hzfixed]
      exact hcontract.tendsto_iterate_fixedPoint 0
    exact hDmem.mp (hD.mem_of_tendsto ht (Eventually.of_forall fun n => hmap.iterate n hzero))

end QG.Scalar.Measurements.Stations
