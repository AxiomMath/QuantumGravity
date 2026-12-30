import QG.Scalar.Measurements.Stations.Cells.StationColumnChange

/-! Propagation with the actual unitary suffix, including reverse prefixes and an insertion. -/

noncomputable section

open Set QG.ScalarModel QG.Boson
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {K Y : Hilbert}
  {J₀ : Split x.H K Y} {A A' B B' : Op Y} {C D δ ε : ℝ}

theorem stationUnitaryNorm (U : Unitary Y Y) : ‖unitaryOp U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => (U.norm_map v).le.trans_eq (one_mul _).symm

namespace StationColumnChange

theorem of_eq (x : Realized c) (J₀ : Split x.H K Y) (A : Op Y) :
    StationColumnChange x J₀ A A 0 := by
  refine ⟨le_rfl,?_⟩
  intro B C h z
  simp

theorem add (ha : StationColumnChange x J₀ A A' δ) (hb : StationColumnChange x J₀ B B' ε) :
    StationColumnChange x J₀ (A+B) (A'+B') (δ+ε) := by
  refine ⟨add_nonneg ha.1 hb.1,?_⟩
  intro X M hx z v
  rw [add_apply,add_apply,add_sub_add_comm,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha.2 hx z) (hb.2 hx z))

theorem smul (ha : StationColumnChange x J₀ A A' δ) (z : ℂ) :
    StationColumnChange x J₀ (z • A) (z • A') (‖z‖*δ) := by
  refine ⟨mul_nonneg (norm_nonneg _) ha.1,?_⟩
  intro X M hx r v
  rw [smul_apply,smul_apply,← smul_sub,norm_smul]
  exact (mul_le_mul_of_nonneg_left (ha.2 hx r) (norm_nonneg z)).trans_eq (by ring)

theorem sum {ι : Type} (s : Finset ι) (A A' : ι → Op Y) (δ : ι → ℝ)
    (h : ∀ i ∈ s, StationColumnChange x J₀ (A i) (A' i) (δ i)) :
    StationColumnChange x J₀ (∑ i ∈ s, A i) (∑ i ∈ s, A' i) (∑ i ∈ s, δ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using of_eq x J₀ 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

/-- Pay the cost of B on the original path and the norm of the new suffix A'. -/
theorem after (ha : StationColumnChange x J₀ A A' δ)
    (hB : StationWeylCost (originalSectors x) J₀ B D)
    {X : Op Y} {M : ℝ} (hx : StationWeylCost (originalSectors x) J₀ X M) (z : K.E) :
    let v := B (X (J₀.pair x.o z))
    ‖A' v - A v‖ ≤ δ * (‖B‖+D) * (‖X‖+M) * ‖z‖ := by
  have hδ := ha.1
  have hD := hB.1
  have hM := hx.1
  have h : ‖B*X‖ + (D*‖X‖ + ‖B‖*M) ≤ (‖B‖+D)*(‖X‖+M) := by
    nlinarith only [norm_mul_le B X,mul_nonneg hD hM]
  rw [mul_assoc δ (‖B‖+D)]
  exact (ha.2 (hB.mul hx) z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h hδ) (norm_nonneg _))

theorem mul (ha : StationColumnChange x J₀ A A' δ)
    (hb : StationColumnChange x J₀ B B' ε) (hB : StationWeylCost (originalSectors x) J₀ B D) :
    StationColumnChange x J₀ (A*B) (A'*B') (‖A'‖*ε + δ*(‖B‖+D)) := by
  have hδ := ha.1
  have hε := hb.1
  have hD := hB.1
  refine ⟨by positivity,?_⟩
  intro X M hx z v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,add_mul,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A' (B v)) _).trans
    (add_le_add ?_ (ha.after hB hx z))
  rw [← map_sub]
  exact ((A'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb.2 hx z)
    (norm_nonneg _))).trans_eq (by ring)

theorem symm {U V : Unitary Y Y}
    (h : StationColumnChange x J₀ (unitaryOp U) (unitaryOp V) δ)
    (hU : StationWeylCost (originalSectors x) J₀ (unitaryOp U) C) :
    StationColumnChange x J₀ (unitaryOp U.symm) (unitaryOp V.symm) (δ*(1+C)) := by
  have hδ := h.1
  have hC := hU.1
  refine ⟨by positivity,?_⟩
  intro X M hx z v
  have hM := hx.1
  change ‖V.symm v - U.symm v‖ ≤ _
  rw [← V.norm_map (V.symm v - U.symm v),map_sub,V.apply_symm_apply,norm_sub_rev]
  have he : ‖V (U.symm v) - U (U.symm v)‖ ≤ _ := h.after hU.symm hx z
  rw [U.apply_symm_apply] at he
  refine he.trans ?_
  gcongr
  exact stationUnitaryNorm _

/-- Uniform generator change on reached columns suffices at every stop.
The changed evolution need only be unitary and solve its own equation. -/
theorem evolve (U V : ℝ → Unitary Y Y) (G G' : ℝ → Op Y) {a b : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hStart : ∀ v, U a v = v) (hStart' : ∀ v, V a v = v)
    (hU : ∀ s ∈ Icc a b, ∀ v, HasDerivAt (fun r => U r v) (G s (U s v)) s)
    (hV : ∀ s ∈ Icc a b, ∀ v, HasDerivAt (fun r => V r v) (G' s (V s v)) s)
    (hG : ∀ s ∈ Icc a b, StationWeylCost (originalSectors x) J₀ (G s) C)
    (hΔ : ∀ s ∈ Icc a b, StationColumnChange x J₀ (G s) (G' s) δ)
    (t : ℝ) (ht : t ∈ Icc a b) :
    StationColumnChange x J₀ (unitaryOp (U t)) (unitaryOp (V t))
      ((t-a)*δ*(1+(t-a)*C)) := by
  have ht₀ := sub_nonneg.mpr ht.1
  refine ⟨by positivity,?_⟩
  intro X M hx z v
  have hM := hx.1
  let p (s : ℝ) := (V s).symm (U s v)
  let dp (s : ℝ) := (V s).symm (G s (U s v) - G' s (U s v))
  have hDeriv (s) (hs : s ∈ Icc a b) : HasDerivAt p (dp s) s := by
    apply Fields.inverse_unitary_column_deriv (fun w => (hV s hs w).continuousAt) _ (hU s hs v)
    simpa only [p, LinearIsometryEquiv.apply_symm_apply] using hV s hs (p s)
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hBound (s) (hs : s ∈ Ico a t) :
      ‖dp s‖ ≤ δ*(1+(t-a)*C)*(‖X‖+M)*‖z‖ := by
    obtain ⟨hk,_⟩ := StationWeylCost.evolve U G hC hStart hU hG s
      (hsub (Ico_subset_Icc_self hs))
    dsimp only [dp]
    rw [LinearIsometryEquiv.norm_map,norm_sub_rev]
    refine ((hΔ s (hsub (Ico_subset_Icc_self hs))).after hk hx z).trans ?_
    gcongr
    · exact stationUnitaryNorm _
    · exact hs.2.le
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hDeriv s (hsub hs)).hasDerivWithinAt)
    hBound t ⟨ht.1,le_rfl⟩
  have hInit : p a = v := (V a).symm_apply_eq.mpr ((hStart v).trans (hStart' v).symm)
  rw [hInit,← (V t).norm_map (p t - v),map_sub,show V t (p t) = U t v from
    (V t).apply_symm_apply _,norm_sub_rev] at h
  exact h.trans_eq (by ring)

end StationColumnChange

end QG.Scalar.Measurements.Stations
