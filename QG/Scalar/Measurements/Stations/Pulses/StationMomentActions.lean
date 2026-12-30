import QG.Scalar.Measurements.Stations.Pulses.StationMomentCore

/-! Symmetric ladder actions on the algebraic span of orthogonal columns. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

variable {ι : Type} {H K : Hilbert}

/-- Raising and lowering are adjoints on column pairs, including the zero boundary. -/
private theorem stationMomentActions_raise (V : (ι → ℕ) → Iso K H)
    (ho : ∀ m n, m ≠ n → ∀ v z, ⟪V m v,V n z⟫_ℂ = 0)
    (i : ι) (s : Bool) (m n : ι → ℕ) (v z : K.E) :
    ⟪stationMomentStep s (m i) true • V (changeNumber m i (m i+1)) v,V n z⟫_ℂ =
      ⟪V m v,stationMomentStep s (n i) false • V (changeNumber n i (n i-1)) z⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right]
  by_cases hmn : changeNumber m i (m i+1) = n
  · subst n
    have hnumber : changeNumber m i (m i+1) i = m i+1 := by simp [changeNumber]
    have hpred : changeNumber (changeNumber m i (m i+1)) i
        (changeNumber m i (m i+1) i - 1) = m := by
      simp [changeNumber, Function.update_eq_self]
    have hcoef : (starRingEnd ℂ) (stationMomentStep s (m i) true) =
        stationMomentStep s (m i+1) false := by
      cases s <;> simp [stationMomentStep]
    rw [hpred, hnumber, hcoef, (V (changeNumber m i (m i+1))).inner_map_map,
      (V m).inner_map_map]
  · rw [ho _ _ hmn, mul_zero]
    by_cases hn : n i = 0
    · simp [hn, stationMomentStep]
    · have hne : m ≠ changeNumber n i (n i-1) := by
        intro he
        apply hmn
        rw [he]
        simp [changeNumber, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), Function.update_eq_self]
      rw [ho _ _ hne, mul_zero]

theorem stationMomentActions {ι : Type} {H K : Hilbert}
    (V : (ι → ℕ) → Iso K H)
    (ho : ∀ m n, m ≠ n → ∀ v z, ⟪V m v,V n z⟫_ℂ = 0) :
    let E := stationMomentCore (fun n => V n)
    ∃ R : ι × Bool → Module.End ℂ H.E, StationMomentLadder (fun n => V n) R ∧
      ∀ i v, v ∈ E → R i v ∈ E ∧ ∀ z ∈ E, ⟪R i v,z⟫_ℂ = ⟪v,R i z⟫_ℂ := by
  let J : ((ι → ℕ) →₀ K.E) →ₗ[ℂ] H.E := Finsupp.lsum ℂ (fun n => (V n).toLinearMap)
  let adj (n : ι → ℕ) := (V n).toContinuousLinearMap.adjoint
  have hrecover (n : ι → ℕ) : (adj n).toLinearMap.comp J = Finsupp.lapply n := by
    apply Finsupp.lhom_ext
    intro m v
    simp only [LinearMap.comp_apply, J, Finsupp.lsum_single, Finsupp.lapply_apply]
    apply ext_inner_left ℂ
    intro z
    change ⟪z,adj n (V m v)⟫_ℂ = ⟪z,Finsupp.single m v n⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
    by_cases hmn : n = m
    · subst m
      rw [(V n).inner_map_map, Finsupp.single_eq_same]
    · rw [ho n m hmn, Finsupp.single_eq_of_ne hmn, inner_zero_right]
  have hJ : Function.Injective J := by
    intro u v h
    ext n
    calc
      u n = adj n (J u) := (LinearMap.congr_fun (hrecover n) u).symm
      _ = adj n (J v) := congrArg (adj n) h
      _ = v n := LinearMap.congr_fun (hrecover n) v
  obtain ⟨B,hB⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  let L (j : ι × Bool) : ((ι → ℕ) →₀ K.E) →ₗ[ℂ] H.E := Finsupp.lsum ℂ fun n =>
    stationMomentStep j.2 (n j.1) true • (V (changeNumber n j.1 (n j.1+1))).toLinearMap +
    stationMomentStep j.2 (n j.1) false • (V (changeNumber n j.1 (n j.1-1))).toLinearMap
  let R (j : ι × Bool) : Module.End ℂ H.E := (L j).comp B
  have hladder : StationMomentLadder (fun n => V n) R := by
    intro i s n v
    have hcolumn : B (V n v) = Finsupp.single n v := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, J, Finsupp.lsum_single,
        LinearIsometry.coe_toLinearMap] using
        LinearMap.congr_fun hB (Finsupp.single n v)
    simp only [R, LinearMap.comp_apply, hcolumn, L, Finsupp.lsum_single,
      LinearMap.add_apply, LinearMap.smul_apply, LinearIsometry.coe_toLinearMap]
  let E := stationMomentCore (fun n => V n)
  have hcolumn (n : ι → ℕ) (v : K.E) : V n v ∈ E := Submodule.subset_span ⟨(n,v), rfl⟩
  have hinv (j : ι × Bool) : E ≤ E.comap (R j) := by
    obtain ⟨i,s⟩ := j
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨n,v⟩, rfl⟩
    change R (i,s) (V n v) ∈ E
    rw [hladder i s n v]
    exact E.add_mem (E.smul_mem _ (hcolumn _ v)) (E.smul_mem _ (hcolumn _ v))
  have hpair (j : ι × Bool) (m n : ι → ℕ) (v z : K.E) :
      ⟪R j (V m v),V n z⟫_ℂ = ⟪V m v,R j (V n z)⟫_ℂ := by
    obtain ⟨i,s⟩ := j
    have hdown :
        ⟪stationMomentStep s (m i) false • V (changeNumber m i (m i-1)) v,V n z⟫_ℂ =
          ⟪V m v,stationMomentStep s (n i) true • V (changeNumber n i (n i+1)) z⟫_ℂ := by
      simpa only [inner_conj_symm] using
        (congrArg (starRingEnd ℂ) (stationMomentActions_raise V ho i s n m z v)).symm
    rw [hladder i s m v, hladder i s n z, inner_add_left, inner_add_right,
      stationMomentActions_raise V ho i s m n v z, hdown, add_comm]
  have hlinear (j : ι × Bool) (v z : H.E) (hz : z ∈ E)
      (hcol : ∀ n u, ⟪R j v,V n u⟫_ℂ = ⟪v,R j (V n u)⟫_ℂ) :
      ⟪R j v,z⟫_ℂ = ⟪v,R j z⟫_ℂ :=
    LinearMap.eqOn_span (f := (innerSL ℂ (R j v)).toLinearMap)
      (g := (innerSL ℂ v).toLinearMap.comp (R j)) (by
        rintro _ ⟨⟨n,u⟩,rfl⟩
        exact hcol n u) hz
  refine ⟨R, hladder, fun i v hv => ⟨hinv i hv, fun z hz => hlinear i v z hz ?_⟩⟩
  intro n u
  simpa only [inner_conj_symm] using
    (congrArg (starRingEnd ℂ) (hlinear i (V n u) v hv (fun m t => hpair i n m u t))).symm

end QG.Scalar.Measurements.Stations
