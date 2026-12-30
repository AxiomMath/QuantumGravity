import QG.Scalar.Measurements.Stations.Recovery.StationFiniteHead
import QG.Scalar.Measurements.Stations.Recovery.StationNormalLimit
import QG.Scalar.Measurements.Stations.Recovery.StationSwapTest
import QG.Scalar.Measurements.Stations.Recovery.StationCompressionAccess

/-! Normal finite registers from a comparison of two copies of the field. -/

noncomputable section

open Filter QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A single accessible channel accurate on the compressed tests admits a
normal finite register approximation on the same test list. -/
theorem stationFiniteCP_of_access {H : Hilbert} [Nontrivial H.E] {n : ℕ}
    (I : Iso (Dits n) H) (M N : Algebra H) (F : Channel H H) (hF : Accessible M F.pull)
    {δ : ℝ} (hδ : 0 < δ)
    (hApprox : ∀ (i j : Fin n) (T : Op H), T ∈ N → ‖T‖ ≤ 1 →
      ‖⟪I (ket i), (F.pull T - T) (I (ket j))⟫_ℂ‖ ≤ δ / 2) :
    StationFiniteCP I M N δ := by
  choose m hm A B hExact using (stationFiniteHead (H := H))
  let E (s : Finset H.E) := postChannel (B s) (A s)
  have hEntry (u v : H.E) : ∀ᶠ s in atTop, ∀ T : Op H,
      ⟪u, (E s).pull T v⟫_ℂ = ⟪u, T v⟫_ℂ := by
    filter_upwards [eventually_ge_atTop ({u,v} : Finset H.E)] with s hs T
    simp only [E, postChannel_pull]
    exact hExact s u (hs (by simp)) v (hs (by simp)) T
  have hList := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    stationNormalLimit atTop E hEntry F (I (ket i)) (I (ket j)) (half_pos hδ)
  obtain ⟨s,hs⟩ := hList.exists
  refine ⟨m s, hm s, A s, postChannel F (B s), fun T => ?_, ?_⟩
  · rw [postChannel_pull]
    exact hF _
  intro i j T hT hNorm
  have h₁ := hs i j T hNorm
  have h₂ := hApprox i j T hT hNorm
  simp only [E, postChannel_pull] at h₁
  rw [postChannel_pull, ← sub_add_sub_cancel (F.pull _) (F.pull T) T,
    add_apply, inner_add_right]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

/-- Exchange estimates need only hold on the original finite list.
The normal pullback permits selection of the register after the exchange. -/
theorem stationFiniteCP_of_swap {H R : Hilbert} {n : ℕ} (I : Iso (Dits n) H)
    (J : Split H H R) (M N : Algebra H) (U V : Unitary R R)
    (a b : H.E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hU : ∀ T ∈ commutant (M ∪ (fun A : Op H => A.adjoint) '' M),
      Commute (unitaryOp U) (J.left.pull T))
    (hV : ∀ T ∈ N, Commute (unitaryOp V) (J.right.pull T))
    {δ : ℝ} (hδ : 0 < δ)
    (hSwap : ∀ i, ‖U (J.pair (I (ket i)) a) - V (J.pair b (I (ket i)))‖ ≤ δ / 4) :
    StationFiniteCP I (generated M) N δ := by
  let _ : Nontrivial H.E := nontrivial_of_ne a 0 (by intro e; simp [e] at ha)
  obtain ⟨F,hF,hApprox⟩ := stationSwapTest J M N U V a b ha hb hU hV
  refine stationFiniteCP_of_access I _ _ F hF hδ ?_
  intro i j T hT hNorm
  have hUnit (k : Fin n) : ‖I (ket k)‖ = 1 :=
    (I.norm_map _).trans ((EuclideanSpace.basisFun (Fin n) ℂ).norm_eq_one k)
  apply (hApprox _ _ (hUnit i) (hUnit j) T hT hNorm).trans
  exact (add_le_add (hSwap i) (hSwap j)).trans (by linarith)

end QG.Scalar.Measurements.Stations
