import QG.Scalar.Measurements.Stations.Pulses.StationMomentClosed
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

/-! Transport two aligned number cores through their common Stone generator. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical.StationFlags
open private stationMomentClosed from QG.Scalar.Measurements.Stations.Pulses.StationMomentClosed
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private isometryOfGram_exists from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem stationMomentBridge_transport {ι : Type} [Fintype ι] {I Z H : Hilbert}
    (T : Columns Z (ι → ℕ)) (J : Unitary I T.rem)
    (A : (ι → ℕ) → Iso I H) (L : Iso Z H) (hL : ∀ n v, L (T.V n (J v)) = A n v)
    (C : AxisIndex ι → Module.End ℂ Z.E) (hC : StationMomentLadder (fun n => T.V n) C)
    (R : AxisIndex ι → Module.End ℂ H.E) (hR : StationMomentLadder (fun n => A n) R)
    (z : Z.E) (hz : z ∈ stationMomentCore (fun n => T.V n)) :
    L z ∈ stationMomentCore (fun n => A n) ∧
    ∀ p, L (stationMomentAxis C p z) = stationMomentAxis R p (L z) := by
  have hMem : stationMomentCore (fun n => T.V n) ≤
      (stationMomentCore (fun n => A n)).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,u⟩,rfl⟩
    obtain ⟨v,rfl⟩ := J.surjective u
    change L (T.V n (J v)) ∈ stationMomentCore (fun n => A n)
    rw [hL]
    exact Submodule.subset_span ⟨(n,v),rfl⟩
  have hAxis (j : AxisIndex ι) : L (C j z) = R j (L z) := by
    refine LinearMap.eqOn_span (f := L.toLinearMap.comp (C j))
      (g := (R j).comp L.toLinearMap) ?_ hz
    rintro _ ⟨⟨n,u⟩,rfl⟩
    obtain ⟨i,s⟩ := j
    obtain ⟨v,rfl⟩ := J.surjective u
    change L (C (i,s) (T.V n (J v))) = R (i,s) (L (T.V n (J v)))
    rw [hC i s n,map_add,map_smul,map_smul,hL,hL,hL,hR i s n]
  refine ⟨hMem hz, fun p => ?_⟩
  simp only [stationMomentAxis,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,hAxis]

theorem stationMomentBridge {ι : Type} [Fintype ι] {I H : Hilbert}
    (A B : (ι → ℕ) → Iso I H)
    (ha : ∀ m n, m ≠ n → ∀ x y, ⟪A m x,A n y⟫_ℂ = 0)
    (hb : ∀ m n, m ≠ n → ∀ x y, ⟪B m x,B n y⟫_ℂ = 0)
    (R S : AxisIndex ι → Module.End ℂ H.E)
    (hR : StationMomentLadder (fun n => A n) R)
    (hS : StationMomentLadder (fun n => B n) S)
    (U V : Unitary H H) :
    ∃ D : Op H,
      (∀ n v, D (U (A n v)) = V (B n v)) ∧
      (∀ n v, D.adjoint (V (B n v)) = U (A n v)) ∧
      ∀ (p : AxisIndex ι → ℝ) (x y x' y' : H.E),
        (∀ u ∈ stationMomentCore (fun n => A n),
          ⟪x,U u⟫_ℂ = ⟪y,U (stationMomentAxis R p u)⟫_ℂ) →
        (∀ u ∈ stationMomentCore (fun n => B n),
          ⟪x',V u⟫_ℂ = ⟪y',V (stationMomentAxis S p u)⟫_ℂ) →
        ⟪x',D y⟫_ℂ = ⟪y',D x⟫_ℂ := by
  obtain ⟨Z,L,T,J,hL,_⟩ := stationMomentClosed A ha
  let f (q : (ι → ℕ) × T.rem.E) := B q.1 (J.symm q.2)
  have hGram : Matrix.gram ℂ (fun q : (ι → ℕ) × T.rem.E => T.V q.1 q.2) =
      Matrix.gram ℂ f := by
    apply Matrix.ext
    rintro ⟨m,u⟩ ⟨n,v⟩
    simp only [Matrix.gram_apply, f]
    by_cases h : m = n
    · subst n
      rw [(T.V m).inner_map_map, (B m).inner_map_map, J.symm.inner_map_map]
    · rw [T.orthogonal m n h, hb m n h]
  obtain ⟨M,hM⟩ := isometryOfGram_exists f (stationColumns_total T) hGram
  have hB (n : ι → ℕ) (v : I.E) : M (T.V n (J v)) = B n v := by
    simpa only [f, LinearIsometryEquiv.symm_apply_apply] using hM (n,J v)
  let W : Iso Z H := U.toLinearIsometry.comp L
  let W' : Iso Z H := V.toLinearIsometry.comp M
  let P := W.toContinuousLinearMap
  let Q := W'.toContinuousLinearMap
  let D : Op H := Q.comp P.adjoint
  have hP (n : ι → ℕ) (v : I.E) : W (T.V n (J v)) = U (A n v) := by
    change U (L (T.V n (J v))) = _
    rw [hL]
  have hQ (n : ι → ℕ) (v : I.E) : W' (T.V n (J v)) = V (B n v) := by
    change V (M (T.V n (J v))) = _
    rw [hB]
  refine ⟨D, ?_, ?_, ?_⟩
  · intro n v
    rw [← hP, ← hQ]
    change W' (P.adjoint (W (T.V n (J v)))) = _
    rw [adjointIso W]
  · intro n v
    rw [← hQ, ← hP]
    change (Q.comp P.adjoint).adjoint (W' (T.V n (J v))) = _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    change W (Q.adjoint (W' (T.V n (J v)))) = _
    rw [adjointIso W']
  · intro p x y x' y' hxy hxy'
    obtain ⟨C,hC,hSym⟩ := stationMomentActions T.V T.orthogonal
    obtain ⟨G,_,_,hCore,hG⟩ := stationMomentAxisStone T C hC
      (fun i z hz => (hSym i z hz).2) p
    have hWeak (F : (ι → ℕ) → Iso I H) (R₀ : AxisIndex ι → Module.End ℂ H.E)
        (hF : StationMomentLadder (fun n => F n) R₀)
        (L₀ : Iso Z H) (hL₀ : ∀ n v, L₀ (T.V n (J v)) = F n v)
        (U₀ : Unitary H H) (a b : H.E)
        (h : ∀ u ∈ stationMomentCore (fun n => F n),
          ⟪a,U₀ u⟫_ℂ = ⟪b,U₀ (stationMomentAxis R₀ p u)⟫_ℂ) :
        let K := (U₀.toLinearIsometry.comp L₀).toContinuousLinearMap
        Graph G.operator (K.adjoint b) (K.adjoint a) := by
      dsimp only
      apply (hCore.test (G.real id measurable_id) _ _).mpr
      intro z hz t ht
      obtain ⟨hMem,hAxis⟩ := stationMomentBridge_transport T J F L₀ hL₀ C hC R₀ hF z hz
      rw [← graphUnique (hG z hz) ht, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left]
      change ⟪a,U₀ (L₀ z)⟫_ℂ = ⟪b,U₀ (L₀ (stationMomentAxis C p z))⟫_ℂ
      rw [hAxis]
      exact h (L₀ z) hMem
    have hAZ : Graph G.operator (P.adjoint y) (P.adjoint x) := hWeak A R hR L hL U x y hxy
    have hBZ : Graph G.operator (Q.adjoint y') (Q.adjoint x') := hWeak B S hS M hB V x' y' hxy'
    change ⟪x',Q (P.adjoint y)⟫_ℂ = ⟪y',Q (P.adjoint x)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left Q, ← ContinuousLinearMap.adjoint_inner_left Q]
    exact symmetricPair (realSymmetric G (f := id) measurable_id) hBZ hAZ

end QG.Scalar.Measurements.Stations
