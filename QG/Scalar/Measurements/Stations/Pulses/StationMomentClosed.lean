import QG.Scalar.Measurements.Stations.Pulses.StationMomentCorrection
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

/-! Close the occupied number columns inside the installed joint space.
The correcting unitary acts as the identity on their orthogonal complement. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Canonical.StationFlags
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι : Type} {H I : Hilbert}

private theorem stationMomentClosed (V : (ι → ℕ) → Iso I H)
    (ho : ∀ m n, m ≠ n → ∀ x y, ⟪V m x,V n y⟫_ℂ = 0) :
    ∃ (Z : Hilbert) (L : Iso Z H) (T : Columns Z (ι → ℕ)) (J : Unitary I T.rem),
      (∀ n v, L (T.V n (J v)) = V n v) ∧
      ∀ y, y ∈ stationMomentCore (fun n => V n) ↔
        ∃ z ∈ stationMomentCore (fun n => T.V n), L z = y := by
  let E := stationMomentCore (fun n => V n)
  let D := E.topologicalClosure
  let : CompleteSpace D := E.isClosed_topologicalClosure.completeSpace_coe
  let Z : Hilbert := { E := D }
  let L : Iso Z H := D.subtypeₗᵢ
  have hD (n : ι → ℕ) (v : I.E) : V n v ∈ D :=
    E.le_topologicalClosure (Submodule.subset_span ⟨(n,v),rfl⟩)
  let W (n : ι → ℕ) : Iso I Z :=
    { toLinearMap := (V n).toLinearMap.codRestrict D (hD n)
      norm_map' := fun v => (V n).norm_map v }
  let E' := stationMomentCore (fun n => W n)
  have hmap : E'.map L.toLinearMap = E := by
    unfold E' stationMomentCore
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have htotal : Dense (Submodule.span ℂ (⋃ n, Set.range (W n)) : Set Z.E) := by
    let e : E →ₗ[ℂ] D := Submodule.inclusion E.le_topologicalClosure
    have he : DenseRange e := by
      apply (denseRange_inclusion_iff (s := (E : Set H.E)) E.le_topologicalClosure).mpr
      rw [Submodule.topologicalClosure_coe]
    refine he.mono ?_
    rintro _ ⟨v,rfl⟩
    have hv : v.val ∈ E'.map L.toLinearMap := hmap.symm ▸ v.property
    obtain ⟨z,hz,heq⟩ := Submodule.mem_map.mp hv
    have heq' : z = e v := L.injective heq
    rw [← heq']
    refine Submodule.span_mono ?_ hz
    rintro _ ⟨⟨n,x⟩,rfl⟩
    exact Set.mem_iUnion.mpr ⟨n,x,rfl⟩
  let T : Columns Z (ι → ℕ) := ⟨I,W,ho,htotal⟩
  refine ⟨Z,L,T,LinearIsometryEquiv.refl ℂ I.E,fun _ _ => rfl,fun y => ?_⟩
  change y ∈ E ↔ y ∈ E'.map L.toLinearMap
  rw [hmap]

private theorem stationMomentExtend {Z : Hilbert} (L : Iso Z H) (U : Unitary Z Z) :
    ∃ W : Unitary H H, ∀ z, W (L z) = L (U z) := by
  let P := L.toContinuousLinearMap.adjoint
  let A (V : Unitary Z Z) := (LinearMap.id : Module.End ℂ H.E) +
    L.toLinearMap.comp ((V.toLinearEquiv.toLinearMap - LinearMap.id).comp P.toLinearMap)
  have ha (V : Unitary Z Z) (x : H.E) : A V x = x + L (V (P x) - P x) := rfl
  have hL (x : H.E) (z : Z.E) : ⟪x,L z⟫_ℂ = ⟪P x,z⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left L.toContinuousLinearMap z x).symm
  have hR (z : Z.E) (x : H.E) : ⟪L z,x⟫_ℂ = ⟪z,P x⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap z x).symm
  have hi (x y : H.E) : ⟪A U x,A U y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [ha,ha,inner_add_left,inner_add_right,inner_add_right,L.inner_map_map,hL,hR]
    simp only [inner_sub_left,inner_sub_right,U.inner_map_map]
    abel
  let B := (A U).isometryOfInner hi
  have hp (z : Z.E) : P (L z) = z := adjointIso L z
  have hs : Function.Surjective B := by
    intro x
    refine ⟨A U.symm x,?_⟩
    change A U (A U.symm x) = x
    rw [ha,ha,map_add,hp,add_sub_cancel,U.apply_symm_apply,map_sub,map_sub]
    abel
  refine ⟨LinearIsometryEquiv.ofSurjective B hs,fun z => ?_⟩
  change A U (L z) = L (U z)
  rw [ha,hp,map_sub,add_sub_cancel]

/-- On arbitrary orthogonal stock columns the same one correction transfers
every weak terminal test. Its bound is uniform over spectator vectors and
all superpositions with the specified occupation pattern. -/
theorem stationMomentStockCorrection {a : ℕ} (ha : 14 ≤ a) :
    ∃ C ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] {H I : Hilbert} (V : (ι → ℕ) → Iso I H),
    (∀ m n, m ≠ n → ∀ x y, ⟪V m x,V n y⟫_ℂ = 0) →
    ∀ (K M : Matrix (AxisIndex ι) (AxisIndex ι) ℝ), Mᵀ = M →
    (-4:ℝ) • (M * symplecticMatrix ι) = -K →
    ∀ (q : ι → Option Bit),
    let E := stationMomentCore (fun n => V n)
    ∃ (R : AxisIndex ι → Module.End ℂ H.E) (U : Unitary H H),
      StationMomentLadder (fun n => V n) R ∧
      (∀ {σ : Type} [Fintype σ] (b : σ → ι → Option Bit),
        Function.Injective b → (∀ t i, (q i).isSome = (b t i).isSome) →
        ∀ v : σ → I.E, let z := stationMomentBare (fun n => V n) a b v
          ‖U z-z‖ ≤ C * stationHilbertSchmidt M * ‖z‖) ∧
      (∀ (P : Op H) (V' : Unitary H H), (∀ u ∈ E, P (V' u) = V' u) →
        ∀ n v, P (V' (U (V n v))) = V' (U (V n v))) ∧
      ∀ (p : AxisIndex ι → ℝ) (x y : H.E),
        (∀ u ∈ E, ⟪x,u⟫_ℂ = ⟪y,stationMomentAxis R (NormedSpace.exp K *ᵥ p) u⟫_ℂ) →
        ∀ u ∈ E, ⟪x,U u⟫_ℂ = ⟪y,U (stationMomentAxis R p u)⟫_ℂ := by
  obtain ⟨C,hC,h⟩ := stationMomentCorrection ha
  refine ⟨C,hC,?_⟩
  intro ι _ H I V ho K M hM hK q E
  obtain ⟨Z,L,T,J,hL,hE⟩ := stationMomentClosed V ho
  let D := stationMomentCore (fun n => T.V n)
  obtain ⟨S,U,hS,hBound,hTest⟩ := h T K M hM hK q
  obtain ⟨R,hR,_⟩ := stationMomentActions V ho
  obtain ⟨W,hW⟩ := stationMomentExtend L U
  have hm (j : AxisIndex ι) (z : Z.E) (hz : z ∈ D) : L (S j z) = R j (L z) := by
    refine LinearMap.eqOn_span (f := L.toLinearMap.comp (S j))
      (g := (R j).comp L.toLinearMap) ?_ hz
    rintro _ ⟨⟨n,x⟩,rfl⟩
    obtain ⟨i,s⟩ := j
    obtain ⟨x,rfl⟩ := J.surjective x
    change L (S (i,s) (T.V n (J x))) = R (i,s) (L (T.V n (J x)))
    rw [hS i s n,map_add,map_smul,map_smul,hL,hL,hL,hR i s n]
  have axis (p : AxisIndex ι → ℝ) (z : Z.E) (hz : z ∈ D) :
      L (stationMomentAxis S p z) = stationMomentAxis R p (L z) := by
    simp only [stationMomentAxis,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
      fun i => hm i z hz]
  refine ⟨R,W,hR,?_,?_,?_⟩
  · intro σ _ b hb hq v z
    let z' := stationMomentBare (fun n => T.V n) a b (fun j => J (v j))
    have hz : z = L z' := by
      simp only [z,z',stationMomentBare,stationMomentColumn,map_sum,map_smul,hL]
    rw [hz,hW,← map_sub,L.norm_map,L.norm_map]
    exact hBound b hb hq (fun j => J (v j))
  · intro P V' hP n v
    let F := V'.toLinearIsometry.toContinuousLinearMap.comp L.toContinuousLinearMap
    have hFix : P.comp F = F := by
      apply onTotal (stationColumns_total T)
      rintro ⟨m,y⟩
      exact hP _ ((hE _).mpr ⟨T.V m y,Submodule.subset_span ⟨(m,y),rfl⟩,rfl⟩)
    rw [← hL,hW]
    exact DFunLike.congr_fun hFix (U (T.V n (J v)))
  · intro p x y hxy u hu
    let P := L.toContinuousLinearMap.adjoint
    have hp (x : H.E) (z : Z.E) : ⟪P x,z⟫_ℂ = ⟪x,L z⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left L.toContinuousLinearMap z x
    obtain ⟨z,hz,rfl⟩ := (hE u).mp hu
    rw [hW,← axis p z hz,hW,← hp,← hp]
    apply hTest p (P x) (P y) _ z hz
    intro v hv
    rw [hp,hp,axis _ v hv]
    exact hxy (L v) ((hE _).mpr ⟨v,hv,rfl⟩)

end QG.Scalar.Measurements.Stations
