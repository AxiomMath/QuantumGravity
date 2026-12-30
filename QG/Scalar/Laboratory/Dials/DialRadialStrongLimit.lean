import QG.Scalar.Laboratory.Dials.DialOrderedConvergence
import QG.Scalar.Laboratory.Dials.DialRadialAssembly
import QG.Scalar.Laboratory.Dials.DialOrderedBlockUnion

/-! Strong approximation on the sectors supported by the chosen radial bands. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Recognition
open private radialPut radialTake radialPut_take radialAssembly_put from QG.Scalar.Laboratory.Dials.DialRadialAssembly
open private AmbientSector sectorRep from QG.Boson.Completion
open private dialOrderedRep_sub dialOrderedRep_zero from QG.Scalar.Laboratory.Dials.DialOrderedBlockUnion
open private ambient_eq from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

private theorem dialOrderedMap_eqOn_finite_union {I : Type*} {n : ℕ}
    (S : I → Fin n → Set Space3) (hS : ∀ p j, MeasurableSet (S p j))
    (A B : dialScreen →L[ℂ] dialScreen)
    (hEq : ∀ p j v, A (dialScreenMask (hS p j) v) = B (dialScreenMask (hS p j) v))
    (t : Finset I) (v : dialOrderedSpace n)
    (hv : ∀ᵐ k ∂volume, (∀ p ∈ t, k ∉ univ.pi (S p)) → sectorRep (v : AmbientSector n) k = 0) :
    dialOrderedMap A n v = dialOrderedMap B n v := by
  classical
  induction t using Finset.induction_on generalizing v with
  | empty =>
    have hz : v = 0 := by
      apply Subtype.ext
      apply ambient_eq
      filter_upwards [hv, dialOrderedRep_zero n] with k hk h0
      exact (hk (by simp)).trans h0.symm
    simp [hz]
  | insert p t _ ih =>
    let P := dialOrderedMask (hS p)
    have hP : (dialOrderedMap A n).comp P = (dialOrderedMap B n).comp P := by
      apply onTotal (dialOrderedPoint_total n)
      intro f
      simp only [P, ContinuousLinearMap.comp_apply, dialOrderedMask_point, dialOrderedMap_point,
        Function.comp_def, hEq]
    have hU := DFunLike.congr_fun hP v
    change dialOrderedMap A n (P v) = dialOrderedMap B n (P v) at hU
    have hRest : ∀ᵐ k ∂volume, (∀ j ∈ t, k ∉ univ.pi (S j)) →
        sectorRep ((v - P v : dialOrderedSpace n) : AmbientSector n) k = 0 := by
      filter_upwards [hv, dialOrderedRep_sub v (P v), dialOrderedMask_rep (hS p) v]
        with k hV hSub hMask hOut
      change sectorRep (P v : AmbientSector n) k = _ at hMask
      rw [hSub, Pi.sub_apply, hMask]
      by_cases hIn : k ∈ univ.pi (S p)
      · rw [indicator_of_mem hIn, sub_self]
      · rw [indicator_of_notMem hIn, sub_zero]
        exact hV fun j hj => (Finset.mem_insert.mp hj).elim (fun h => by simpa only [h] using hIn) (hOut j)
    have hW := ih (v - P v) hRest
    rw [← sub_add_cancel v (P v), map_add, map_add, hW, hU]

/-- Uniformly bounded local radial smoothers converge strongly on the compound
support, even if the finitely many bands have finite radial reach. -/
theorem dialRadialAssembly_ordered_tendsto {J : Type*} {l : Filter J}
    {ι : Type} [Fintype ι] (a b : ι → ℝ)
    (M : ∀ i, J → dialRadialSpace (a i) (b i) →L[ℂ] dialRadialSpace (a i) (b i))
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i) (hNorm : ∀ i q, ‖M i q‖ ≤ C i)
    (hM : ∀ i v, Tendsto (fun q => M i q v) l (𝓝 v))
    (hDisj : Pairwise fun i j => Disjoint (dialRadialBand (a i) (b i)) (dialRadialBand (a j) (b j)))
    (n : ℕ) (t : Finset (Fin n → ι)) (v : dialOrderedSpace n)
    (hv : ∀ᵐ k ∂volume, (∀ p ∈ t, k ∉ univ.pi (fun j => dialRadialBand (a (p j)) (b (p j)))) →
      sectorRep (v : AmbientSector n) k = 0) :
    Tendsto (fun q => dialOrderedMap (dialRadialAssembly a b (fun i => M i q)) n v) l (𝓝 v) := by
  let A q := dialRadialAssembly a b (fun i => M i q)
  let P := dialRadialAssembly a b (fun i => ContinuousLinearMap.id ℂ (dialRadialSpace (a i) (b i)))
  let R := ContinuousLinearMap.id ℂ dialScreen - P
  let B q := A q + R
  let K := (∑ i, ‖radialPut (a i) (b i)‖ * (C i * ‖radialTake (a i) (b i)‖)) + ‖R‖
  have hK : 0 ≤ K := add_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg (radialPut (a i) (b i)))
      (mul_nonneg (hC i) (norm_nonneg (radialTake (a i) (b i))))) (norm_nonneg R)
  have hB q : ‖B q‖ ≤ K := by
    apply (norm_add_le (A q) R).trans
    refine add_le_add ?_ le_rfl
    change ‖∑ i, (radialPut (a i) (b i)).comp ((M i q).comp (radialTake (a i) (b i)))‖ ≤
      ∑ i, ‖radialPut (a i) (b i)‖ * (C i * ‖radialTake (a i) (b i)‖)
    refine (norm_sum_le Finset.univ (fun i : ι =>
      (radialPut (a i) (b i)).comp ((M i q).comp (radialTake (a i) (b i))))).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    let U := radialPut (a i) (b i)
    let V := radialTake (a i) (b i)
    change ‖U.comp ((M i q).comp V)‖ ≤ ‖U‖ * (C i * ‖V‖)
    calc
      _ ≤ ‖U‖ * ‖(M i q).comp V‖ := ContinuousLinearMap.opNorm_comp_le U _
      _ ≤ ‖U‖ * (‖M i q‖ * ‖V‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le (M i q) V) (norm_nonneg U)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hNorm i q) (norm_nonneg V)) (norm_nonneg U)
  have hStrong (u : dialScreen) : Tendsto (fun q => B q u) l (𝓝 u) := by
    have hLocal (i : ι) : Tendsto (fun q => radialPut (a i) (b i)
        (M i q (radialTake (a i) (b i) u))) l
        (𝓝 (radialPut (a i) (b i) (radialTake (a i) (b i) u))) :=
      ((radialPut (a i) (b i)).continuous.continuousAt.tendsto.comp (hM i _))
    have hA : Tendsto (fun q => A q u) l (𝓝 (P u)) := by
      simpa only [A, P, dialRadialAssembly, sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using tendsto_finsetSum Finset.univ fun i _ => hLocal i
    have hR : P u + R u = u := by
      change P u + (u - P u) = u
      abel
    simpa only [B, add_apply, hR] using hA.add (tendsto_const_nhds (x := R u))
  have hFix (i : ι) (z : dialRadialSpace (a i) (b i)) : P (radialPut (a i) (b i) z) =
      radialPut (a i) (b i) z := radialAssembly_put a b _ hDisj i z
  have hAgree q : dialOrderedMap (A q) n v = dialOrderedMap (B q) n v := by
    apply dialOrderedMap_eqOn_finite_union (fun p j => dialRadialBand (a (p j)) (b (p j)))
      (fun p j => (dialRadialBand_isOpen (a (p j)) (b (p j))).measurableSet)
      (A q) (B q) _ t v hv
    intro p j u
    rw [← radialPut_take]
    change A q (radialPut _ _ _) = A q (radialPut _ _ _) +
      (radialPut (a (p j)) (b (p j)) (radialTake (a (p j)) (b (p j)) u) - P (radialPut _ _ _))
    rw [hFix, sub_self, add_zero]
  exact (dialOrderedMap_tendsto hK hB hStrong n v).congr (fun q => (hAgree q).symm)

end QG.Scalar.Laboratory
