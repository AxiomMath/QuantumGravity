import QG.Scalar.Scattering.Products.FieldCreate
import QG.Scalar.Scattering.Products.OrderedStability
import QG.ScalarModel.Waves

/-! The contracted crossing and pair removals disappear from the finite recurrence
when the adjoint opening against each incident leg tends to zero in operator norm. -/

noncomputable section

open Filter
open scoped Asymptotics Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private crossingSplit tensorMap_ext from QG.Scalar.Scattering.Products.OrderedCrossing

variable {H : Hilbert}

local notation "E" => H.E
local notation "K" => OrderedTensor H.E H.E

private theorem fieldCreate_pure_bounded {ι : Type*} {l : Filter ι} {x y : ι → E}
    (hx : BoundedAtFilter l x) (hy : BoundedAtFilter l y) :
    BoundedAtFilter l (fun t => orderedPure (x t) (y t)) := by
  apply Asymptotics.IsBigO.of_norm_left
  change (fun t => ‖orderedPure (x t) (y t)‖) =O[l] (fun _ => (1 : ℝ))
  simpa only [orderedPure_norm, Pi.one_apply, mul_one] using hx.norm_left.mul hy.norm_left

private theorem fieldCreate_map_zero {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {l : Filter ι} {g : ι → X}
    (F : X →L[ℂ] Y) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun t => F (g t)) l (𝓝 0) := by
  simpa only [Function.comp_def, map_zero] using (F.continuous.tendsto 0).comp hg

private theorem fieldCreate_tensor_stability {ι : Type*} (l : Filter ι) {n : ℕ}
    (F F₀ : K →L[ℂ] K) (G R : K →L[ℂ] E)
    (u r : ι → Fin n → E) (b d : ι → Finset (Fin n) → E) (o : E)
    (hu : ∀ i, ∃ C : ℝ, ∀ t, ‖u t i‖ ≤ C)
    (hr : ∀ i, ∃ C : ℝ, ∀ t, ‖r t i‖ ≤ C)
    (hf : ∀ i, Tendsto (fun t => (F-F₀) ∘L orderedInsert (r t i)) l (𝓝 0))
    (hg : ∀ i, Tendsto (fun t => G ∘L orderedInsert (r t i)) l (𝓝 0))
    (h0 : ∀ t, b t ∅ = o ∧ d t ∅ = o)
    (hb : ∀ t A, A ≠ ∅ → b t A = R
      (orderedTensorResponse (H := H) F G (u t) (r t) (b t) A))
    (hd : ∀ t A, A ≠ ∅ → d t A = R
      (orderedTensorResponse (H := H) F₀ 0 (u t) (r t) (d t) A)) :
    ∀ A, Tendsto (fun t => b t A - d t A) l (𝓝 0) := by
  have hBound (g : ι → E) (h : ∃ C : ℝ, ∀ t, ‖g t‖ ≤ C) :
      BoundedAtFilter l g := by
    obtain ⟨C, hC⟩ := h
    exact (show IsBoundedUnder (· ≤ ·) l (norm ∘ g) from
      ⟨C, eventually_map.mpr (Eventually.of_forall hC)⟩).isBigO_const one_ne_zero
  have hU (i : Fin n) : BoundedAtFilter l (fun t => u t i) := hBound _ (hu i)
  have hR (i : Fin n) : BoundedAtFilter l (fun t => r t i) := hBound _ (hr i)
  have hpure_zero (a : E) : orderedPure (0 : E) a = 0 := by simp [orderedPure]
  have hFree (t : ι) (A : Finset (Fin n)) (hA : A ≠ ∅) :
      d t A = R (∑ i ∈ A,
        (orderedPure (u t i) (d t (A.erase i)) + F₀ (orderedPure (r t i) (d t (A.erase i))))) := by
    simpa only [orderedTensorResponse, zero_apply, hpure_zero, Finset.sum_const_zero, add_zero]
      using hd t A hA
  have hAll (A : Finset (Fin n)) :
      ZeroAtFilter l (fun t => b t A - d t A) ∧ BoundedAtFilter l (fun t => d t A) := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases hA : A = ∅
      · subst A
        refine ⟨?_, (Asymptotics.isBigO_const_const o one_ne_zero l).congr_left
          (fun t => (h0 t).2.symm)⟩
        exact tendsto_const_nhds.congr (fun t => by rw [(h0 t).1, (h0 t).2, sub_self])
      · have hB (A' : Finset (Fin n)) (hA' : A' ⊂ A) :
            IsBoundedUnder (· ≤ ·) l (norm ∘ fun t => b t A') := by
          have hBd := (ih A' hA').1.boundedAtFilter.add (ih A' hA').2
          exact (show (fun t => b t A' - d t A' + d t A') =O[l] (1 : ι → ℝ) from hBd)
            |>.congr_left (fun t => sub_add_cancel (b t A') (d t A')) |>.isBoundedUnder_le
        let diff (t : ι) (i : Fin n) : E := b t (A.erase i) - d t (A.erase i)
        let response (t : ι) (i : Fin n) : K :=
          orderedPure (u t i) (diff t i) +
          F₀ (orderedPure (r t i) (diff t i)) +
          (F-F₀) (orderedPure (r t i) (b t (A.erase i))) +
          ∑ j ∈ A.filter (· < i),
            orderedPure (G (orderedPure (r t j) (r t i))) (b t ((A.erase i).erase j))
        have hResponse (i : Fin n) (hi : i ∈ A) : ZeroAtFilter l (fun t => response t i) := by
          have hRest := Finset.erase_ssubset hi
          have hDiff : Tendsto (fun t => diff t i) l (𝓝 0) := (ih _ hRest).1
          have hPure (a : ι → E) (ha : BoundedAtFilter l a) :
              Tendsto (fun t => orderedPure (a t) (diff t i)) l (𝓝 0) :=
            hDiff.op_zero_isBoundedUnder_le ha.isBoundedUnder_le (fun x y => orderedPure y x)
              (fun x y => by rw [orderedPure_norm, mul_comm])
          have hSingle := hPure _ (hU i)
          have hKeep := fieldCreate_map_zero F₀ (hPure _ (hR i))
          have hCross : ZeroAtFilter l (fun t => (F-F₀) (orderedPure (r t i) (b t (A.erase i)))) := by
            change Tendsto (fun t => ((F-F₀) ∘L orderedInsert (r t i)) (b t (A.erase i))) l (𝓝 0)
            exact (hf i).op_zero_isBoundedUnder_le (hB _ hRest)
              (fun (L : E →L[ℂ] K) z => L z) fun L z => L.le_opNorm z
          have hPair : ZeroAtFilter l (fun t => ∑ j ∈ A.filter (· < i),
              orderedPure (G (orderedPure (r t j) (r t i))) (b t ((A.erase i).erase j))) := by
            have hTerm (j : Fin n) : Tendsto (fun t => G (orderedPure (r t j) (r t i))) l (𝓝 0) := by
              change Tendsto (fun t => (G ∘L orderedInsert (r t j)) (r t i)) l (𝓝 0)
              exact (hg j).op_zero_isBoundedUnder_le (hR i).isBoundedUnder_le
                (fun (L : E →L[ℂ] E) z => L z) fun L z => L.le_opNorm z
            show Tendsto _ l (𝓝 0)
            simpa only [Finset.sum_const_zero] using
              tendsto_finsetSum (a := fun _ : Fin n => (0 : K)) (A.filter (· < i)) fun j _ =>
                (hTerm j).op_zero_isBoundedUnder_le
                  (hB _ (ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) hRest))
                  orderedPure fun x y => (orderedPure_norm x y).le
          exact (ZeroAtFilter.add (ZeroAtFilter.add hSingle hKeep) hCross).add hPair
        constructor
        · have hSum : Tendsto (fun t => ∑ i ∈ A, response t i) l (𝓝 0) := by
            simpa only [Finset.sum_const_zero] using
              tendsto_finsetSum (a := fun _ : Fin n => (0 : K)) A hResponse
          apply (fieldCreate_map_zero R hSum).congr
          intro t
          rw [hb t A hA, hFree t A hA, ← map_sub, orderedTensorResponse, ← Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          simp only [response, diff, orderedPure, TensorProduct.tmul_sub,
            UniformSpace.Completion.coe_sub, map_sub, sub_apply]
          abel_nf
        · let pure (i : Fin n) (t : ι) := orderedPure (u t i) (d t (A.erase i)) +
              F₀ (orderedPure (r t i) (d t (A.erase i)))
          have hPure (i : Fin n) (hi : i ∈ A) : pure i =O[l] (1 : ι → ℝ) := by
            have hRest := (ih _ (Finset.erase_ssubset hi)).2
            exact (fieldCreate_pure_bounded (hU i) hRest).add
              ((F₀.isBigO_comp _ l).trans (fieldCreate_pure_bounded (hR i) hRest))
          have hSum : (fun t => ∑ i ∈ A, pure i t) =O[l] (1 : ι → ℝ) :=
            (Asymptotics.IsBigO.sum hPure).congr_left fun t => Finset.sum_apply t A pure
          exact ((R.isBigO_comp _ l).trans hSum).congr_left (fun t => (hFree t A hA).symm)
  exact fun A => (hAll A).1

private theorem fieldCreate_crossing_difference (S : Sectors H) (T : Op H) (N : ℕ) (a : E) :
    (Complex.I • orderedCrossing S T N - Complex.I • fieldCreate S T N) ∘L orderedInsert a =
      -(Complex.I •
        (orderedTensorMap ((orderedOpening S T).adjoint ∘L orderedInsert a)
          (ContinuousLinearMap.id ℂ E) ∘L crossingSplit S N)) := by
  let I := ContinuousLinearMap.id ℂ E
  let Λ := orderedOpening S T
  let B := crossingSplit S N
  have hContract :
      orderedTensorMap Λ.adjoint I ∘L orderedAssociate ∘L orderedInsert a =
        orderedTensorMap (Λ.adjoint ∘L orderedInsert a) I := by
    apply tensorMap_ext
    intro x y
    simp only [ContinuousLinearMap.comp_apply, orderedInsert_apply, orderedAssociate_pure,
      orderedTensorMap_pure]
  apply ContinuousLinearMap.ext
  intro v
  have hSplit : orderedTensorMap I B (orderedInsert a v) = orderedInsert a (B v) := by
    simp only [orderedInsert_apply, orderedTensorMap_pure, I, ContinuousLinearMap.id_apply]
  have hApply :
      orderedTensorMap Λ.adjoint I (orderedAssociate (orderedInsert a (B v))) =
        orderedTensorMap (Λ.adjoint ∘L orderedInsert a) I (B v) :=
    DFunLike.congr_fun hContract (B v)
  simp only [orderedCrossing, fieldCreate, sub_apply, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply]
  change Complex.I • (_ - orderedTensorMap Λ.adjoint I
      (orderedAssociate (orderedTensorMap I B (orderedInsert a v)))) - Complex.I • _ =
    -(Complex.I • orderedTensorMap (Λ.adjoint ∘L orderedInsert a) I (B v))
  rw [hSplit, hApply, smul_sub]
  abel_nf

private theorem fieldCreate_crossing_tendsto {ι : Type*} {l : Filter ι} (S : Sectors H) (T : Op H)
    (N : ℕ) {a : ι → E}
    (ha : Tendsto (fun t => (orderedOpening S T).adjoint ∘L orderedInsert (a t)) l (𝓝 0)) :
    Tendsto (fun t => (Complex.I • orderedCrossing S T N - Complex.I • fieldCreate S T N) ∘L
      orderedInsert (a t)) l (𝓝 0) := by
  let f (t : ι) : E →L[ℂ] K :=
    (Complex.I • orderedCrossing S T N - Complex.I • fieldCreate S T N) ∘L orderedInsert (a t)
  change Tendsto f l (𝓝 0)
  refine (tendsto_zero_iff_norm_tendsto_zero (f := f)).2 ?_
  let I := ContinuousLinearMap.id ℂ E
  let B := crossingSplit S N
  let L (t : ι) := (orderedOpening S T).adjoint ∘L orderedInsert (a t)
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun t => (‖L t‖ * ‖I‖) * ‖B‖) (fun t => ?_) ?_
  · dsimp only [f]
    rw [fieldCreate_crossing_difference]
    let C : E →L[ℂ] K := orderedTensorMap (L t) I ∘L B
    change ‖-(Complex.I • C)‖ ≤ _
    calc
      _ ≤ ‖C‖ := by
        refine ContinuousLinearMap.opNorm_le_bound (-(Complex.I • C)) (norm_nonneg C) ?_
        intro v
        rw [neg_apply, smul_apply, norm_neg, norm_smul, Complex.norm_I, one_mul]
        exact C.le_opNorm v
      _ ≤ _ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (orderedTensorMap_norm_le (L t) I) (norm_nonneg B))
  · simpa only [zero_mul] using
      (((tendsto_zero_iff_norm_tendsto_zero.1 ha).mul (tendsto_const_nhds (x := ‖I‖))).mul
        (tendsto_const_nhds (x := ‖B‖)))

/-- At either time end, the full and creation-only recurrences agree in norm on
each fixed subset if the adjoint openings on the incident legs tend to zero. -/
theorem fieldCreate_limit (S : Sectors H) (T : Op H) (N : ℕ) (out : Bool) {n : ℕ}
    (u r : ℝ → Fin n → E) (b d : ℝ → Finset (Fin n) → E)
    (hu : ∀ i, ∃ C : ℝ, ∀ t, ‖u t i‖ ≤ C)
    (hr : ∀ i, ∃ C : ℝ, ∀ t, ‖r t i‖ ≤ C)
    (hOpen : ∀ i, Tendsto (fun t => (orderedOpening S T).adjoint ∘L orderedInsert (r t i))
      (times out) (𝓝 0))
    (h0 : ∀ t, b t ∅ = S.vac ∧ d t ∅ = S.vac)
    (hb : ∀ t A, A ≠ ∅ → b t A = orderedRecover S N
      (orderedTensorResponse (H := H) (Complex.I • orderedCrossing S T N)
        (-(orderedOpening S T).adjoint) (u t) (r t) (b t) A))
    (hd : ∀ t A, A ≠ ∅ → d t A = orderedRecover S N
      (orderedTensorResponse (H := H) (Complex.I • fieldCreate S T N) 0 (u t) (r t) (d t) A)) :
    ∀ A, Tendsto (fun t => b t A - d t A) (times out) (𝓝 0) := by
  refine fieldCreate_tensor_stability (times out) _ _ _ _ u r b d S.vac hu hr
    (fun i => fieldCreate_crossing_tendsto S T N (hOpen i)) ?_ h0 hb hd
  intro i
  simpa only [ContinuousLinearMap.neg_comp, neg_zero] using (hOpen i).neg

end QG.Scalar.Scattering
