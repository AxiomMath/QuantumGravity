import QG.Scalar.Scattering.Products.OrderedRecursion
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter

/-! Strong stability of the finite tensor recurrence when the extra responses vanish. -/

noncomputable section

open Filter
open scoped Asymptotics Topology

namespace QG.Scalar.Scattering

open ScalarModel

variable {H : Hilbert}

local notation "E" => H.E
local notation "K" => OrderedTensor H.E H.E

private theorem orderedPure_bounded {x y : ℕ → E}
    (hx : BoundedAtFilter atTop x) (hy : BoundedAtFilter atTop y) :
    BoundedAtFilter atTop (fun k => orderedPure (x k) (y k)) := by
  show (fun k => orderedPure (x k) (y k)) =O[atTop] (1 : ℕ → ℝ)
  apply Asymptotics.IsBigO.of_norm_left
  change (fun k => ‖orderedPure (x k) (y k)‖) =O[atTop] (fun _ => (1 : ℝ))
  simpa only [orderedPure_norm, Pi.one_apply, mul_one] using
    (show x =O[atTop] (1 : ℕ → ℝ) from hx).norm_left.mul
      (show y =O[atTop] (1 : ℕ → ℝ) from hy).norm_left

/-- If the incident singleton differences and the two extra response operators
vanish, the full and free recurrences agree in the limit on each subset. -/
theorem orderedStability {n : ℕ} (F : K →L[ℂ] K) (G R : K →L[ℂ] E)
    (u v r : ℕ → Fin n → E) (b d : ℕ → Finset (Fin n) → E) (o : E)
    (hv : ∀ i, ∃ C : ℝ, ∀ᶠ k in atTop, ‖v k i‖ ≤ C)
    (hr : ∀ i, ∃ C : ℝ, ∀ᶠ k in atTop, ‖r k i‖ ≤ C)
    (hu : ∀ i, Tendsto (fun k => u k i - v k i) atTop (𝓝 0))
    (hf : ∀ i, Tendsto (fun k => F ∘L orderedInsert (r k i)) atTop (𝓝 0))
    (hg : ∀ i, Tendsto (fun k => G ∘L orderedInsert (r k i)) atTop (𝓝 0))
    (h0 : ∀ᶠ k in atTop, b k ∅ = o ∧ d k ∅ = o)
    (hb : ∀ A, A ≠ ∅ → ∀ᶠ k in atTop,
      b k A = R (orderedTensorResponse (H := H) F G (u k) (r k) (b k) A))
    (hd : ∀ A, A ≠ ∅ → ∀ᶠ k in atTop,
      d k A = R (∑ i ∈ A, orderedPure (v k i) (d k (A.erase i)))) :
    ∀ A, Tendsto (fun k => b k A - d k A) atTop (𝓝 0) := by
  have hBound (f : ℕ → E) (h : ∃ C : ℝ, ∀ᶠ k in atTop, ‖f k‖ ≤ C) :
      IsBoundedUnder (· ≤ ·) atTop (norm ∘ f) := by
    obtain ⟨C, hC⟩ := h
    exact ⟨C, eventually_map.mpr hC⟩
  have hV (i : Fin n) : BoundedAtFilter atTop (fun k => v k i) :=
    (hBound _ (hv i)).isBigO_const one_ne_zero
  have hAll (A : Finset (Fin n)) :
      ZeroAtFilter atTop (fun k => b k A - d k A) ∧
        BoundedAtFilter atTop (fun k => d k A) := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases hA : A = ∅
      · subst A
        refine ⟨?_, (Asymptotics.isBigO_const_const o one_ne_zero atTop).congr'
          (h0.mono fun _ hk => hk.2.symm) EventuallyEq.rfl⟩
        apply tendsto_const_nhds.congr'
        filter_upwards [h0] with k hk
        rw [hk.1, hk.2, sub_self]
      · have hB (A' : Finset (Fin n)) (hA' : A' ⊂ A) :
            IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun k => b k A') := by
          have hBd := (ih A' hA').1.boundedAtFilter.add (ih A' hA').2
          exact (show (fun k => b k A' - d k A' + d k A') =O[atTop] (1 : ℕ → ℝ) from hBd)
            |>.congr_left (fun k => sub_add_cancel (b k A') (d k A')) |>.isBoundedUnder_le
        let response (k : ℕ) (i : Fin n) : K :=
          orderedPure (u k i) (b k (A.erase i)) - orderedPure (v k i) (d k (A.erase i)) +
          F (orderedPure (r k i) (b k (A.erase i))) +
          ∑ j ∈ A.filter (· < i),
            orderedPure (G (orderedPure (r k j) (r k i))) (b k ((A.erase i).erase j))
        have hResponse (i : Fin n) (hi : i ∈ A) :
            ZeroAtFilter atTop (fun k => response k i) := by
          have hRest := Finset.erase_ssubset hi
          have hDiff : Tendsto (fun k => b k (A.erase i) - d k (A.erase i)) atTop (𝓝 0) :=
            (ih _ hRest).1
          have hLeft : ZeroAtFilter atTop
              (fun k => orderedPure (u k i - v k i) (b k (A.erase i))) :=
            (hu i).op_zero_isBoundedUnder_le (hB _ hRest) orderedPure fun x y =>
              (orderedPure_norm x y).le
          have hRight : ZeroAtFilter atTop
              (fun k => orderedPure (v k i) (b k (A.erase i) - d k (A.erase i))) :=
            hDiff.op_zero_isBoundedUnder_le
              (Asymptotics.IsBigO.isBoundedUnder_le (hV i)) (fun x y => orderedPure y x)
              (fun x y => by rw [orderedPure_norm, mul_comm])
          have hSingle : Tendsto (fun k =>
              orderedPure (u k i) (b k (A.erase i)) - orderedPure (v k i) (d k (A.erase i)))
              atTop (𝓝 0) := by
            refine Tendsto.congr ?_ (hLeft.add hRight)
            intro k
            simp only [Pi.add_apply, orderedPure, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
              UniformSpace.Completion.coe_sub]
            abel
          have hCross : ZeroAtFilter atTop
              (fun k => F (orderedPure (r k i) (b k (A.erase i)))) := by
            change Tendsto (fun k => (F ∘L orderedInsert (r k i)) (b k (A.erase i))) atTop (𝓝 0)
            exact (hf i).op_zero_isBoundedUnder_le (hB _ hRest)
              (fun (L : E →L[ℂ] K) z => L z) fun L z => L.le_opNorm z
          have hPair : ZeroAtFilter atTop (fun k => ∑ j ∈ A.filter (· < i),
              orderedPure (G (orderedPure (r k j) (r k i))) (b k ((A.erase i).erase j))) := by
            have hTerm (j : Fin n) :
                Tendsto (fun k => G (orderedPure (r k j) (r k i))) atTop (𝓝 0) :=
              (hg j).op_zero_isBoundedUnder_le (hBound _ (hr i))
                (fun (L : E →L[ℂ] E) z => L z) fun L z => L.le_opNorm z
            show Tendsto _ atTop (𝓝 0)
            simpa only [Finset.sum_const_zero] using
              tendsto_finsetSum (a := fun _ : Fin n => (0 : K)) (A.filter (· < i)) fun j _ =>
                (hTerm j).op_zero_isBoundedUnder_le
                  (hB _ (ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) hRest))
                  orderedPure fun x y => (orderedPure_norm x y).le
          exact (ZeroAtFilter.add hSingle hCross).add hPair
        have hSum : Tendsto (fun k => ∑ i ∈ A, response k i) atTop (𝓝 0) := by
          simpa only [Finset.sum_const_zero] using
            tendsto_finsetSum (a := fun _ : Fin n => (0 : K)) A hResponse
        constructor
        · have hFinal : Tendsto (fun k => R (∑ i ∈ A, response k i)) atTop (𝓝 0) := by
            have h := (R.continuous.tendsto (0 : K)).comp hSum
            change Tendsto (fun k => R (∑ i ∈ A, response k i)) atTop (𝓝 (R 0)) at h
            rwa [map_zero] at h
          apply hFinal.congr'
          filter_upwards [hb A hA, hd A hA] with k hbk hdk
          rw [hbk, hdk, ← map_sub, orderedTensorResponse, ← Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [response]
          abel
        · let pure (i : Fin n) (k : ℕ) := orderedPure (v k i) (d k (A.erase i))
          have hPure (i : Fin n) (hi : i ∈ A) : pure i =O[atTop] (1 : ℕ → ℝ) :=
            orderedPure_bounded (hV i) (ih _ (Finset.erase_ssubset hi)).2
          have hFree : (fun k => ∑ i ∈ A, pure i k) =O[atTop] (1 : ℕ → ℝ) := by
            exact (Asymptotics.IsBigO.sum hPure).congr_left fun k => Finset.sum_apply k A pure
          have hd' : (fun k => d k A) =ᶠ[atTop] (fun k => R (∑ i ∈ A, pure i k)) := hd A hA
          exact ((R.isBigO_comp _ atTop).trans hFree).congr' hd'.symm EventuallyEq.rfl
  exact fun A => (hAll A).1

end QG.Scalar.Scattering
