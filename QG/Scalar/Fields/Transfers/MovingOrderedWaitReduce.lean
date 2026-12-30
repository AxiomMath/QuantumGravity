import QG.Scalar.Fields.Transfers.MovingOrderedWaitSpectrum
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

/-! Graph intertwiners and exact free evolution away from the trial shells. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral QG.Scalar.Scattering

variable {H : Hilbert} {E X : Spectrum H} {T : ℕ → Op H} {a ζ : ℝ}

/-- Spatial or parity intertwiners of the free domain and every shell
intertwine the full unbounded generator and all signed waits. -/
theorem movingOrderedWait_reduce (D : TrialShellBounds E T a ζ)
    (hX : X.operator = D.operator) (R : Op H)
    (hFree : ∀ v w, Graph E.operator v w → Graph E.operator (R v) (R w))
    (hR : ∀ j, Commute (T j) R) :
    (∀ v w, Graph X.operator v w → Graph X.operator (R v) (R w)) ∧
      ∀ t v, R ((movingOrderedFreeGroup X).U t v) = (movingOrderedFreeGroup X).U t (R v) := by
  have hG (v w : H.E) (hv : Graph X.operator v w) : Graph X.operator (R v) (R w) := by
    rw [hX] at hv ⊢
    let u : E.operator.domain := ⟨v,hv.choose⟩
    have hu : D.operator u = w := hv.choose_spec
    have he := hFree _ _ (show Graph E.operator (v : H.E) (E.operator u) from ⟨u.property,rfl⟩)
    refine ⟨he.choose,?_⟩
    have he' := he.choose_spec
    change E.operator ⟨R v,he.choose⟩ = R (E.operator u) at he'
    change E.operator ⟨R v,he.choose⟩ + ∑' j, T j (R v) = R w
    rw [he',← hu]
    change R (E.operator u) + ∑' j, T j (R v) = R (E.operator u + ∑' j, T j v)
    rw [map_add,R.map_tsum (D.summable u)]
    congr 1
    exact tsum_congr fun j => DFunLike.congr_fun (hR j).eq v
  refine ⟨hG, fun t v => ?_⟩
  have he := stone_group_intertwines (movingOrderedFreeGroup_stone X)
    (movingOrderedFreeGroup_stone X) R 1 (fun u w h => by simpa only [one_smul] using hG u w h) t v
  simpa only [one_mul] using he

/-- The trial group equals the free group after projection onto any
measurable set disjoint from all trial shells. This is an exact identity
for the completed Hilbert space, at both signs of time. -/
theorem movingOrderedWait_free_on (D : TrialShellBounds E T a ζ)
    (hX : X.operator = D.operator) {J : Set ℝ} (hJ : MeasurableSet J)
    (hOff : ∀ j, Disjoint (trialShell a j) J) :
    ∀ t v, (movingOrderedFreeGroup X).U t (E.P J v) =
      (movingOrderedFreeGroup E).U t (E.P J v) := by
  let P := E.P J
  have hP (v w : H.E) (hv : Graph E.operator v w) : Graph X.operator (P v) (P w) := by
    have hE : Graph E.operator (P v) (P w) := by
      change Graph (E.mult freq) (P v) (P w)
      simpa only [P,boundedInd E hJ] using (boundedPreserves freqMeas (indBB hJ) hv)
    have h0 : E.P (∅ : Set ℝ) = 0 := by
      ext v₀ : 1
      exact (lawZero _ MeasurableSet.empty v₀).mp measure_empty
    have hProd (j : ℕ) : T j * P = 0 := by
      have hI : MeasurableSet (trialShell a j) := measurableSet_Icc
      change T j * E.P J = 0
      rw [← (D.support j).2,mul_assoc,← E.inter _ _ hI hJ,(hOff j).inter_eq,h0,mul_zero]
    have hRow (j : ℕ) : T j (P v) = 0 := DFunLike.congr_fun (hProd j) v
    rw [hX]
    refine ⟨hE.choose,?_⟩
    change E.operator ⟨P v,hE.choose⟩ + ∑' j, T j (P v) = P w
    rw [hE.choose_spec]
    simp only [hRow,tsum_zero,add_zero]
  intro t v
  have he := stone_group_intertwines (movingOrderedFreeGroup_stone E)
    (movingOrderedFreeGroup_stone X) P 1 (fun u w h => by simpa only [one_smul] using hP u w h) t v
  rw [one_mul] at he
  rw [← he]
  change E.P J (E.bounded (wave t) v) = E.bounded (wave t) (E.P J v)
  rw [← boundedInd E hJ,boundedMul E (indBB hJ) (waveBB t),
    mul_comm (ind J),boundedMul E (waveBB t) (indBB hJ)]

/-- Below the first dyadic shell the trial propagation is literally
free on both signed orbits. -/
theorem movingOrderedWait_free_below (D : TrialShellBounds E T a ζ)
    (hX : X.operator = D.operator) :
    ∀ t v, (movingOrderedFreeGroup X).U t (E.P (Iio (a/2)) v) =
      (movingOrderedFreeGroup E).U t (E.P (Iio (a/2)) v) := by
  apply movingOrderedWait_free_on D hX measurableSet_Iio
  intro j
  refine Set.disjoint_left.mpr fun e he hlo => ?_
  have hpow : (1 : ℝ) ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  have h := mul_le_mul_of_nonneg_left hpow D.scale_pos.le
  have hLow : a*(2 : ℝ)^j/2 ≤ e := he.1
  change e < a/2 at hlo
  linarith only [h,hLow,hlo]

end QG.Scalar.Fields
