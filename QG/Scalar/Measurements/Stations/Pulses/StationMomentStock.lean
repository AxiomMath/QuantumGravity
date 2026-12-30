import QG.Scalar.Measurements.Stations.Pulses.StationMomentActions
import QG.Scalar.Measurements.Stations.Writing.StationBatteryCoordinates
import QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock
import QG.Scalar.Measurements.Stations.Pulses.StationMomentColumns

/-! Initial number columns for the writer, field and reader, with a free idle. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness
open QG.Scalar.Records (swapLegs)

set_option autoImplicit false

/-- The product of the fixed stock legs leaves the idle isometric. Setting
the field and reader coordinates to vacuum recovers the installed writer word. -/
theorem stationMomentStock {ι κ τ Key Group Slot Key' Group' Slot' : Type}
    [Fintype ι] [Fintype κ] [Fintype τ] [Fintype Key] [Fintype Group] [Fintype Slot]
    [Fintype Key'] [Fintype Group'] [Fintype Slot'] {H K I V Y : Hilbert}
    (J : Columns H (κ → ℕ)) (z : J.rem.E) (hz : ‖z‖ = 1)
    (X : Split (StationEquipment ι Key Group Slot) (StationEquipment τ Key' Group' Slot') K)
    (U : Split K I V) (R : Split H V Y) (d : Group → Slot) (e : Group' → Slot') :
    let W := stationEquipmentBasis ι Key Group Slot
    let B := stationEquipmentBasis τ Key' Group' Slot'
    ∃ L : ((ι ⊕ (κ ⊕ τ)) → ℕ) → Iso I Y,
      (∀ n v, L n v =
        R.pair (J.V (fun j => n (.inr (.inl j))) z)
          (U.pair (X.pair (W ((fun j => n (.inl j), fun _ => true), d))
            (B ((fun j => n (.inr (.inr j)), fun _ => true), e))) v)) ∧
      (∀ m n, m ≠ n → ∀ v u, ⟪L m v,L n u⟫_ℂ = 0) ∧
      ∀ a : ℕ, ∀ b : ι → Bit, ∀ v : I.E,
        stationMomentColumn (fun n => L n) a (Sum.elim (fun i => some (b i)) (fun _ => none)) v =
        R.pair (J.V 0 z)
          (U.pair (X.pair (stationLetterWord (Key := Key) d a b) (B ((0,fun _ => true),e))) v) := by
  let W := stationEquipmentBasis ι Key Group Slot
  let B := stationEquipmentBasis τ Key' Group' Slot'
  let w (n : (ι ⊕ (κ ⊕ τ)) → ℕ) := W ((fun j => n (.inl j), fun _ => true), d)
  let f (n : (ι ⊕ (κ ⊕ τ)) → ℕ) := J.V (fun j => n (.inr (.inl j))) z
  let r (n : (ι ⊕ (κ ⊕ τ)) → ℕ) := B ((fun j => n (.inr (.inr j)), fun _ => true), e)
  have hf (n : (ι ⊕ (κ ⊕ τ)) → ℕ) : ‖f n‖ = 1 :=
    ((J.V _).norm_map z).trans hz
  have hequipment (n : (ι ⊕ (κ ⊕ τ)) → ℕ) : ‖X.pair (w n) (r n)‖ = 1 := by
    rw [pairNorm, W.orthonormal.1 _, B.orthonormal.1 _, one_mul]
  let L (n : (ι ⊕ (κ ⊕ τ)) → ℕ) : Iso I Y :=
    (stationBasisColumn R (f n) (hf n)).comp
      (stationBasisColumn U (X.pair (w n) (r n)) (hequipment n))
  refine ⟨L, fun _ _ => rfl, ?_, ?_⟩
  · intro m n h v u
    change ⟪R.pair (f m) (U.pair (X.pair (w m) (r m)) v),
      R.pair (f n) (U.pair (X.pair (w n) (r n)) u)⟫_ℂ = 0
    rw [R.inner, U.inner, X.inner]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rcases j with j | (j | j)
    · have hw : ⟪w m,w n⟫_ℂ = 0 :=
        W.orthonormal.2 (fun htag => hj (congrArg (fun p => p.1.1 j) htag))
      rw [hw, zero_mul, zero_mul, mul_zero]
    · have hfield : ⟪f m,f n⟫_ℂ = 0 :=
        J.orthogonal _ _ (fun hn => hj (congrFun hn j)) z z
      rw [hfield, zero_mul]
    · have hr : ⟪r m,r n⟫_ℂ = 0 :=
        B.orthonormal.2 (fun htag => hj (congrArg (fun p => p.1.1 j) htag))
      rw [hr, mul_zero, zero_mul, mul_zero]
  · intro a b v
    let _ : DecidableEq (ι ⊕ (κ ⊕ τ)) := Classical.decEq _
    let embed (t : ι → Fin 3) : (ι ⊕ (κ ⊕ τ)) → Fin 3 := Sum.elim t (fun _ => 0)
    let seed := Sum.elim (fun i => some (b i)) (fun (_ : κ ⊕ τ) => none)
    let term (t : (ι ⊕ (κ ⊕ τ)) → Fin 3) : Y.E :=
      (∏ j, stationMomentSeed a (seed j) (t j)) • L (stationLetterNumber a t) v
    have hembed : Function.Injective embed := fun _ _ h => funext fun j => congrFun h (.inl j)
    have hsum : (∑ t, term (embed t)) = ∑ t, term t := by
      rw [← Finset.sum_image (fun _ _ _ _ h => hembed h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      have hnonzero : ∃ j : κ ⊕ τ, t (.inr j) ≠ 0 := by
        by_contra! hzero
        apply ht
        exact Finset.mem_image.mpr ⟨fun j => t (.inl j), Finset.mem_univ _, funext fun j => by
          cases j with
          | inl j => rfl
          | inr j => exact (hzero j).symm⟩
      obtain ⟨j, hj⟩ := hnonzero
      have hseed : stationMomentSeed a (seed (.inr j)) (t (.inr j)) = 0 := by
        simp [seed, stationMomentSeed, hj]
      have hprod : (∏ i, stationMomentSeed a (seed i) (t i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (.inr j)) hseed
      simp only [term, hprod, zero_smul]
    let putWriter := (pairWith (swapLegs R) (J.V 0 z)).comp
      ((pairWith U v).comp (pairWith X (B ((0, fun _ => true), e))))
    have hput (x : (StationEquipment ι Key Group Slot).E) :
        putWriter x = R.pair (J.V 0 z) (U.pair (X.pair x (B ((0, fun _ => true), e))) v) := rfl
    change (∑ t, term t) = _
    rw [← hput, ← hsum, stationLetterWord, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcoeff : (∏ j, stationMomentSeed a (seed j) (embed t j)) = stationLetterWeight a b t := by
      simp [Fintype.prod_sum_type, seed, embed, stationMomentSeed, stationLetterWeight, stationLetterNumber]
    dsimp only [term]
    rw [hcoeff, map_smul]
    congr 1

end QG.Scalar.Measurements.Stations
