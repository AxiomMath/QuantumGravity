import QG.Scalar.Measurements.Stations.Pulses.StationMomentLocal
import QG.Scalar.Measurements.Stations.Pulses.StationMomentCancelDefs

/-! Factorization of chronological quadrature words on the initial number columns. -/

noncomputable section
open scoped InnerProductSpace Classical ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {H K : Hilbert}

def stationMomentColumn (V : (ι → ℕ) → K.E → H.E) (a : ℕ)
    (b : ι → Option Bit) (v : K.E) : H.E :=
  ∑ r : ι → Fin 3, (∏ i, stationMomentSeed a (b i) (r i)) • V (stationLetterNumber a r) v

def StationMomentLadder (V : (ι → ℕ) → K.E → H.E)
    (R : ι × Bool → Module.End ℂ H.E) : Prop :=
  ∀ (i : ι) (s : Bool) (n : ι → ℕ) (v : K.E), R (i,s) (V n v) =
    stationMomentStep s (n i) true • V (changeNumber n i (n i+1)) v +
    stationMomentStep s (n i) false • V (changeNumber n i (n i-1)) v

private theorem stationMomentNumberInner (V : (ι → ℕ) → K.E → H.E)
    (hV : ∀ m n v z, ⟪V m v, V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (R : ι × Bool → Module.End ℂ H.E) (hR : StationMomentLadder V R)
    (m n : ι → ℕ) (v z : K.E) (w : List (ι × Bool)) :
    ⟪V m v, (w.map R).reverse.prod (V n z)⟫_ℂ =
      (∏ i, stationMomentPath (stationMomentAt i w) (m i) (n i)) * ⟪v,z⟫_ℂ := by
  induction w generalizing n with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, Module.End.one_apply, hV]
    by_cases h : m = n
    · subst n
      simp [stationMomentAt, stationMomentPath]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      have hz : stationMomentPath (stationMomentAt i []) (m i) (n i) = 0 := by
        simp [stationMomentAt, stationMomentPath, hi]
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]
  | cons p w ih =>
    obtain ⟨i, s⟩ := p
    let rest := ∏ j ∈ Finset.univ.erase i, stationMomentPath (stationMomentAt j w) (m j) (n j)
    have htail (k : ℕ) :
        (∏ j, stationMomentPath (stationMomentAt j w) (m j) (changeNumber n i k j)) =
          stationMomentPath (stationMomentAt i w) (m i) k * rest := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [changeNumber, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj =>
        congrArg (stationMomentPath (stationMomentAt j w) (m j))
          (Function.update_of_ne (Finset.mem_erase.mp hj).1 k n)
    have hword :
        (∏ j, stationMomentPath (stationMomentAt j ((i,s) :: w)) (m j) (n j)) =
          stationMomentPath (s :: stationMomentAt i w) (m i) (n i) * rest := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hself : stationMomentAt i ((i,s) :: w) = s :: stationMomentAt i w := by
        simp [stationMomentAt]
      rw [hself]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [stationMomentAt, hji]
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, Module.End.mul_apply, hR i s, map_add, map_smul, inner_add_right, inner_smul_right,
      ih, htail, hword, stationMomentPath]
    ring

theorem stationMomentColumns (V : (ι → ℕ) → K.E → H.E)
    (hV : ∀ m n v z, ⟪V m v, V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (R : ι × Bool → Module.End ℂ H.E) (hR : StationMomentLadder V R)
    (a : ℕ) (b d : ι → Option Bit) (v z : K.E) (w : List (ι × Bool)) :
    ⟪stationMomentColumn V a b v,
      (w.map R).reverse.prod (stationMomentColumn V a d z)⟫_ℂ =
      (∏ i, stationMomentEntry a (b i) (d i) (stationMomentAt i w)) * ⟪v,z⟫_ℂ := by
  let f (i : ι) (r t : Fin 3) : ℂ :=
    conj (stationMomentSeed a (b i) r) * stationMomentSeed a (d i) t *
      stationMomentPath (stationMomentAt i w) (a*r.val) (a*t.val)
  calc
    _ = (∑ r : ι → Fin 3, ∑ t : ι → Fin 3, ∏ i, f i (r i) (t i)) * ⟪v,z⟫_ℂ := by
      simp only [stationMomentColumn, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, stationMomentNumberInner V hV R hR, stationLetterNumber,
        Finset.sum_mul, Finset.mul_sum, map_prod]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
      simp only [f, Finset.prod_mul_distrib]
      ring
    _ = _ := by
      congr 1
      simp_rw [← Fintype.prod_sum]
      rw [← Fintype.prod_sum (fun i r => ∑ t, f i r t)]
      rfl

end QG.Scalar.Measurements.Stations
