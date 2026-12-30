import QG.Scalar.Measurements.Stations.Pulses.StationMomentPull
import QG.Scalar.Measurements.Stations.Pulses.StationMomentActions
import QG.Scalar.Measurements.Stations.Pulses.StationMomentCCR
import QG.Witness.Apparatus

/-! The row count as a pulled-back quadratic on actual number columns. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags
open private stationMomentPull_axes from QG.Scalar.Measurements.Stations.Pulses.StationMomentPull
open private stationMomentCCR_same from QG.Scalar.Measurements.Stations.Pulses.StationMomentCCR
open private stationMomentStep_downUp from QG.Scalar.Measurements.Stations.Pulses.StationMomentLocal

set_option autoImplicit false

private theorem stationMomentCount_squared {H K : Hilbert} {κ : Type}
    {F : (κ → ℕ) → K.E → H.E} {S : AxisIndex κ → Module.End ℂ H.E}
    (hS : StationMomentLadder F S) (i : κ) (n : κ → ℕ) (a : K.E) :
    S (i,false) (S (i,false) (F n a)) + S (i,true) (S (i,true) (F n a)) =
      (4*(n i:ℂ)+2) • F n a := by
  let X := S (i,false)
  let Y := S (i,true)
  have hphase (k : ℕ) (up : Bool) : stationMomentStep true k up =
      (if up then Complex.I else -Complex.I) * stationMomentStep false k up := by
    cases up <;> simp [stationMomentStep]
  have hlower (m : κ → ℕ) : X (F m a) + Complex.I • Y (F m a) =
      (2 * stationMomentStep false (m i) false) • F (changeNumber m i (m i-1)) a := by
    dsimp only [X, Y]
    rw [hS i false m a, hS i true m a]
    simp [hphase, smul_add, smul_smul, ← mul_assoc, Complex.I_mul_I]
    module
  have hraise (m : κ → ℕ) : X (F m a) - Complex.I • Y (F m a) =
      (2 * stationMomentStep false (m i) true) • F (changeNumber m i (m i+1)) a := by
    dsimp only [X, Y]
    rw [hS i false m a, hS i true m a]
    simp [hphase, smul_add, smul_smul, ← mul_assoc, Complex.I_mul_I]
    module
  let v := F n a
  let m := changeNumber n i (n i-1)
  let c : ℂ := 2 * stationMomentStep false (n i) false
  have hm : m i = n i-1 := by simp [m, changeNumber]
  have hcoef : c * (2 * stationMomentStep false (m i) true) = 4 * (n i:ℂ) := by
    have h := stationMomentStep_downUp false false (n i)
    simp only [Bool.false_eq_true, ite_false, one_mul] at h
    dsimp only [c]
    rw [hm, mul_mul_mul_comm, h]
    norm_num
  have hFour : X (X v + Complex.I • Y v) - Complex.I • Y (X v + Complex.I • Y v) =
      (4 * (n i:ℂ)) • v := by
    rw [show X v + Complex.I • Y v = c • F m a from hlower n, map_smul, map_smul,
      smul_comm Complex.I c, ← smul_sub, hraise, smul_smul, hcoef]
    by_cases h0 : n i = 0
    · simp [h0]
    · have hn : n i-1+1 = n i := by omega
      rw [hm, hn]
      simp only [m, v, changeNumber, Function.update_idem, Function.update_eq_self]
  have hexpand : X (X v + Complex.I • Y v) - Complex.I • Y (X v + Complex.I • Y v) =
      X (X v) + Y (Y v) + Complex.I • (X (Y v) - Y (X v)) := by
    simp only [map_add, map_smul, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_sub]
    abel
  have hI : Complex.I * (2*Complex.I) = -2 := by
    rw [← mul_left_comm (2:ℂ), Complex.I_mul_I, mul_neg, mul_one]
  rw [hexpand, show X (Y v) - Y (X v) = (2*Complex.I) • v from stationMomentCCR_same hS i n a,
    smul_smul, hI] at hFour
  calc
    _ = (4 * (n i:ℂ)) • v - (-2:ℂ) • v := eq_sub_of_add_eq hFour
    _ = _ := by rw [← sub_smul]; congr 1; ring

/-- The vacuum correction subtracts one half for each mode in the row. -/
theorem stationMomentCount {H K Y Z : Hilbert} {ι κ τ : Type} [Fintype ι]
    (T : Columns H ((κ → ℕ) × τ)) (J : Split H K Y) (I : Finset κ)
    (E : Submodule ℂ Z.E) (R : AxisIndex ι → Module.End ℂ Z.E)
    (hr : ∀ i v, v ∈ E → R i v ∈ E) (V : Unitary Z Y)
    (P : Matrix (AxisIndex ι) (AxisIndex ↥I) ℝ)
    (h : ∀ u ∈ E, ∀ (j : ↥I) (s : Bool) (n : κ → ℕ) (y : τ) a b,
      let i := j.val
      let f := fun m => J.pair (T.V (m,y) a) b
      ⟪stationMomentStep s (n i) true • f (changeNumber n i (n i+1)) +
        stationMomentStep s (n i) false • f (changeNumber n i (n i-1)),V u⟫_ℂ =
        ⟪f n,V (stationMomentAxis R (P.col (j,s)) u)⟫_ℂ) :
    let M := (1/4:ℝ) • (P*Pᵀ)
    Mᵀ = M ∧ ∀ u ∈ E, ∀ l a b,
      ⟪J.pair (T.V l a) b, V (stationMomentShift R M ((I.card:ℝ)/2) u)⟫_ℂ =
      ((∑ i ∈ I, l.1 i : ℕ):ℂ) * ⟪J.pair (T.V l a) b, V u⟫_ℂ := by
  let M := (1/4:ℝ) • (P*Pᵀ)
  let Q (j : AxisIndex ↥I) := stationMomentAxis R (P.col j)
  refine ⟨?_, ?_⟩
  · simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rintro u hu ⟨n,y⟩ a b
    let C (m : κ → ℕ) := T.V (m,y)
    have hOrth (m m' : κ → ℕ) (hm : m ≠ m') (v v' : T.rem.E) :
        ⟪C m v,C m' v'⟫_ℂ = 0 := T.orthogonal _ _ (fun he => hm (congrArg Prod.fst he)) _ _
    obtain ⟨S,hS,_⟩ := stationMomentActions C hOrth
    let lift := pairWith J b
    let f (m : κ → ℕ) := lift (C m a)
    have hmem (v : Z.E) (hv : v ∈ E) (j : AxisIndex ↥I) : Q j v ∈ E := by
      simp only [Q, stationMomentAxis, LinearMap.sum_apply, LinearMap.smul_apply]
      exact E.sum_mem fun i _ => E.smul_mem _ (hr i v hv)
    have hStep (v : Z.E) (hv : v ∈ E) (j : ↥I) (s : Bool) (m : κ → ℕ) :
        ⟪lift (S (j.val,s) (C m a)),V v⟫_ℂ = ⟪f m,V (Q (j,s) v)⟫_ℂ := by
      rw [hS, map_add, map_smul, map_smul]
      exact h v hv j s m y a b
    have hTwice (j : ↥I) (s : Bool) :
        ⟪lift (S (j.val,s) (S (j.val,s) (C n a))),V u⟫_ℂ =
          ⟪f n,V (Q (j,s) (Q (j,s) u))⟫_ℂ := by
      calc
        _ = ⟪lift (S (j.val,s) (C n a)),V (Q (j,s) u)⟫_ℂ := by
          rw [hS j.val s n a]
          simp only [map_add, map_smul, inner_add_left, inner_smul_left, hStep u hu]
          rfl
        _ = _ := hStep _ (hmem u hu _) j s n
    have hPair (j : ↥I) :
        ⟪f n,V (Q (j,true) (Q (j,true) u))⟫_ℂ + ⟪f n,V (Q (j,false) (Q (j,false) u))⟫_ℂ =
          (4*(n j.val:ℂ)+2) * ⟪f n,V u⟫_ℂ := by
      rw [← hTwice j true, ← hTwice j false, add_comm, ← inner_add_left, ← map_add,
        stationMomentCount_squared hS, map_smul, inner_smul_left]
      simp [f, Complex.conj_ofNat]
    have hAxes : (∑ j, Q j (Q j u)) = stationMomentRaw R (P*Pᵀ) u := by
      simpa only [Q, Matrix.mul_one, Matrix.one_apply, apply_ite, Complex.ofReal_one,
        Complex.ofReal_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        using stationMomentPull_axes R P (1 : Matrix (AxisIndex ↥I) (AxisIndex ↥I) ℝ) u
    have hRaw : stationMomentRaw R M u = (1/4:ℂ) • ∑ j, Q j (Q j u) := by
      rw [hAxes]
      simp only [M, stationMomentRaw, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        mul_smul, Finset.smul_sum]
    have hCount : (∑ j : ↥I, (n j.val:ℂ)) = ((∑ i ∈ I, n i : ℕ):ℂ) := by
      rw [Finset.sum_coe_sort I (fun i => (n i:ℂ)), Nat.cast_sum]
    change ⟪f n, V (stationMomentShift R M ((I.card:ℝ)/2) u)⟫_ℂ =
      ((∑ i ∈ I, n i : ℕ):ℂ) * ⟪f n,V u⟫_ℂ
    simp only [stationMomentShift, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      hRaw, map_sub, map_add, map_smul, map_sum, inner_sub_right, inner_add_right, inner_smul_right, inner_sum,
      Fintype.sum_prod_type, Fintype.sum_bool, hPair]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hCount]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    ring

end QG.Scalar.Measurements.Stations
