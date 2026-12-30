import QG.Scalar.Measurements.Stations.Pulses.StationPulseCounts
import QG.Scalar.Measurements.Stations.Writing.StationCountWaited
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixColumns

/-! Weak quadrature tests determine the action of each bounded number move. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private pair_left_total from QG.Scalar.BlackHoles.Records.Memory.Triangle
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

/-- The two weak quadratures force a scalar matrix to be constant on the diagonal and zero elsewhere. -/
theorem stationCountMove_coefficients (C : ℕ → ℕ → ℂ)
    (h : ∀ p t (s : Bool),
      (starRingEnd ℂ) (stationMomentStep s p true) * C (p+1) t +
        (starRingEnd ℂ) (stationMomentStep s p false) * C (p-1) t =
      stationMomentStep s t true * C p (t+1) + stationMomentStep s t false * C p (t-1)) :
    ∀ p t, C p t = if p = t then C 0 0 else 0 := by
  let up (p : ℕ) : ℂ := Real.sqrt ((p : ℝ) + 1)
  let down (p : ℕ) : ℂ := Real.sqrt p
  have hUp (p : ℕ) : up p ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hBoth (p t : ℕ) :
      up p * C (p+1) t = down t * C p (t-1) ∧
      down p * C (p-1) t = up t * C p (t+1) := by
    have hReal : up p * C (p+1) t + down p * C (p-1) t =
        up t * C p (t+1) + down t * C p (t-1) := by
      simpa only [up, down, stationMomentStep, Bool.false_eq_true, ite_false, ite_true, one_mul,
        Complex.conj_ofReal] using h p t false
    have hImag : up p * C (p+1) t + -(down p * C (p-1) t) =
        -(up t * C p (t+1)) + down t * C p (t-1) := by
      have hScale := congrArg (fun z : ℂ => Complex.I * z) (h p t true)
      simpa only [up, down, stationMomentStep, Bool.false_eq_true, ite_false, ite_true,
        map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, mul_add, ← mul_assoc,
        mul_neg, Complex.I_mul_I, neg_neg, neg_one_mul, one_mul, neg_mul] using hScale
    constructor
    · linear_combination (1 / 2 : ℂ) * hReal + (1 / 2 : ℂ) * hImag
    · linear_combination (1 / 2 : ℂ) * hReal - (1 / 2 : ℂ) * hImag
  intro p
  induction p with
  | zero =>
    intro t
    cases t with
    | zero => rfl
    | succ t =>
      have hz : up t * C 0 (t+1) = 0 := by simpa [down] using (hBoth 0 t).2.symm
      have hc := (mul_eq_zero.mp hz).resolve_left (hUp t)
      simpa only [Ne.symm (Nat.succ_ne_zero t), ite_false] using hc
  | succ p ih =>
    intro t
    cases t with
    | zero =>
      have hz : up p * C (p+1) 0 = 0 := by simpa [down] using (hBoth p 0).1
      have hc := (mul_eq_zero.mp hz).resolve_left (hUp p)
      simpa only [Nat.succ_ne_zero, ite_false] using hc
    | succ t =>
      have he : up p * C (p+1) (t+1) = up t * C p t := by
        simpa only [up, down, Nat.cast_succ, Nat.add_sub_cancel] using (hBoth p (t+1)).1
      by_cases hpt : p = t
      · subst t
        rw [mul_left_cancel₀ (hUp p) he]
        exact (ih p).trans (by simp)
      · have hz : C p t = 0 := (ih t).trans (ite_eq_right hpt)
        rw [hz, mul_zero] at he
        have hc := (mul_eq_zero.mp he).resolve_left (hUp p)
        simpa only [Nat.succ.injEq, ite_eq_right hpt] using hc

private theorem stationCountMove_adjoint_column {ι Key : Type} {H : Hilbert}
    (T : Columns H (StationNumberLabel ι Key)) (i : ι) (n m : ℕ)
    (p : ι → ℕ) (y : Key → Bool) (a : T.rem.E) :
    (stationNumberMove T i n m).adjoint (T.V (p,y) a) =
      if p i = m then T.V (changeNumber p i n,y) a else 0 := by
  apply eqByTotal (stationColumns_total T)
  rintro ⟨⟨q,z⟩,b⟩
  rw [ContinuousLinearMap.adjoint_inner_right, stationNumberMove_apply]
  have hInner (r s : StationNumberLabel ι Key) :
      ⟪T.V r b, T.V s a⟫_ℂ = if r = s then ⟪b, a⟫_ℂ else 0 := by
    by_cases h : r = s
    · subst s
      simpa only [ite_true] using (T.V r).inner_map_map b a
    · rw [ite_eq_right h]
      exact T.orthogonal r s h b a
  by_cases hq : q i = n <;> by_cases hp : p i = m
  · have hLabels : ((changeNumber q i m,z) : StationNumberLabel ι Key) = (p,y) ↔
        (q,z) = (changeNumber p i n,y) := by
      constructor
      · intro h
        apply Prod.ext
        · have h' := congrArg (fun r : StationNumberLabel ι Key => changeNumber r.1 i n) h
          simpa only [changeNumber, Function.update_idem, ← hq, Function.update_eq_self] using h'
        · have h' : z = y := congrArg (fun r : StationNumberLabel ι Key => r.2) h
          exact h'
      · intro h
        apply Prod.ext
        · have h' := congrArg (fun r : StationNumberLabel ι Key => changeNumber r.1 i m) h
          simpa only [changeNumber, Function.update_idem, ← hp, Function.update_eq_self] using h'
        · have h' : z = y := congrArg (fun r : StationNumberLabel ι Key => r.2) h
          exact h'
    simp only [hq, hp, ite_true, hInner, hLabels]
  · have hne : ((changeNumber q i m,z) : StationNumberLabel ι Key) ≠ (p,y) := by
      intro h
      apply hp
      simpa [changeNumber] using (congrArg (fun r : StationNumberLabel ι Key => r.1 i) h).symm
    simp [hq, hp, hInner, hne]
  · have hne : ((q,z) : StationNumberLabel ι Key) ≠ (changeNumber p i n,y) := by
      intro h
      apply hq
      simpa [changeNumber] using congrArg (fun r : StationNumberLabel ι Key => r.1 i) h
    simp [hq, hp, hInner, hne]
  · simp [hq, hp]

/-- The full split matrix units act on every family satisfying the two weak ladder tests. -/
theorem stationCountMove {ι Key : Type} {H K Y : Hilbert}
    (T : Columns H (StationNumberLabel ι Key)) (J : Split H K Y)
    (i : ι) (f : ℕ → Y.E)
    (h : ∀ (t : ℕ) (s : Bool) (n : ι → ℕ) (y : Key → Bool) a b,
      let g := fun m => J.pair (T.V (m,y) a) b
      ⟪stationMomentStep s (n i) true • g (changeNumber n i (n i+1)) +
        stationMomentStep s (n i) false • g (changeNumber n i (n i-1)), f t⟫_ℂ =
        ⟪g n,stationMomentStep s t true • f (t+1) + stationMomentStep s t false • f (t-1)⟫_ℂ) :
    ∀ n m t, J.left.pull (stationNumberMove T i n m) (f t) = if t = n then f m else 0 := by
  intro n m t
  apply eqByTotal (pair_left_total (stationColumns_total T) J)
  rintro ⟨⟨⟨q,y⟩,a⟩,b⟩
  let g (p : ι → ℕ) := J.pair (T.V (p,y) a) b
  have hAdj : (J.left.pull (stationNumberMove T i n m)).adjoint (g q) =
      if q i = m then g (changeNumber q i n) else 0 := by
    change (J.left.pull (stationNumberMove T i n m)).adjoint (J.pair (T.V (q,y) a) b) = _
    rw [← pullAdjoint J.left.toOperation, J.first, stationCountMove_adjoint_column]
    split_ifs
    · rfl
    · exact (pairWith J b).map_zero
  have hCoeff := stationCountMove_coefficients (fun p v => ⟪g (changeNumber q i p), f v⟫_ℂ)
    (fun p v s => by
      have he := h v s (changeNumber q i p) y a b
      simpa only [g, changeNumber, Function.update_self, Function.update_idem, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right] using he)
  have hBase (v : ℕ) : ⟪g q, f v⟫_ℂ =
      if q i = v then ⟪g (changeNumber q i 0), f 0⟫_ℂ else 0 := by
    simpa only [changeNumber, Function.update_eq_self] using hCoeff (q i) v
  change ⟪g q, J.left.pull (stationNumberMove T i n m) (f t)⟫_ℂ =
    ⟪g q, if t = n then f m else 0⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
  by_cases hq : q i = m <;> by_cases ht : t = n
  · rw [ite_eq_left hq, ite_eq_left ht, hCoeff n t, hBase m, ite_eq_left ht.symm, ite_eq_left hq]
  · rw [ite_eq_left hq, ite_eq_right ht, hCoeff n t, ite_eq_right (Ne.symm ht), inner_zero_right]
  · rw [ite_eq_right hq, ite_eq_left ht, hBase m, ite_eq_right hq, inner_zero_left]
  · simp [hq, ht]

end QG.Scalar.Measurements.Stations
