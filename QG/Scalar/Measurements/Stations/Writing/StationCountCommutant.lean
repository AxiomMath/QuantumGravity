import QG.Scalar.Measurements.Stations.Writing.StationCountMove

/-! The bounded number commutant on a single port via weak quadrature tests. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private pair_left_total from QG.Scalar.BlackHoles.Records.Memory.Triangle
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private stationCountMove_adjoint_column from QG.Scalar.Measurements.Stations.Writing.StationCountMove
open private stationPortAxes_ladder stationPortAxes_ladder_pair
  from QG.Scalar.Measurements.Stations.Pulses.StationPortAxes

/-- An operator commutes with every number move exactly when it preserves both weak quadratures. -/
theorem stationCountCommutant {ι Key : Type} {H K Y : Hilbert}
    (T : Columns H (StationNumberLabel ι Key)) (J : Split H K Y)
    (i : ι) (C : Op Y) :
    let Weak := fun (s : Bool) (v w : Y.E) =>
      ∀ (n : ι → ℕ) (y : Key → Bool) a b,
        let g := fun m => J.pair (T.V (m,y) a) b
        ⟪stationMomentStep s (n i) true • g (changeNumber n i (n i+1)) +
          stationMomentStep s (n i) false • g (changeNumber n i (n i-1)),v⟫_ℂ = ⟪g n,w⟫_ℂ
    (∀ n m, Commute C (J.left.pull (stationNumberMove T i n m))) ↔
      ∀ s v w, Weak s v w → Weak s (C v) (C w) := by
  intro Weak
  let move (n m : ℕ) := J.left.pull (stationNumberMove T i n m)
  let column (q : ι → ℕ) (y : Key → Bool) (a : T.rem.E) (b : K.E) :=
    J.pair (T.V (q,y) a) b
  let ladder (s : Bool) (q : ι → ℕ) (y : Key → Bool) (a : T.rem.E) (b : K.E) :=
    stationMomentStep s (q i) true • column (changeNumber q i (q i+1)) y a b +
      stationMomentStep s (q i) false • column (changeNumber q i (q i-1)) y a b
  let Q (s : Bool) (p : ℕ) :=
    (starRingEnd ℂ) (stationMomentStep s p true) • move (p+1) p +
      (starRingEnd ℂ) (stationMomentStep s p false) • move (p-1) p
  have hMove (n m : ℕ) (q : ι → ℕ) (y : Key → Bool) (a : T.rem.E) (b : K.E) :
      move n m (column q y a b) =
        if q i = n then column (changeNumber q i m) y a b else 0 := by
    dsimp only [move, column]
    rw [J.first, stationNumberMove_apply]
    split_ifs
    · rfl
    · exact (pairWith J b).map_zero
  have hInner (n m : ℕ) (q : ι → ℕ) (y : Key → Bool) (a : T.rem.E) (b : K.E) (v : Y.E) :
      ⟪column q y a b, move n m v⟫_ℂ =
        ⟪if q i = m then column (changeNumber q i n) y a b else 0, v⟫_ℂ := by
    have hAdj : (move n m).adjoint (column q y a b) =
        if q i = m then column (changeNumber q i n) y a b else 0 := by
      dsimp only [move, column]
      rw [← pullAdjoint J.left.toOperation, J.first, stationCountMove_adjoint_column]
      split_ifs
      · rfl
      · exact (pairWith J b).map_zero
    rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
  have hQ (s : Bool) (p : ℕ) (q : ι → ℕ) (y : Key → Bool) (a : T.rem.E) (b : K.E) (v : Y.E) :
      ⟪column q y a b, Q s p v⟫_ℂ =
        if q i = p then ⟪ladder s q y a b, v⟫_ℂ else 0 := by
    simp only [Q, add_apply, smul_apply, inner_add_right, inner_smul_right, hInner]
    by_cases hqp : q i = p
    · simp only [hqp, ite_true, ladder, inner_add_left, inner_smul_left]
    · simp [hqp]
  have hP (p : ℕ) (q : ι → ℕ) (y : Key → Bool) (a : T.rem.E) (b : K.E) (w : Y.E) :
      ⟪column q y a b, move p p w⟫_ℂ =
        if q i = p then ⟪column q y a b, w⟫_ℂ else 0 := by
    rw [hInner]
    split_ifs with hqp
    · rw [← hqp]
      simp [changeNumber]
    · simp only [inner_zero_left]
  have hTotal := pair_left_total (stationColumns_total T) J
  have hProjected (s : Bool) (v w : Y.E) :
      Weak s v w ↔ ∀ p, Q s p v = move p p w := by
    constructor
    · intro h p
      apply eqByTotal hTotal
      rintro ⟨⟨⟨q,y⟩,a⟩,b⟩
      change ⟪column q y a b, Q s p v⟫_ℂ = ⟪column q y a b, move p p w⟫_ℂ
      rw [hQ, hP]
      by_cases hqp : q i = p
      · simpa only [ite_eq_left hqp] using h q y a b
      · simp only [ite_eq_right hqp]
    · intro h q y a b
      have hEntry := congrArg (fun z : Y.E => ⟪column q y a b, z⟫_ℂ) (h (q i))
      rw [hQ, hP, ite_eq_left (rfl : q i = q i), ite_eq_left (rfl : q i = q i)] at hEntry
      exact hEntry
  constructor
  · intro h s v w hw
    apply (hProjected s (C v) (C w)).mpr
    intro p
    have hCommute : Commute C (Q s p) :=
      ((h (p+1) p).smul_right _).add_right ((h (p-1) p).smul_right _)
    calc
      Q s p (C v) = C (Q s p v) := (DFunLike.congr_fun hCommute.eq v).symm
      _ = C (move p p w) := congrArg C ((hProjected s v w).mp hw p)
      _ = move p p (C w) := DFunLike.congr_fun (h p p).eq w
  · intro h n m
    apply onTotal hTotal
    rintro ⟨⟨⟨q,y⟩,a⟩,b⟩
    let f (t : ℕ) := column (changeNumber q i t) y a b
    have hWeak (t : ℕ) (s : Bool) :
        Weak s (f t) (stationMomentStep s t true • f (t+1) + stationMomentStep s t false • f (t-1)) := by
      intro p z u v
      have hEntry := congrArg (fun e : ℂ => e * ⟪v,b⟫_ℂ)
        (stationPortAxes_ladder_pair T i s p (changeNumber q i t) z y u a)
      change ⟪ladder s p z u v, f t⟫_ℂ =
        ⟪column p z u v, stationMomentStep s t true • f (t+1) + stationMomentStep s t false • f (t-1)⟫_ℂ
      simpa only [stationPortAxes_ladder, ladder, f, column, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, J.inner, add_mul, mul_assoc, changeNumber,
        Function.update_self, Function.update_idem] using hEntry
    have hCount := stationCountMove T J i (fun t => C (f t)) (fun t s p z u v => by
      have hEntry := h s _ _ (hWeak t s) p z u v
      simpa only [map_add, map_smul] using hEntry)
    have hBase : f (q i) = column q y a b := by simp [f, changeNumber, Function.update_eq_self]
    change C (move n m (column q y a b)) = move n m (C (column q y a b))
    rw [hMove, ← hBase, hCount n m (q i)]
    by_cases hq : q i = n
    · simp [hq, f]
    · simp [hq]

end QG.Scalar.Measurements.Stations
