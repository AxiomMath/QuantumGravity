import QG.Scalar.Measurements.Stations.Writing.StationWeylCost
import QG.Scalar.Measurements.Stations.Pulses.StationPortForm

/-! Finite Weyl commutator tests from line bounds on a returned symplectic plane. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition QG.Canonical.StationFlags QG.Scalar.Fields
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationWeylPlane_mul {H K Y : Hilbert} (S : Sectors H) (J : Split H K Y)
    {p q : Amp} (hp : Amplitude p) (hq : Amplitude q) (v : Y.E) :
    stationWeyl S J p (stationWeyl S J q v) =
      ordinaryPhase p q • stationWeyl S J (p + q) v := by
  have h : stationWeyl S J p * stationWeyl S J q =
      ordinaryPhase p q • stationWeyl S J (p + q) := by
    apply onTotal (pairTotal J)
    rintro ⟨u, w⟩
    simp only [stationWeyl, mul_apply_eq_comp, smul_apply, J.first]
    change J.pair (S.displacement p (S.displacement q u)) w =
      ordinaryPhase p q • J.pair (S.displacement (p + q) u) w
    rw [S.displacement_mul hp hq]
    exact map_smul (pairWith J w) _ _
  exact DFunLike.congr_fun h v

/-- Line commutator bounds extend to finite Weyl tests after subtracting
the symplectically orthogonal residual. -/
theorem stationWeylPlane {H K Y : Hilbert} (S : Sectors H) (J : Split H K Y)
    {ι : Type} [Fintype ι] (g : AxisIndex ι → Amp)
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    {M : ℝ} (hM : 0 ≤ M) (hSize : ∀ j, normAmp (g j) ≤ M)
    (A : Op Y) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ r, Amplitude r → (∀ j, (pairAmp (g j) r).im = 0) →
      Commute (stationWeyl S J r) A)
    (ha : ∀ j (t : ℝ) (v : Y.E),
      ‖stationWeyl S J (t • g j) (A v) - A (stationWeyl S J (t • g j) v)‖ ≤ C * |t| * ‖v‖) :
    StationWeylCost S J A (2*(Fintype.card (AxisIndex ι):ℝ)*M*C) := by
  classical
  let W := stationWeyl S J
  let Δ (p : Amp) (v : Y.E) := W p (A v) - A (W p v)
  have hZero : W 0 = 1 := by
    have h : unitaryOp (S.displacement 0) = (1 : Op H) := by
      ext u
      exact S.displacement_zero u
    change J.left.pull (unitaryOp (S.displacement 0)) = 1
    rw [h, J.left.total]
  have hNorm (p : Amp) (u : Y.E) : ‖W p u‖ ≤ ‖u‖ := by
    have h : ‖W p‖ ≤ 1 :=
      (pullNorm J.left.toOperation _).trans (S.displacement p).toLinearIsometry.norm_toContinuousLinearMap_le
    simpa only [one_mul] using
      (W p).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right h (norm_nonneg u))
  have hAdd {p q : Amp} (hp : Amplitude p) (hq : Amplitude q) (u : Y.E) :
      ‖Δ (p + q) u‖ ≤ ‖Δ q u‖ + ‖Δ p (W q u)‖ := by
    have hPhase : ‖ordinaryPhase p q‖ = 1 := by
      simp [ordinaryPhase, Complex.norm_exp, Complex.mul_re]
    have hMul (w : Y.E) : W p (W q w) = ordinaryPhase p q • W (p + q) w :=
      stationWeylPlane_mul S J hp hq w
    have hExpand : ordinaryPhase p q • Δ (p + q) u =
        W p (Δ q u) + Δ p (W q u) := by
      dsimp only [Δ]
      rw [smul_sub, ← hMul (A u), ← map_smul A, ← hMul u, map_sub, sub_add_sub_cancel]
    calc
      ‖Δ (p + q) u‖ = ‖ordinaryPhase p q • Δ (p + q) u‖ := by
        rw [norm_smul, hPhase, one_mul]
      _ ≤ ‖W p (Δ q u)‖ + ‖Δ p (W q u)‖ := by
        rw [hExpand]
        exact norm_add_le _ _
      _ ≤ _ := add_le_add (hNorm p _) le_rfl
  have hFinite (t : AxisIndex ι → ℝ) (s : Finset (AxisIndex ι)) :
      Amplitude (∑ j ∈ s, t j • g j) ∧ ∀ u : Y.E,
        ‖Δ (∑ j ∈ s, t j • g j) u‖ ≤ ∑ j ∈ s, C * |t j| * ‖u‖ := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨by simpa using zero_amplitude, fun u => by simp [Δ, hZero]⟩
    | @insert j s hj ih =>
      have hLine := line_valid (stationAxis_valid hg j) (t j)
      simp only [Finset.sum_insert hj]
      refine ⟨amplitude_add hLine ih.1, fun u => (hAdd hLine ih.1 u).trans ?_⟩
      calc
        _ ≤ (∑ k ∈ s, C * |t k| * ‖u‖) + C * |t j| * ‖u‖ :=
          add_le_add (ih.2 u) ((ha j (t j) _).trans
            (mul_le_mul_of_nonneg_left (hNorm _ u) (mul_nonneg hC (abs_nonneg _))))
        _ = _ := add_comm _ _
  refine ⟨by positivity, ?_⟩
  intro η _ f R hf v
  have hR := hf.1
  let price (j : AxisIndex ι) (i : η) :=
    (2 * C * ‖v‖) * ‖pairAmp (f i) (g (j.1, !j.2))‖
  have hCoeff (i : η) (j : AxisIndex ι) :
      |stationReturnedCoeff g (f i) j| ≤ 2 * ‖pairAmp (f i) (g (j.1, !j.2))‖ := by
    have hIm (k : AxisIndex ι) : |(pairAmp (g k) (f i)).im| ≤ ‖pairAmp (f i) (g k)‖ := by
      rw [← pair_conj (f i) (g k), Complex.conj_im, abs_neg]
      exact Complex.abs_im_le_norm _
    rcases j with ⟨j, _ | _⟩
    all_goals
      simpa [stationReturnedCoeff, abs_mul] using
        mul_le_mul_of_nonneg_left (hIm (j, _)) (by norm_num : (0 : ℝ) ≤ 2)
  have hPoint (i : η) : ‖Δ (f i) v‖ ≤ ∑ j, price j i := by
    let r := stationReturnedResidual g (f i)
    let q := stationPortProjection g (f i)
    have hResidual := stationReturnedResidual_orthogonal g hg (hf.2.1 i)
    have hComm (u : Y.E) : Δ r u = 0 := by
      have he := DFunLike.congr_fun (hr r hResidual.1 hResidual.2).eq u
      exact sub_eq_zero.mpr he
    have hq := hFinite (stationReturnedCoeff g (f i)) Finset.univ
    have hSplit : f i = r + q := by
      dsimp only [r, q]
      rw [stationReturnedResidual_eq, sub_add_cancel]
    calc
      ‖Δ (f i) v‖ = ‖Δ (r + q) v‖ := by rw [← hSplit]
      _ ≤ ‖Δ q v‖ := by
        have h := hAdd (p := r) (q := q) hResidual.1 hq.1 v
        rwa [hComm, norm_zero, add_zero] at h
      _ ≤ ∑ j, C * |stationReturnedCoeff g (f i) j| * ‖v‖ := hq.2 v
      _ ≤ ∑ j, price j i := Finset.sum_le_sum fun j _ => by
        calc
          _ ≤ C * (2 * ‖pairAmp (f i) (g (j.1, !j.2))‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCoeff i j) hC) (norm_nonneg _)
          _ = price j i := by dsimp only [price]; ring
  let bound := 2 * M * C * R * ‖v‖
  have hBound : 0 ≤ bound := by dsimp only [bound]; positivity
  have hPrice (j : AxisIndex ι) : (∑ i, ‖price j i‖^2) ≤ bound^2 := by
    let k := (j.1, !j.2)
    have hScale : 0 ≤ 2 * C * ‖v‖ := by positivity
    calc
      _ = (2 * C * ‖v‖)^2 * ∑ i, ‖pairAmp (f i) (g k)‖^2 := by
        simp only [price, k, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hScale (norm_nonneg _)),
          mul_pow, Finset.mul_sum]
      _ ≤ (2 * C * ‖v‖)^2 * (R * normAmp (g k))^2 :=
        mul_le_mul_of_nonneg_left (hf.2.2 _ (stationAxis_valid hg k)) (sq_nonneg _)
      _ = ((2 * C * ‖v‖) * (R * normAmp (g k)))^2 :=
        (mul_pow (2 * C * ‖v‖) (R * normAmp (g k)) 2).symm
      _ ≤ bound^2 := by
        apply pow_le_pow_left₀ (mul_nonneg hScale (mul_nonneg hR (Real.sqrt_nonneg _))) _ 2
        calc
          _ ≤ (2 * C * ‖v‖) * (R * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSize k) hR) hScale
          _ = bound := by dsimp only [bound]; ring
  have hPriceSum (s : Finset (AxisIndex ι)) :
      (∑ i, ‖∑ j ∈ s, price j i‖^2) ≤ ((s.card : ℝ) * bound)^2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have h := stationSumSquareAdd (price j) (fun i => ∑ k ∈ s, price k i)
        hBound (mul_nonneg (Nat.cast_nonneg _) hBound) (hPrice j) ih
      simpa only [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm ((s.card : ℝ) * bound) bound] using h
  calc
    _ ≤ ∑ i, ‖∑ j, price j i‖^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((hPoint i).trans (Real.le_norm_self _)) 2
    _ ≤ ((Fintype.card (AxisIndex ι) : ℝ) * bound)^2 := by
      simpa only [Finset.card_univ] using hPriceSum Finset.univ
    _ = _ := by dsimp only [bound]; ring

end QG.Scalar.Measurements.Stations
