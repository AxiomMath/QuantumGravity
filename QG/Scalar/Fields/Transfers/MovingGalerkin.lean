import QG.Scalar.Fields.Transfers.MovingGraphPropagation
import QG.Scalar.Fields.Transfers.MovingSpectralCut
import QG.Scalar.Fields.Operators.StrongGalerkin

/-! The first two bounded inverse-weight commutators suffice for strong
convergence of the sharp Galerkin evolutions on the completed carrier. -/

noncomputable section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

variable {H : Hilbert}

def movingCutGenerator (E : Spectrum H) (T : Op H) (n : ℕ) : Op H :=
  movingCutProjection E n * T * movingCutWeight E n

theorem movingCutGenerator_skew {E : Spectrum H} {T : Op H} (n : ℕ)
    (hT : T.adjoint * Removal.graphInverse E 1 = -(Removal.graphInverse E 1 * T)) :
    (movingCutGenerator E T n).adjoint = -(movingCutGenerator E T n) := by
  let G := Removal.graphInverse E 1
  let P := movingCutProjection E n
  let F := movingCutWeight E n
  have hPF : G * F = P := movingCutWeight_cancel E n
  have hFP : F * G = P := (movingCutWeight_commute E 1 n).eq.trans hPF
  have hFs : star F = F := (movingCutWeight_self E n).star_eq
  have hPs : star P = P := (movingCutProjection_star E n).2.star_eq
  change star (P * T * F) = -(P * T * F)
  rw [star_mul, star_mul, hFs, hPs]
  calc
    F * (star T * P) = F * (star T * G) * F := by rw [mul_assoc F, mul_assoc, hPF]
    _ = -(P * T * F) := by rw [show star T * G = -(G * T) from hT, mul_neg, neg_mul, ← mul_assoc F, hFP]

private theorem graphInverse_one_norm (E : Spectrum H) (hE : E.nonnegative) :
    ‖Removal.graphInverse E 1‖ ≤ 1 :=
  (Spectral.inversePowerAt hE (by norm_num : (0 : ℝ) ≤ (1 : ℕ))).2

private theorem movingCut_error (E : Spectrum H) (hE : E.nonnegative) {T Q : Op H}
    (hQ : T * Removal.graphInverse E 1 - Removal.graphInverse E 1 * T =
      Removal.graphInverse E 1 * (Q * Removal.graphInverse E 1))
    {n : ℕ} (hn : 0 < n) :
    ‖T * Removal.graphInverse E 1 - movingCutGenerator E T n * Removal.graphInverse E 2‖ ≤
      (n : ℝ)⁻¹ * (2 * ‖T‖ + ‖Q‖) := by
  let G := Removal.graphInverse E 1
  let P := movingCutProjection E n
  let F := movingCutWeight E n
  let A := T * G
  have hF : F * G = P := (movingCutWeight_commute E 1 n).eq.trans (movingCutWeight_cancel E n)
  have hP : Commute P G := movingCutProjection_commute E 1 n
  have hW : Removal.graphInverse E 2 = G * G := by
    apply ContinuousLinearMap.ext
    intro v
    exact Removal.graphInverse_add hE 1 1 v
  have hA : A = G * (T + Q * G) := by
    rw [mul_add, ← sub_eq_iff_eq_add']
    exact hQ
  have hd : movingCutGenerator E T n * Removal.graphInverse E 2 = P * A * P := by
    change (P * T * F) * Removal.graphInverse E 2 = P * (T * G) * P
    simp only [hW, mul_assoc, ← hP.eq]
    rw [← mul_assoc F, hF]
  have he : A - P * A * P = (1 - P) * A + P * A * (1 - P) := by noncomm_ring
  have hG := graphInverse_one_norm E hE
  have hp := (movingCutProjection_star E n).norm_le
  have htail := movingCutProjection_tail E hn
  have hQG : ‖Q * G‖ ≤ ‖Q‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hG)
  have hleft : ‖(1 - P) * A‖ ≤ (n : ℝ)⁻¹ * (‖T‖ + ‖Q‖) := by
    rw [hA, ← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul htail ((norm_add_le _ _).trans (add_le_add_right hQG _))
      (norm_nonneg _) (by positivity))
  have hright : ‖P * A * (1 - P)‖ ≤ (n : ℝ)⁻¹ * ‖T‖ := by
    have he' : P * A * (1 - P) = (P * T) * ((1 - P) * G) := by
      change P * (T * G) * (1 - P) = _
      rw [mul_assoc P, mul_assoc T, ((Commute.one_left G).sub_left hP).eq, ← mul_assoc]
    have hPT : ‖P * T‖ ≤ ‖T‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hp)
    rw [he', mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul hPT htail (norm_nonneg _) (norm_nonneg _))
  change ‖A - movingCutGenerator E T n * Removal.graphInverse E 2‖ ≤ _
  rw [hd, he]
  exact (norm_add_le _ _).trans ((add_le_add hleft hright).trans_eq (by ring))


private theorem movingCut_cauchy_price (E : Spectrum H) (hE : E.nonnegative)
    {T Q : Op H} (hQ : T * Removal.graphInverse E 1 - Removal.graphInverse E 1 * T =
      Removal.graphInverse E 1 * (Q * Removal.graphInverse E 1))
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) {v z : H.E} (hz : Graph (E.power 2) v z) :
    ‖movingCutGenerator E T n v - movingCutGenerator E T m v‖ ≤
      (2 * (n : ℝ)⁻¹ * (2 * ‖T‖ + ‖Q‖)) * ‖z‖ := by
  let G := Removal.graphInverse E 2
  let A := T * Removal.graphInverse E 1
  have he (j : ℕ) : movingCutGenerator E T j v - A z =
      ((movingCutGenerator E T j * G) - A) z := by
    rw [(Removal.graphInverse_iff hE 2 v z).mp hz]
    rfl
  have hBound (j : ℕ) (hj : 0 < j) :
      ‖movingCutGenerator E T j v - A z‖ ≤ (j : ℝ)⁻¹ * (2 * ‖T‖ + ‖Q‖) * ‖z‖ := by
    rw [he]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_sub_rev]
    exact movingCut_error E hE hQ hj
  have hInv : (m : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnm)
  calc
    _ ≤ ‖movingCutGenerator E T n v - A z‖ + ‖A z - movingCutGenerator E T m v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (n : ℝ)⁻¹ * (2 * ‖T‖ + ‖Q‖) * ‖z‖ + (n : ℝ)⁻¹ * (2 * ‖T‖ + ‖Q‖) * ‖z‖ := by
      rw [norm_sub_rev (A z)]
      exact add_le_add (hBound n hn) ((hBound m (hn.trans_le hnm)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hInv (by positivity)) (norm_nonneg _)))
    _ = _ := by ring

private theorem graphBound_of_strong_limit {E : Spectrum H} (hE : E.nonnegative)
    {m : ℕ} {v : ℕ → H.E} {u : H.E} (h : Tendsto v atTop (𝓝 u))
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ n, E.graphBound m (v n) B) :
    E.graphBound m u B := by
  let G := Removal.graphInverse E m
  have hG : IsSelfAdjoint G := Removal.graphInverse_self hE m
  obtain ⟨w, hw, hn⟩ := exists_of_inner_le G hG (Removal.graphInverse_dense hE m) hB (v := u) (by
    intro y
    refine le_of_tendsto ((((innerSL ℂ y).continuous.tendsto u).comp h).norm) (Eventually.of_forall fun n => ?_)
    obtain ⟨z, hz, hn⟩ := hv n
    change ‖⟪y, v n⟫_ℂ‖ ≤ B * ‖G y‖
    have he : v n = G z := (Removal.graphInverse_iff hE m _ _).mp hz
    have hp : ⟪G y, z⟫_ℂ = ⟪y, G z⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hG y z)
    rw [he, ← hp, mul_comm B]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  exact ⟨w, (Removal.graphInverse_iff hE m u w).mpr hw, hn⟩

private theorem movingCut_continuous {E : Spectrum H} {T : ℝ → Op H}
    (hT : ∀ v, Continuous (fun t => T t v)) (n : ℕ) (v : H.E) :
    Continuous (fun t => movingCutGenerator E (T t) n v) :=
  (movingCutProjection E n).continuous.comp (hT (movingCutWeight E n v))

private theorem movingCut_local_bound {E : Spectrum H} {T Q₁ Q₂ : ℝ → Op H}
    (h : ∀ r t : ℝ, ∃ C : ℝ≥0, ∀ s ∈ uIcc r t,
      ‖T s‖ ≤ C ∧ ‖Q₁ s‖ ≤ C ∧ ‖Q₂ s‖ ≤ C) (n : ℕ) (a b : ℝ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖movingCutGenerator E (T t) n‖ ≤ M := by
  obtain ⟨C, hC⟩ := h a b
  refine ⟨C * ‖movingCutWeight E n‖₊, fun t ht => ?_⟩
  have hp := (movingCutProjection_star E n).norm_le
  have ht' : t ∈ uIcc a b := ⟨(min_le_left ..).trans ht.1, ht.2.trans (le_max_right ..)⟩
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans (hC t ht').1))
    (norm_nonneg _))

set_option maxHeartbeats 1800000 in
/-- Sharp cut evolutions converge strongly at every pair of dates on the
whole Hilbert space. The limiting unitary retains the second maximal graph
with the same exponential bound as every cutoff. The generator itself need
only be bounded after the first inverse weight, with the two indicated
commutators. These assumptions are uniform in the sharp cutoff. -/
theorem exists_movingSpectralEvolution {E : Spectrum H} (hE : E.nonnegative)
    (T Q₁ Q₂ : ℝ → Op H)
    (hT : ∀ v, Continuous (fun t => T t v))
    (hSkew : ∀ t, (T t).adjoint * Removal.graphInverse E 1 =
      -(Removal.graphInverse E 1 * T t))
    (hQ₁ : ∀ t, T t * Removal.graphInverse E 1 - Removal.graphInverse E 1 * T t =
      Removal.graphInverse E 1 * (Q₁ t * Removal.graphInverse E 1))
    (hQ₂ : ∀ t, T t * Removal.graphInverse E 2 - Removal.graphInverse E 2 * T t =
      Removal.graphInverse E 2 * (Q₂ t * Removal.graphInverse E 1))
    (hLocal : ∀ r t : ℝ, ∃ C : ℝ≥0, ∀ s ∈ uIcc r t,
      ‖T s‖ ≤ C ∧ ‖Q₁ s‖ ≤ C ∧ ‖Q₂ s‖ ≤ C) :
    let A (n : ℕ) (t : ℝ) := movingCutGenerator E (T t) n
    let hA (n : ℕ) (t : ℝ) := movingCutGenerator_skew n (hSkew t)
    let hC (n : ℕ) := movingCut_continuous hT n
    let hB (n : ℕ) := movingCut_local_bound hLocal n
    ∃ U : ℝ → ℝ → Unitary H H,
      (∀ r t v, Tendsto (fun n => strongCutEvolution (A n) (hA n) (hC n) (hB n) r t v)
        atTop (𝓝 (U r t v))) ∧
      (∀ r v, U r r v = v) ∧
      (∀ r s t v, U s t (U r s v) = U r t v) ∧
      ∀ r t M, 0 ≤ M → (∀ s ∈ uIcc r t, ‖Q₂ s‖ ≤ M) →
        ∀ v z, Graph (E.power 2) v z → E.graphBound 2 (U r t v) (Real.exp (M * |t-r|) * ‖z‖) := by
  intro A hA hC hB
  let V (n : ℕ) := strongCutEvolution (A n) (hA n) (hC n) (hB n)
  let G := Removal.graphInverse E 2
  have hG : ∀ z, Graph (E.power 2) (G z) z := fun z =>
    (Removal.graphInverse_iff hE 2 _ _).mpr rfl
  have hTotal : Total (fun z : H.E => G z) :=
    (totalSpan _).mpr ((Removal.graphInverse_dense hE 2).mono Submodule.subset_span)
  have hProp (n : ℕ) (r t : ℝ) {M : ℝ} (hM : ∀ s ∈ uIcc r t, ‖Q₂ s‖ ≤ M)
      {v z : H.E} (hz : Graph (E.power 2) v z) :
      E.graphBound 2 (V n r t v) (Real.exp (M * |t-r|) * ‖z‖) := by
    exact moving_sandwiched_graph_propagation hE 2 (movingCutProjection_star E n).norm_le
      (movingCutWeight_cancel E n) (movingCutProjection_commute E 2 n)
      (movingCutWeight_commute E 2 n) r t
      (strongCutEvolution_at (A n) (hA n) (hC n) (hB n) r)
      (fun s => strongCutEvolution_deriv (A n) (hA n) (hC n) (hB n) r s)
      (fun s _ => hA n s) (fun s _ => hQ₂ s) hM hz
  obtain ⟨U,hU,hAt,hComp⟩ := exists_strongGalerkin hTotal A hA hC hB (by
    intro z r t ε hε
    obtain ⟨C,hLocal⟩ := hLocal r t
    let B := 6 * (C : ℝ) * (Real.exp ((C : ℝ) * |t-r|) * ‖z‖)
    obtain ⟨N,hN⟩ := exists_nat_gt (1 + B / ε)
    have hB0 : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨N, fun n hn m hnm s hs => ?_⟩
    have hn' : (1 + B / ε : ℝ) < n := hN.trans_le (Nat.cast_le.mpr hn)
    have hp : (0 : ℝ) < n := by linarith [div_nonneg hB0 hε.le]
    have hns : 0 < n := Nat.cast_pos.mp hp
    have hsmall : |s-r| ≤ |t-r| := by
      rcases le_total r t with h | h
      · rw [uIcc_of_le h] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hs.2]
      · rw [uIcc_comm, uIcc_of_le h] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr h)]
        linarith [hs.1]
    have hSub : uIcc r s ⊆ uIcc r t := by
      intro a ha
      exact ⟨(le_min (min_le_left _ _) hs.1).trans ha.1,
        ha.2.trans (max_le (le_max_left _ _) hs.2)⟩
    obtain ⟨w,hw,hwB⟩ := hProp n r s (fun a ha => (hLocal a (hSub ha)).2.2) (hG z)
    have hwB' : ‖w‖ ≤ Real.exp ((C : ℝ) * |t-r|) * ‖z‖ :=
      hwB.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hsmall C.coe_nonneg)) (norm_nonneg _))
    have hSize : 2 * ‖T s‖ + ‖Q₁ s‖ ≤ 3 * (C : ℝ) := by
      obtain ⟨hTs,hQs,_⟩ := hLocal s hs
      linarith
    change ‖movingCutGenerator E (T s) n (V n r s (G z)) -
      movingCutGenerator E (T s) m (V n r s (G z))‖ ≤ ε
    calc
      _ ≤ (2 * (n : ℝ)⁻¹ * (2 * ‖T s‖ + ‖Q₁ s‖)) * ‖w‖ :=
        movingCut_cauchy_price E hE (hQ₁ s) hns hnm hw
      _ ≤ (2 * (n : ℝ)⁻¹ * (3 * (C : ℝ))) * (Real.exp ((C : ℝ) * |t-r|) * ‖z‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hSize (by positivity)) hwB' (norm_nonneg _) (by positivity)
      _ = B / n := by simp only [B, div_eq_mul_inv]; ring
      _ ≤ ε := (div_le_iff₀ hp).mpr (by
        have hc := (div_lt_iff₀ hε).mp (show B / ε < n by linarith)
        simpa only [mul_comm] using hc.le))
  exact ⟨U,hU,hAt,hComp,fun r t M _ hM v z hz =>
    graphBound_of_strong_limit hE (hU r t v) (by positivity) (fun n => hProp n r t hM hz)⟩

/-- The same sharp-cut limit preserves every maximal energy graph for which
the generator has a bounded regularized commutator. Only the first two
weights are used for existence. -/
theorem exists_movingSpectralEvolution_all {E : Spectrum H} (hE : E.nonnegative)
    (T : ℝ → Op H) (Q : ℕ → ℝ → Op H)
    (hT : ∀ v, Continuous (fun t => T t v))
    (hSkew : ∀ t, (T t).adjoint * Removal.graphInverse E 1 =
      -(Removal.graphInverse E 1 * T t))
    (hQ : ∀ m t, T t * Removal.graphInverse E m - Removal.graphInverse E m * T t =
      Removal.graphInverse E m * (Q m t * Removal.graphInverse E 1))
    (hLocal : ∀ r t : ℝ, ∃ C : ℝ≥0, ∀ s ∈ uIcc r t,
      ‖T s‖ ≤ C ∧ ‖Q 1 s‖ ≤ C ∧ ‖Q 2 s‖ ≤ C) :
    let A (n : ℕ) (t : ℝ) := movingCutGenerator E (T t) n
    let hA (n : ℕ) (t : ℝ) := movingCutGenerator_skew n (hSkew t)
    let hC (n : ℕ) := movingCut_continuous hT n
    let hB (n : ℕ) := movingCut_local_bound hLocal n
    ∃ U : ℝ → ℝ → Unitary H H,
      (∀ r t v, Tendsto (fun n => strongCutEvolution (A n) (hA n) (hC n) (hB n) r t v)
        atTop (𝓝 (U r t v))) ∧
      (∀ r v, U r r v = v) ∧
      (∀ r s t v, U s t (U r s v) = U r t v) ∧
      ∀ (m : ℕ) r t M, 0 ≤ M → (∀ s ∈ uIcc r t, ‖Q m s‖ ≤ M) →
        ∀ v z, Graph (E.power m) v z → E.graphBound m (U r t v) (Real.exp (M * |t-r|) * ‖z‖) := by
  intro A hA hC hB
  obtain ⟨U, hLim, hId, hComp, _⟩ :=
    exists_movingSpectralEvolution hE T (Q 1) (Q 2) hT hSkew (hQ 1) (hQ 2) hLocal
  refine ⟨U, hLim, hId, hComp, fun m r t M _ hM v z hz => ?_⟩
  refine graphBound_of_strong_limit hE (hLim r t v) (by positivity) fun n => ?_
  exact moving_sandwiched_graph_propagation hE m (movingCutProjection_star E n).norm_le
    (movingCutWeight_cancel E n) (movingCutProjection_commute E m n)
    (movingCutWeight_commute E m n) r t
    (strongCutEvolution_at (A n) (hA n) (hC n) (hB n) r)
    (fun s => strongCutEvolution_deriv (A n) (hA n) (hC n) (hB n) r s)
    (fun s _ => hA n s) (fun s _ => hQ m s) hM hz

end QG.Scalar.Fields
