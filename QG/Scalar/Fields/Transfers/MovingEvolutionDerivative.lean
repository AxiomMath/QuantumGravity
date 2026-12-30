import QG.Scalar.Fields.Transfers.MovingGalerkin

/-! Differentiation of the unbounded moving evolution on the second
spectral graph, using interpolation for the generator's first graph. -/

noncomputable section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

variable {H : Hilbert}

open private movingCut_error movingCut_continuous movingCut_local_bound
  from QG.Scalar.Fields.Transfers.MovingGalerkin

private theorem movingCut_norm_on_graph {E : Spectrum H} (hE : E.nonnegative)
    (T : Op H) (n : ℕ) {v w : H.E} (hw : Graph (E.power 1) v w) :
    ‖movingCutGenerator E T n v‖ ≤ ‖T‖ * ‖w‖ := by
  let P := movingCutProjection E n
  let F := movingCutWeight E n
  let G := Removal.graphInverse E 1
  have hF : F * G = P := (movingCutWeight_commute E 1 n).eq.trans (movingCutWeight_cancel E n)
  have he : F v = P w := by
    have h : v = G w := (Removal.graphInverse_iff hE 1 v w).mp (by simpa only [Nat.cast_one] using hw)
    rw [h]
    exact DFunLike.congr_fun hF w
  have hp := (movingCutProjection_star E n).norm_le
  have hcontr (u : H.E) : ‖P u‖ ≤ ‖u‖ :=
    P.le_of_opNorm_le hp u |>.trans_eq (one_mul _)
  change ‖P (T (F v))‖ ≤ _
  rw [he]
  exact (hcontr _).trans ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hcontr _) (norm_nonneg _)))

private theorem movingCut_secant_bound {p q : ℝ → H.E} {r t : ℝ} {b : ℝ}
    (h : ∀ s ∈ uIcc r t, HasDerivAt p (q s) s)
    (hb : ∀ s ∈ uIcc r t, ‖q s‖ ≤ b) :
    ‖p t - p r‖ ≤ b * |t-r| := by
  simpa only [Real.norm_eq_abs] using
    (convex_uIcc r t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (h s hs).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc

private theorem movingCut_width {r t s : ℝ} (hs : s ∈ uIcc r t) :
    |s-r| ≤ |t-r| := by
  rcases le_total r t with h | h
  · rw [uIcc_of_le h] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hs.2]
  · rw [uIcc_comm, uIcc_of_le h] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hs.1]

private theorem movingCut_interval_subset {r t t₀ t₁ : ℝ}
    (hr : r ∈ uIcc t₀ t₁) (ht : t ∈ uIcc t₀ t₁) : uIcc r t ⊆ uIcc t₀ t₁ := by
  intro s hs
  exact ⟨(le_min hr.1 ht.1).trans hs.1, hs.2.trans (max_le hr.2 ht.2)⟩

set_option maxHeartbeats 1800000 in
private theorem movingSpectral_initial_derivative {E : Spectrum H} (hE : E.nonnegative)
    {T Q₁ Q₂ : ℝ → Op H}
    (hT : ∀ v, Continuous (fun t => T t v))
    (hSkew : ∀ t, (T t).adjoint * Removal.graphInverse E 1 =
      -(Removal.graphInverse E 1 * T t))
    (hQ₁ : ∀ t, T t * Removal.graphInverse E 1 - Removal.graphInverse E 1 * T t =
      Removal.graphInverse E 1 * (Q₁ t * Removal.graphInverse E 1))
    (hQ₂ : ∀ t, T t * Removal.graphInverse E 2 - Removal.graphInverse E 2 * T t =
      Removal.graphInverse E 2 * (Q₂ t * Removal.graphInverse E 1))
    (hLocal : ∀ r t : ℝ, ∃ C : ℝ≥0, ∀ s ∈ uIcc r t,
      ‖T s‖ ≤ C ∧ ‖Q₁ s‖ ≤ C ∧ ‖Q₂ s‖ ≤ C)
    (r : ℝ) {v z : H.E} (hz : Graph (E.power 2) v z)
    (u : ℝ → H.E)
    (hU : ∀ t, Tendsto (fun n : ℕ => strongCutEvolution
      (fun s => movingCutGenerator E (T s) n) (fun s => movingCutGenerator_skew n (hSkew s))
      (movingCut_continuous hT n) (movingCut_local_bound hLocal n) r t v) atTop (𝓝 (u t))) :
    HasDerivAt u (T r (Removal.graphInverse E 1 z)) r := by
  let A (n : ℕ) (s : ℝ) := movingCutGenerator E (T s) n
  let hA (n : ℕ) (s : ℝ) := movingCutGenerator_skew n (hSkew s)
  let hC (n : ℕ) := movingCut_continuous (E := E) hT n
  let hB (n : ℕ) := movingCut_local_bound (E := E) hLocal n
  let V (n : ℕ) (s : ℝ) := strongCutEvolution (A n) (hA n) (hC n) (hB n) r s v
  let G := Removal.graphInverse E 1
  let w := T r (G z)
  let J := uIcc (r-1) (r+1)
  have hJ : J = Icc (r-1) (r+1) := uIcc_of_le (by linarith)
  have hrJ : r ∈ J := by rw [hJ]; exact ⟨by linarith, by linarith⟩
  obtain ⟨C,hC'⟩ := hLocal (r-1) (r+1)
  let B := Real.exp C * ‖z‖
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hInit (n : ℕ) : V n r = v := strongCutEvolution_at (A n) (hA n) (hC n) (hB n) r v
  have hD (n : ℕ) (s : ℝ) : HasDerivAt (V n) (A n s (V n s)) s :=
    strongCutEvolution_deriv (A n) (hA n) (hC n) (hB n) r s v
  have hu₀ : u r = v := tendsto_nhds_unique (hU r)
    (tendsto_const_nhds.congr fun n => (hInit n).symm)
  have hNorm (s : ℝ) (hs : s ∈ J) : |s-r| ≤ 1 := by
    rw [hJ] at hs
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hGraph (n : ℕ) (s : ℝ) (hs : s ∈ J) : E.graphBound 2 (V n s) B := by
    obtain ⟨z',hz',hprice⟩ := moving_sandwiched_graph_propagation hE 2
      (movingCutProjection_star E n).norm_le (movingCutWeight_cancel E n)
      (movingCutProjection_commute E 2 n) (movingCutWeight_commute E 2 n)
      r s (strongCutEvolution_at (A n) (hA n) (hC n) (hB n) r)
      (fun q => strongCutEvolution_deriv (A n) (hA n) (hC n) (hB n) r q)
      (fun q _ => hA n q) (fun q _ => hQ₂ q)
      (fun q hq => (hC' q (movingCut_interval_subset hrJ hs hq)).2.2) hz
    refine ⟨z', hz', hprice.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (norm_nonneg _))⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hNorm s hs) C.coe_nonneg
  have hSpeed (n : ℕ) (s : ℝ) (hs : s ∈ J) : ‖A n s (V n s)‖ ≤ C * B := by
    obtain ⟨z',hz',hprice⟩ := hGraph n s hs
    obtain ⟨q,hq,hqB⟩ := Spectral.powerMono hE (by norm_num : (1 : ℝ) ≤ 2) hz'
    exact (movingCut_norm_on_graph hE (T s) n hq).trans
      (mul_le_mul (hC' s hs).1 (hqB.trans hprice) (norm_nonneg _) C.coe_nonneg)
  have hInc (n : ℕ) (s : ℝ) (hs : s ∈ J) : ‖V n s - v‖ ≤ C * B * |s-r| := by
    rw [← hInit n]
    exact movingCut_secant_bound (fun q _ => hD n q)
      (fun q hq => hSpeed n q (movingCut_interval_subset hrJ hs hq))
  have hGraphDiff (n : ℕ) (s : ℝ) (hs : s ∈ J) :
      E.graphBound 1 (V n s - v) (Real.sqrt (C * B * |s-r| * (B + ‖z‖))) := by
    obtain ⟨z',hz',hprice⟩ := hGraph n s hs
    have hg : Graph (E.power 2) (V n s - v) (z'-z) := by
      obtain ⟨hmem, hval⟩ := hz'
      obtain ⟨hmem', hval'⟩ := hz
      exact ⟨sub_mem hmem hmem', by
        change (E.power 2).toFun (⟨V n s, hmem⟩ - ⟨v, hmem'⟩) = _
        rw [map_sub]
        exact congrArg₂ (· - ·) hval hval'⟩
    have h0 : Graph (E.power 0) (V n s - v) (V n s - v) := (Spectral.powerZero E _ _).mpr rfl
    obtain ⟨q,hq,hqB⟩ := Spectral.powerMidpoint hE (by norm_num : (0 : ℝ) ≤ 2) h0 hg
    refine ⟨q, by simpa only [zero_add, show (2 : ℝ) / 2 = 1 by norm_num] using hq, ?_⟩
    have h := hqB.trans (mul_le_mul (hInc n s hs)
      ((norm_sub_le _ _).trans (add_le_add_left hprice _)) (norm_nonneg _) (by positivity))
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr h
  have hCutError (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : s ∈ J) :
      ‖A n s v - T s (G z)‖ ≤ (n : ℝ)⁻¹ * (3 * (C : ℝ)) * ‖z‖ := by
    have hv := (Removal.graphInverse_iff hE 2 _ _).mp hz
    have he : A n s v - T s (G z) = (A n s * Removal.graphInverse E 2 - T s * G) z := by
      rw [hv]
      rfl
    rw [he]
    have h : 2 * ‖T s‖ + ‖Q₁ s‖ ≤ 3 * (C : ℝ) := by
      obtain ⟨hT',hQ',_⟩ := hC' s hs
      linarith
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_sub_rev]
    exact (movingCut_error E hE (hQ₁ s) hn).trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hCoeff : ContinuousAt (fun s : ℝ => (C : ℝ) * Real.sqrt (C * B * |s-r| * (B + ‖z‖)) +
      ‖T s (G z) - w‖) r := by fun_prop (disch := exact hT (G z))
  have hCoeffZero : (C : ℝ) * Real.sqrt (C * B * |r-r| * (B + ‖z‖)) +
      ‖T r (G z) - w‖ = 0 := by simp [w]
  have hCoeffSmall : ∀ᶠ s in 𝓝 r, (C : ℝ) *
      Real.sqrt (C * B * |s-r| * (B + ‖z‖)) + ‖T s (G z) - w‖ < ε / 3 :=
    hCoeff.tendsto (Iio_mem_nhds (by rw [hCoeffZero]; linarith))
  obtain ⟨δ,hδ,hδC⟩ := Metric.eventually_nhds_iff.mp hCoeffSmall
  have hnBound : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (3 * (C : ℝ)) * ‖z‖ ≤ ε / 3 := by
    have ht := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).mul_const
      (3 * (C : ℝ)) |>.mul_const ‖z‖
    simp only [Function.comp_apply, zero_mul] at ht
    exact ht.eventually (Iic_mem_nhds (by linarith))
  have hBall : Metric.ball (0 : ℝ) (min δ 1) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (lt_min hδ zero_lt_one)
  have hNhds : ∀ᶠ d : ℝ in 𝓝[≠] 0, |d| < min δ 1 :=
    (show ∀ᶠ d in 𝓝[≠] (0 : ℝ), d ∈ Metric.ball (0 : ℝ) (min δ 1) from
      nhdsWithin_le_nhds hBall).mono fun d hd => by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hd
  filter_upwards [hNhds, self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0)] with d hd hd₀
  let t := r + d
  have htr : |t-r| = |d| := congrArg abs (by dsimp [t]; ring)
  have htJ : t ∈ J := by
    rw [hJ]
    have hb := abs_lt.mp (hd.trans_le (min_le_right δ 1))
    exact ⟨by dsimp [t]; linarith [hb.1], by dsimp [t]; linarith [hb.2]⟩
  have hBound (n : ℕ) (hn : 0 < n) (hnB : (n : ℝ)⁻¹ * (3 * (C : ℝ)) * ‖z‖ ≤ ε / 3)
      (s : ℝ) (hs : s ∈ uIcc r t) : ‖A n s (V n s) - w‖ ≤ 2 * ε / 3 := by
    have hsJ := movingCut_interval_subset hrJ htJ hs
    have hsmall := (movingCut_width hs).trans_lt (by rw [htr]; exact hd.trans_le (min_le_left δ 1))
    have hContinuous := hδC (by simpa only [Real.dist_eq] using hsmall)
    obtain ⟨q,hq,hqB⟩ := hGraphDiff n s hsJ
    have hp : ‖A n s (V n s) - A n s v‖ ≤
        (C : ℝ) * Real.sqrt (C * B * |s-r| * (B + ‖z‖)) := by
      rw [← map_sub]
      exact (movingCut_norm_on_graph hE (T s) n hq).trans
        (mul_le_mul (hC' s hsJ).1 hqB (norm_nonneg _) C.coe_nonneg)
    calc
      _ ≤ ‖A n s (V n s) - A n s v‖ + ‖A n s v - T s (G z)‖ + ‖T s (G z) - w‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (T s (G z)) _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
      _ ≤ _ := by linarith [hp, (hCutError n hn s hsJ).trans hnB]
  have hSec : ‖u t - v - d • w‖ ≤ (2 * ε / 3) * |d| := by
    have htLimit := (((hU t).sub_const v).sub_const (d • w)).norm
    refine le_of_tendsto htLimit ?_
    filter_upwards [eventually_gt_atTop 0, hnBound] with n hn hnB
    have hAffine (s : ℝ) : HasDerivAt (fun a : ℝ => (a-r) • w) w s := by
      simpa only [one_smul, id_eq] using (((hasDerivAt_id s).sub_const r).smul_const w)
    have h := movingCut_secant_bound (r := r) (t := t)
      (fun s _ => (hD n s).sub (hAffine s)) (hBound n hn hnB)
    have he : t-r = d := by dsimp [t]; ring
    change ‖V n t - v - d • w‖ ≤ _
    change ‖(V n t - (t-r) • w) - (V n r - (r-r) • w)‖ ≤ _ at h
    rwa [hInit, sub_self, zero_smul, sub_zero, he, sub_right_comm] at h
  have hd' : d ≠ 0 := hd₀
  rw [show u (r + d) = u t from rfl, hu₀]
  rw [dist_eq_norm]
  change ‖d⁻¹ • (u t - v) - w‖ < ε
  have hExp : d⁻¹ • (u t - v) - w = d⁻¹ • (u t - v - d • w) := by
    rw [smul_sub _ (u t - v), smul_smul, inv_mul_cancel₀ hd', one_smul]
  rw [hExp, norm_smul, Real.norm_eq_abs, abs_inv]
  have hAbs : 0 < |d| := abs_pos.mpr hd'
  calc
    _ ≤ |d|⁻¹ * ((2 * ε / 3) * |d|) := mul_le_mul_of_nonneg_left hSec (by positivity)
    _ = 2 * ε / 3 := by field_simp
    _ < ε := by linarith


/-- The limiting evolution solves the time-dependent equation in the strong
sense on the second graph. Its derivative uses the first maximal graph of
the reached column. The same two-date family works in both orientations. -/
theorem exists_movingSpectralSolution {E : Spectrum H} (hE : E.nonnegative)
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
    ∃ U : ℝ → ℝ → Unitary H H,
      (∀ r v, U r r v = v) ∧
      (∀ r s t v, U s t (U r s v) = U r t v) ∧
      ∀ r t M, 0 ≤ M → (∀ s ∈ uIcc r t, ‖Q₂ s‖ ≤ M) →
        ∀ v z, Graph (E.power 2) v z → ∃ w,
          Graph (E.power 2) (U r t v) w ∧ ‖w‖ ≤ Real.exp (M * |t-r|) * ‖z‖ ∧
          Graph (E.power 1) (U r t v) (Removal.graphInverse E 1 w) ∧
          HasDerivAt (fun s => U r s v) (T t (Removal.graphInverse E 1 w)) t := by
  obtain ⟨U,hLim,hAt,hComp,hGraph⟩ := exists_movingSpectralEvolution hE T Q₁ Q₂ hT hSkew hQ₁ hQ₂ hLocal
  refine ⟨U,hAt,hComp,?_⟩
  intro r t M hM hBound v z hz
  obtain ⟨w,hw,hwB⟩ := hGraph r t M hM hBound v z hz
  refine ⟨w,hw,hwB,?_,?_⟩
  · have he := (Removal.graphInverse_iff hE 2 _ _).mp hw
    have h := Removal.graphInverse_add hE 1 1 w
    have h₁ := (Removal.graphInverse_iff hE 1 (U r t v) (Removal.graphInverse E 1 w)).mpr (he.trans h)
    simpa only [Nat.cast_one] using h₁
  · have hd := movingSpectral_initial_derivative hE hT hSkew hQ₁ hQ₂ hLocal
      t hw (fun s => U t s (U r t v)) (fun s => hLim t s (U r t v))
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (hComp r t s v).symm)

/-- One signed strong solution propagates all maximal integer graphs with
their own commutator bounds. The sign and order of the two dates are
unchanged throughout the graph estimates. -/
theorem exists_movingSpectralSolution_all {E : Spectrum H} (hE : E.nonnegative)
    (T : ℝ → Op H) (Q : ℕ → ℝ → Op H)
    (hT : ∀ v, Continuous (fun t => T t v))
    (hSkew : ∀ t, (T t).adjoint * Removal.graphInverse E 1 =
      -(Removal.graphInverse E 1 * T t))
    (hQ : ∀ m t, T t * Removal.graphInverse E m - Removal.graphInverse E m * T t =
      Removal.graphInverse E m * (Q m t * Removal.graphInverse E 1))
    (hLocal : ∀ r t : ℝ, ∃ C : ℝ≥0, ∀ s ∈ uIcc r t,
      ‖T s‖ ≤ C ∧ ‖Q 1 s‖ ≤ C ∧ ‖Q 2 s‖ ≤ C) :
    ∃ U : ℝ → ℝ → Unitary H H,
      (∀ r v, U r r v = v) ∧
      (∀ r s t v, U s t (U r s v) = U r t v) ∧
      (∀ (m : ℕ) r t M, 0 ≤ M → (∀ s ∈ uIcc r t, ‖Q m s‖ ≤ M) →
        ∀ v z, Graph (E.power m) v z → E.graphBound m (U r t v) (Real.exp (M * |t-r|) * ‖z‖)) ∧
      ∀ r t v z, Graph (E.power 2) v z → ∃ y,
        Graph (E.power 1) (U r t v) y ∧ HasDerivAt (fun s => U r s v) (T t y) t := by
  obtain ⟨U, hLim, hId, hComp, hGraph⟩ := exists_movingSpectralEvolution_all hE T Q hT hSkew hQ hLocal
  refine ⟨U, hId, hComp, hGraph, fun r t v z hz => ?_⟩
  obtain ⟨M, hM⟩ := hLocal r t
  obtain ⟨w, hw, _⟩ := hGraph 2 r t M M.coe_nonneg (fun s hs => (hM s hs).2.2) v z hz
  have he := (Removal.graphInverse_iff hE 2 _ _).mp hw
  have h := Removal.graphInverse_add hE 1 1 w
  refine ⟨Removal.graphInverse E 1 w, ?_, ?_⟩
  · exact_mod_cast (Removal.graphInverse_iff hE 1 _ _).mpr (he.trans h)
  · have hd := movingSpectral_initial_derivative hE hT hSkew (hQ 1) (hQ 2) hLocal
      t hw (fun s => U t s (U r t v)) (fun s => hLim t s (U r t v))
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (hComp r t s v).symm)

end QG.Scalar.Fields
