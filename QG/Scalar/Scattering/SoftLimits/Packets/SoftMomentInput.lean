import QG.Scalar.Scattering.Radial.RadialProductFree
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceProfile
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestCoarea
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryLabels
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPhase

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical.LogMass
open private restShellAt_unitRestPairShape from QG.Scalar.Scattering.Collision.Occupation.MarkedRestCoarea
open private norm_componentTransport_le_one from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
open private measurable_occupationScreenTransport from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationTransportSpin
open private softSliceBracket_factor softSliceBracket_profile_apply from QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceBracket
open private slide slide_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryLabels

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private abbrev momentInput_base := (volume : Measure Space3).prod (volume : Measure ℝ)
private abbrev momentInput_ν :=
  ((volume : Measure Space3).prod phaseTwo).prod (volume : Measure ℝ)

private theorem momentInput_chart (ϑ : Cutoff) (z : Space3 × ℝ) (θ : Angle) :
    shellAt (boostedRestPair (1, 0) θ) (massAt ϑ z.2) (momentumAt ϑ z.1 z.2) =
      boostedRestPair (momentumAt ϑ z.1 z.2) θ := by
  rw [← invariantMass_momentumAt ϑ z.1 z.2]
  exact restShellAt_unitRestPairShape _ θ

private theorem momentInput_boosted_leg {P : Four} (hP : P ∈ futureCone)
    (θ : Angle) (l : Fin 2) : boostedRestPair P θ l ≠ 0 := by
  have hθ : ‖θ.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  have hθ₀ : θ.val ≠ 0 := by intro hz; simp [hz] at hθ
  apply momentum_ne_zero (pairBoost P hP)
  have hm := invariantMass_pos_of_future P hP
  fin_cases l <;> apply smul_ne_zero _ hθ₀ <;> linarith

private def momentInput_spin (P : Four) (i' i : Spins 2) (θ : Angle) : ℂ :=
  ∏ l, componentTransport (rest P) (boostedRestPair P θ l) (i' l) (i l)

private theorem momentInput_spin_meas {P : Four} (hP : P ∈ futureCone) (i' i : Spins 2) :
    Measurable (momentInput_spin P i' i) := by
  have hq : Measurable (boostedRestPair P) := measurable_boostedRestPair.of_uncurry_left
  unfold momentInput_spin
  apply Finset.measurable_prod
  intro l _
  let L := inverseBoost (pairBoost P hP)
  change Measurable (fun θ : Angle => componentTransport L.L (boostedRestPair P θ l) (i' l) (i l))
  rcases hi' : i' l with ⟨a, b⟩ | x <;> rcases hi : i l with ⟨d, e⟩ | y <;>
    simp only [componentTransport, measurable_const]
  exact Complex.continuous_ofReal.measurable.comp
    (((measurable_occupationScreenTransport L a d).mul (measurable_occupationScreenTransport L b e)).comp
      ((measurable_pi_apply l).comp hq))

private theorem momentInput_spin_le {P : Four} (hP : P ∈ futureCone) (i' i : Spins 2) (θ : Angle) :
    ‖momentInput_spin P i' i θ‖ ≤ 1 := by
  unfold momentInput_spin
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ =>
    norm_componentTransport_le_one (inverseBoost (pairBoost P hP))
      (momentInput_boosted_leg hP θ l) (i' l) (i l)

theorem softMoment_input {c : Constants} {U V : Set (Shell 2)} (h : Hard U V)
    {F : Set (Sector 2)} (hF : SmoothPackets c F U) {u : ℕ → Sector 2} (hu : ∀ n, u n ∈ F)
    {a t : ℕ → ℝ} (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (cocompact ℝ))
    (k : Shell 1) (j : Spins 1) (hk : k 0 ≠ 0) (ϑ : Cutoff) (i : Spins 2)
    {f : ℕ → RadialProductL2 ((volume : Measure Space3).prod phaseTwo)}
    (he : ∀ n, ∀ᵐ z ∂(((volume : Measure Space3).prod phaseTwo).prod (volume : Measure ℝ)),
      f n z = restWave ϑ z.1.1 (boostedRestPair (1, 0) z.1.2)
        (softSliceIdeal c (a n) (t n) (u n) k j) z.2 i) :
    (∃ M : ℝ, ∀ n, ‖f n‖ ≤ M) ∧
    ∀ g : Angle → ℂ, Measurable g → (∃ C : ℝ, ∀ θ, ‖g θ‖ ≤ C) →
      Tendsto (fun n =>
        ∫ z, ‖∫ θ, g θ * f n ((z.1, θ), z.2) ∂phaseTwo‖ ^ 2
          ∂((volume : Measure Space3).prod (volume : Measure ℝ))) atTop (𝓝 0) := by
  let A (n : ℕ) := softSliceIdeal c (a n) (t n) (u n) k j
  let Q := permutedShellSet U
  let P (z : Space3 × ℝ) := momentumAt ϑ z.1 z.2
  let q (z : Space3 × ℝ) (θ : Angle) := boostedRestPair (P z) θ
  let d (z : Space3 × ℝ) := halfDensity 2 (massAt ϑ z.2) (P z).1
  let S (n : ℕ) (z : Space3 × ℝ) (θ : Angle) :=
    (d z : ℂ) * ∑ i' : Spins 2, momentInput_spin (P z) i' i θ * A n (q z θ) i'
  have hP z : P z ∈ futureCone := momentumAt_future ϑ z.1 z.2
  have htotal z θ : total (q z θ) = P z := total_boostedRestPair _ (hP z) θ
  obtain ⟨hQ, _, δ, hδ, hlegs, _, _⟩ := hard_permutedShellSet h
  have hct : Continuous (total : Shell 2 → Four) := by unfold total nullVec; fun_prop
  let coord (p : Shell 2) := ((total p).2, logCoordinate ϑ (total p))
  let K := coord '' Q
  have hcMass : Continuous (fun p : Shell 2 => invariantMass (total p)) := by
    unfold invariantMass minkowski
    exact Real.continuous_sqrt.comp (by fun_prop)
  have hK : IsCompact K := by
    apply hQ.image_of_continuousOn
    refine hct.snd.continuousOn.prodMk ?_
    apply (hcMass.div_const _).continuousOn.log
    intro p hp
    exact (div_pos (hδ.trans_le (hlegs p hp).2) ϑ.massUnit_pos).ne'
  have hmem z θ (hz : q z θ ∈ Q) : z ∈ K := by
    refine ⟨q z θ, hz, ?_⟩
    change ((total (q z θ)).2, logCoordinate ϑ (total (q z θ))) = z
    rw [htotal, logCoordinate_momentumAt]
    rfl
  have hA₀ n p (hp : p ∉ Q) (b : Spins 2) : A n p b = 0 :=
    (softSlice_ideal h.1 Subset.rfl hF (hu n) (a n) (t n) k j hk).2.1 p hp b
  obtain ⟨M, hM, hMa⟩ := softAngularInput_smooth h.1 hF
  obtain ⟨L, hL⟩ := hQ.bddAbove_image hct.fst.continuousOn
  let C := ‖((-c.vertex / (2 * ‖k 0‖) : ℝ) : ℂ)‖ * (8 * max L 0) * M
  have hC : 0 ≤ C := by positivity
  have hA n p b : ‖A n p b‖ ≤ C := by
    by_cases hp : p ∈ Q
    · have hE : (total p).1 ≤ max L 0 := (hL (mem_image_of_mem _ hp)).trans (le_max_left _ _)
      have htr s := (norm_softTrace_le c (a n) s p hk (j 0)).trans
        (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 4))
      have htr' : ‖softTrace c (a n) none p (k 0) (j 0) -
          softTrace c (a n) (some (t n)) p (k 0) (j 0)‖ ≤ 8 * max L 0 := by
        have hsum := (norm_sub_le _ _).trans (add_le_add (htr none) (htr (some (t n))))
        linarith only [hsum]
      change ‖softSlice (softShiftProfile c (a n) (t n) (symmetrize (u n))) k j p b‖ ≤ C
      rw [softSliceBracket_profile_apply, softSliceBracket_factor, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left htr' (norm_nonneg _))
        ((hMa _ (hu n)).2.1 p b) (norm_nonneg _) (by positivity)
    · rw [hA₀ n p hp b, norm_zero]
      exact hC
  have hAm n (b : Spins 2) : Measurable (fun p => A n p b) := by
    have hjoin : Measurable (fun p : Shell 2 => Fin.append p k) :=
      (fin_append_volume_preserving (V := Space3) 2 1).measurable.comp
        (measurable_prodMk_right (y := k))
    exact ((softShift_measurable c 0 0 (a n) (t n) (hMa _ (hu n)).1
      (Fin.append b j)).2).comp hjoin
  have hc_d : Continuous d := by
    have hm : Continuous (fun z : Space3 × ℝ => massAt ϑ z.2) := by unfold massAt; fun_prop
    have hE : Continuous (fun z : Space3 × ℝ => (P z).1) := by
      change Continuous (fun z : Space3 × ℝ => Real.sqrt (‖z.1‖ ^ 2 + massAt ϑ z.2 ^ 2))
      exact (continuous_fst.norm.pow 2 |>.add (hm.pow 2)).sqrt
    change Continuous (fun z : Space3 × ℝ => halfDensity 2 (massAt ϑ z.2) (P z).1)
    unfold halfDensity
    exact (hm.pow _).mul (((hm.pow _).div (continuous_const.mul hE) fun z =>
      mul_ne_zero (by positivity) ((norm_nonneg z.1).trans_lt (hP z)).ne').sqrt)
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc_d.norm.continuousOn
  let D := max B 0 * (Fintype.card (Spins 2) * C)
  have hD : 0 ≤ D := by positivity
  have hS₀ n z (hz : z ∉ K) θ : S n z θ = 0 := by
    have hn : q z θ ∉ Q := fun hq => hz (hmem z θ hq)
    simp only [S, hA₀ n _ hn, mul_zero, Finset.sum_const_zero]
  have hS n z θ : ‖S n z θ‖ ≤ K.indicator (fun _ => D) z := by
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      have hb : ‖d z‖ ≤ max B 0 := (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)
      have hs : ‖∑ i' : Spins 2, momentInput_spin (P z) i' i θ * A n (q z θ) i'‖ ≤
          Fintype.card (Spins 2) * C := by
        calc
          _ ≤ ∑ i' : Spins 2, ‖momentInput_spin (P z) i' i θ * A n (q z θ) i'‖ := norm_sum_le _ _
          _ ≤ ∑ _ : Spins 2, C := Finset.sum_le_sum fun i' _ => by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (momentInput_spin_le (hP z) i' i θ)).trans
              (hA n (q z θ) i')
          _ = _ := by simp [nsmul_eq_mul]
      simpa only [S, norm_mul, Complex.norm_real] using mul_le_mul hb hs (norm_nonneg _) (le_max_right _ _)
    · rw [indicator_of_notMem hz, hS₀ n z hz θ, norm_zero]
  have he' n : ∀ᵐ x ∂momentInput_ν, f n x = S n (x.1.1, x.2) x.1.2 := by
    filter_upwards [he n] with x hx
    rw [hx, restWave, momentInput_chart ϑ (x.1.1, x.2)]
    rfl
  have hpres := slide_preserving (volume : Measure Space3) phaseTwo (volume : Measure ℝ)
  have he'' n : ∀ᵐ z ∂momentInput_base, ∀ᵐ θ ∂phaseTwo,
      f n ((z.1, θ), z.2) = S n z θ :=
    Measure.ae_ae_of_ae_prod ((hpres.symm (slide Space3 Angle ℝ)).quasiMeasurePreserving.ae (he' n))
  refine ⟨?_, ?_⟩
  · let J := K.indicator (fun _ => D ^ 2)
    have hJ : Integrable J momentInput_base :=
      (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
    have hJ' : Integrable (fun x : (Space3 × Angle) × ℝ => J (x.1.1, x.2)) momentInput_ν :=
      hpres.integrable_comp_of_integrable (hJ.comp_fst phaseTwo)
    let Z := ∫ x, J (x.1.1, x.2) ∂momentInput_ν
    refine ⟨Real.sqrt Z, fun n => ?_⟩
    have hZ : 0 ≤ Z := integral_nonneg fun x => by
      exact indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hsq : ‖f n‖ ^ 2 ≤ Z := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) (f n) (f n))]
      simp_rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
      apply integral_mono_ae ((Lp.memLp (f n)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) hJ'
      filter_upwards [he' n] with x hx
      have hb := hS n (x.1.1, x.2) x.1.2
      rw [hx]
      by_cases hm' : (x.1.1, x.2) ∈ K
      · rw [indicator_of_mem hm'] at hb
        rw [show J (x.1.1, x.2) = D ^ 2 from indicator_of_mem hm' _]
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2
      · rw [hS₀ n (x.1.1, x.2) hm' x.1.2, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact indicator_nonneg (fun _ _ => sq_nonneg _) _
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans_eq (Real.sq_sqrt hZ).symm)
  intro g hg hgb
  obtain ⟨G₀, hG₀⟩ := hgb
  let G := max G₀ 0
  have hG : 0 ≤ G := le_max_right _ _
  have hgb' θ : ‖g θ‖ ≤ G := (hG₀ θ).trans (le_max_left _ _)
  let m := phaseTwo.real univ
  let H (n : ℕ) (z : Space3 × ℝ) := ∫ θ, g θ * f n ((z.1, θ), z.2) ∂phaseTwo
  have hH n : StronglyMeasurable (H n) := by
    apply StronglyMeasurable.integral_prod_right
    exact ((hg.comp measurable_snd).mul ((Lp.stronglyMeasurable (f n)).measurable.comp
      (slide Space3 Angle ℝ).symm.measurable)).stronglyMeasurable
  have hpoint (z : Space3 × ℝ) :
      Tendsto (fun n => ∫ θ, g θ * S n z θ ∂phaseTwo) atTop (𝓝 0) := by
    let w (b : Spins 2) (θ : Angle) := g θ * momentInput_spin (P z) b i θ
    have hwm b : Measurable (w b) := hg.mul (momentInput_spin_meas (hP z) b i)
    have hwb b θ : ‖w b θ‖ ≤ G := by
      dsimp only [w]
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (momentInput_spin_le (hP z) b i θ)).trans (hgb' θ)
    let θ₀ : Angle := ⟨axis 0, by simp [axis]⟩
    let l : Shell 3 := Fin.append (q z θ₀) k
    have hFirst : firstTwo l = q z θ₀ := by funext b; fin_cases b <;> rfl
    have hLast : l 2 = k 0 := rfl
    have hTotal : total (firstTwo l) = P z := hFirst ▸ htotal z θ₀
    have hs (b : Spins 2) :
        Tendsto (fun n => ∫ θ, w b θ * A n (q z θ) b ∂phaseTwo) atTop (𝓝 0) := by
      have hh := softAngularMoment_decay h.1 hF hu ht (hwm b) hG (hwb b) l
        (hTotal.symm ▸ hP z) (hLast.symm ▸ hk) (Fin.append b j)
      apply hh.congr
      intro n
      unfold softAngularMoment
      rw [hTotal, hLast]
      rfl
    have hi n (b : Spins 2) : Integrable (fun θ => w b θ * A n (q z θ) b) phaseTwo := by
      have hq : Measurable (q z) := by
        change Measurable (boostedRestPair (P z))
        exact measurable_boostedRestPair.of_uncurry_left
      refine Integrable.of_bound ((hwm b).mul ((hAm n b).comp hq)).aestronglyMeasurable
        (G * C) (ae_of_all _ fun θ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hwb b θ) (hA n _ b) (norm_nonneg _) hG
    have ht' := (tendsto_finsetSum Finset.univ (fun b _ => hs b)).const_mul (d z : ℂ)
    simp only [Finset.sum_const_zero, mul_zero] at ht'
    apply ht'.congr
    intro n
    rw [← integral_finsetSum Finset.univ (fun b _ => hi n b), ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by
      dsimp only [S, w]
      simp only [Finset.mul_sum, mul_assoc, mul_left_comm (g θ) (d z : ℂ)]
  let J := K.indicator (fun _ => (G * D * m) ^ 2)
  have hJ : Integrable J momentInput_base :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hbound n : ∀ᵐ z ∂momentInput_base, ‖‖H n z‖ ^ 2‖ ≤ J z := by
    filter_upwards [he'' n] with z hz
    have hEq : H n z = ∫ θ, g θ * S n z θ ∂phaseTwo :=
      integral_congr_ae (hz.mono fun θ hθ => congrArg (g θ * ·) hθ)
    rw [Real.norm_of_nonneg (sq_nonneg _), hEq]
    by_cases hKz : z ∈ K
    · rw [show J z = (G * D * m) ^ 2 from indicator_of_mem hKz _]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun θ => by
        rw [norm_mul]
        exact mul_le_mul (hgb' θ) ((hS n z θ).trans_eq (indicator_of_mem hKz _))
          (norm_nonneg _) hG)
    · simp only [hS₀ n z hKz, mul_zero, integral_zero, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hlim : ∀ᵐ z ∂momentInput_base, Tendsto (fun n => ‖H n z‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr he''] with z hz
    have hC := (hpoint z).congr (fun n => integral_congr_ae
      ((hz n).mono fun θ hθ => congrArg (g θ * ·) hθ.symm))
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hC.norm.pow 2
  change Tendsto (fun n => ∫ z, ‖H n z‖ ^ 2 ∂momentInput_base) atTop (𝓝 0)
  simpa only [Pi.pow_apply, integral_zero] using tendsto_integral_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) J (fun n => ((hH n).norm.pow 2).aestronglyMeasurable) hJ hbound hlim

end QG.Scalar.Scattering
