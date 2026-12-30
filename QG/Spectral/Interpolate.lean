import QG.Spectral.Cuts
import QG.Spectral.Continuous
import QG.Recognition.Energy

/-! Interpolation of bounded maps between maximal spectral power domains. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Spectral
open ScalarModel Recognition Set
open Complex.HadamardThreeLines

private def absPower (r : ℝ) (t : ℝ) : ℂ := ((1 + |t|) ^ r : ℝ)

private theorem absPower_measurable (r : ℝ) : Measurable (absPower r) := by
  unfold absPower
  apply Complex.continuous_ofReal.measurable.comp
  exact ((continuous_const.add continuous_abs).rpow_const
    (fun t => Or.inl (ne_of_gt (by positivity : 0 < 1 + |t|)))).measurable

private theorem power_graph_absPower {H : Hilbert} (S : Spectrum H) (hS : S.nonnegative)
    {r : ℝ} (hr : 0 ≤ r) (x y : H.E) :
    Graph (S.power r) x y ↔ Graph (S.mult (absPower r)) x y := by
  apply graphCongr S
  · exact Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_rpow_const hr).comp (continuous_const.add continuous_id)).measurable
  · exact absPower_measurable r
  · filter_upwards [positiveAE hS x] with t ht
    simp [absPower, abs_of_nonneg ht]

private def logCap (n : ℕ) (r t : ℝ) : ℝ := r * Real.log (1 + min |t| (n : ℝ))

private theorem logCap_continuous (n : ℕ) (r : ℝ) : Continuous (logCap n r) := by
  unfold logCap
  exact continuous_const.mul ((continuous_const.add (continuous_abs.min continuous_const)).log
    (fun t => ne_of_gt (by positivity : 0 < 1 + min |t| (n : ℝ))))

private def compactLogCap (n : ℕ) (r : ℝ) : C(OnePoint ℝ, ℂ) :=
  OnePoint.continuousMapMk ⟨fun t => (logCap n r t : ℂ),
    Complex.continuous_ofReal.comp (logCap_continuous n r)⟩
    (r * Real.log (1 + (n : ℝ)) : ℝ) (by
      rw [coclosedCompact_eq_cocompact]
      apply tendsto_const_nhds.congr'
      filter_upwards [(isCompact_Icc (a := -(n : ℝ)) (b := (n : ℝ))).compl_mem_cocompact] with t ht
      have he : (n : ℝ) ≤ |t| := by
        by_contra! h
        exact ht ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
      simp [logCap, min_eq_right he])

private def capExp (n : ℕ) (r : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (z * (logCap n r t : ℂ))

private theorem capExp_continuous (n : ℕ) (r : ℝ) (z : ℂ) : Continuous (capExp n r z) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (logCap_continuous n r)))

private theorem norm_capExp (n : ℕ) (r : ℝ) (z : ℂ) (t : ℝ) :
    ‖capExp n r z t‖ = Real.exp (z.re * logCap n r t) := by
  rw [capExp, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re]

private theorem logCap_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : 0 ≤ logCap n r t :=
  mul_nonneg hr (Real.log_nonneg (le_add_of_nonneg_right (le_min (abs_nonneg t) (Nat.cast_nonneg n))))

private theorem abs_logCap_le (n : ℕ) (r t : ℝ) :
    |logCap n r t| ≤ |r| * Real.log (1 + (n : ℝ)) := by
  rw [logCap, abs_mul, abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (le_min (abs_nonneg t) (Nat.cast_nonneg n))))]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (add_le_add le_rfl (min_le_right _ _))) (abs_nonneg _)

private theorem capExp_bb (n : ℕ) (r : ℝ) (z : ℂ) : IsBoundedBorel (capExp n r z) := by
  refine ⟨(capExp_continuous n r z).measurable, Real.exp (|z.re| * (|r| * Real.log (1 + (n : ℝ)))),
    fun t => ?_⟩
  rw [norm_capExp, Real.exp_le_exp]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_logCap_le n r t) (abs_nonneg _))

private def expOperator {H : Hilbert} (S : Spectrum H) (n : ℕ) (r : ℝ) (z : ℂ) : Op H :=
  NormedSpace.exp (z • compactCalculusMap S (compactLogCap n r))

private theorem expOperator_eq {H : Hilbert} (S : Spectrum H) (n : ℕ) (r : ℝ) (z : ℂ) :
    expOperator S n r z = S.bounded (capExp n r z) := by
  rw [expOperator, ← map_smul (compactCalculusMap S), ← NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ)
    (compactCalculusMap S) (compactCalculusMap_lipschitz S).continuous _
    ((NormedSpace.expSeries_radius_eq_top ℂ C(OnePoint ℝ, ℂ)).symm ▸ edist_lt_top _ _), compactCalculusMap_apply]
  congr 1
  ext t
  change NormedSpace.exp (z • compactLogCap n r) (OnePoint.some t) = capExp n r z t
  rw [show NormedSpace.exp (z • compactLogCap n r) (OnePoint.some t) =
    NormedSpace.exp ((z • compactLogCap n r) (OnePoint.some t)) from
      NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (ContinuousMap.evalAlgHom ℂ ℂ (OnePoint.some t))
        (continuous_eval_const (OnePoint.some t)) _
        ((NormedSpace.expSeries_radius_eq_top ℂ C(OnePoint ℝ, ℂ)).symm ▸ edist_lt_top _ _)]
  rw [← Complex.exp_eq_exp_ℂ]
  rfl

private theorem expOperator_differentiable {H : Hilbert} (S : Spectrum H) (n : ℕ) (r : ℝ) :
    Differentiable ℂ (expOperator S n r) := by
  apply Differentiable.comp (f := fun z : ℂ => z • compactCalculusMap S (compactLogCap n r))
  · exact fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt
  · exact differentiable_id.smul_const _

private abbrev spectralBand (n : ℕ) := band freq n

private theorem spectralBand_mem_iff (n : ℕ) (t : ℝ) :
    t ∈ spectralBand n ↔ |t| ≤ (n : ℝ) := by
  simp [band, freq, Complex.norm_real, Real.norm_eq_abs]

private def bandExp (n : ℕ) (r : ℝ) (z : ℂ) : ℝ → ℂ :=
  capExp n r z * ind (spectralBand n)

private theorem bandExp_bb (n : ℕ) (r : ℝ) (z : ℂ) : IsBoundedBorel (bandExp n r z) :=
  bbMul (capExp_bb n r z) (indBB (bandMeas freqMeas n))

private theorem bandExp_bound {n : ℕ} {r : ℝ} {z : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t, ‖capExp n r z t‖ ≤ C) (t : ℝ) : ‖bandExp n r z t‖ ≤ C := by
  by_cases ht : t ∈ spectralBand n
  · simpa [bandExp, ind, ht] using h t
  · simp [bandExp, ind, ht, hC]

private theorem bandExp_eval {H : Hilbert} (S : Spectrum H) (n : ℕ) (r : ℝ) (z : ℂ) (v : H.E) :
    S.bounded (bandExp n r z) v = expOperator S n r z (S.P (spectralBand n) v) := by
  rw [expOperator_eq, ← boundedInd S (bandMeas freqMeas n),
    boundedMul S (capExp_bb n r z) (indBB (bandMeas freqMeas n))]
  rfl

private theorem bandExp_differentiable {H : Hilbert} (S : Spectrum H) (n : ℕ) (r : ℝ) (v : H.E) :
    Differentiable ℂ (fun z => S.bounded (bandExp n r z) v) := by
  simp_rw [bandExp_eval]
  exact (expOperator_differentiable S n r).clm_apply (differentiable_const _)

private theorem bandExp_le_neg {H : Hilbert} (S : Spectrum H) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {z : ℂ} (hz : z.re ≤ 0) (v : H.E) : ‖S.bounded (bandExp n r z) v‖ ≤ ‖v‖ := by
  have hb : ∀ t, ‖capExp n r z t‖ ≤ 1 := by
    intro t
    rw [norm_capExp, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hz (logCap_nonneg n hr t)
  simpa only [one_mul] using
    (S.bounded (bandExp n r z)).le_of_opNorm_le
      (boundedNorm S (bandExp_bb n r z) zero_le_one (bandExp_bound zero_le_one hb)) v

private theorem bandExp_le_one {H : Hilbert} (S : Spectrum H) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {z : ℂ} (hz : z.re ≤ 1) (v : H.E) :
    ‖S.bounded (bandExp n r z) v‖ ≤ Real.exp (r * Real.log (1 + (n : ℝ))) * ‖v‖ := by
  have hb (t : ℝ) : ‖capExp n r z t‖ ≤ Real.exp (r * Real.log (1 + (n : ℝ))) := by
    rw [norm_capExp, Real.exp_le_exp]
    refine (mul_le_of_le_one_left (logCap_nonneg n hr t) hz).trans ?_
    simpa only [abs_of_nonneg (logCap_nonneg n hr t), abs_of_nonneg hr] using abs_logCap_le n r t
  exact (S.bounded (bandExp n r z)).le_of_opNorm_le
    (boundedNorm S (bandExp_bb n r z) (Real.exp_nonneg _) (bandExp_bound (Real.exp_nonneg _) hb)) v

private theorem bandExp_zero (n : ℕ) (r : ℝ) : bandExp n r 0 = ind (spectralBand n) := by
  ext t
  simp [bandExp, capExp]

private theorem capExp_ofReal_of_mem {n : ℕ} {t : ℝ} (ht : t ∈ spectralBand n) (r θ : ℝ) :
    capExp n r (θ : ℂ) t = absPower (r * θ) t := by
  rw [capExp, logCap, min_eq_left ((spectralBand_mem_iff n t).mp ht), absPower,
    Real.rpow_def_of_pos (by positivity : 0 < 1 + |t|), Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  congr 1
  ring

private theorem power_mul_bandExp (n : ℕ) (r θ : ℝ) (z : ℂ) :
    absPower (r * θ) * bandExp n r z = bandExp n r (z + (θ : ℂ)) := by
  ext t
  by_cases ht : t ∈ spectralBand n
  · simp only [bandExp, Pi.mul_apply, ind, indicator_of_mem ht, Pi.one_apply, mul_one,
      ← capExp_ofReal_of_mem ht r θ, capExp, add_mul, Complex.exp_add]
    exact mul_comm _ _
  · simp [bandExp, ind, ht]

private theorem graph_bandExp {H : Hilbert} (S : Spectrum H) (n : ℕ) (r θ : ℝ) (z : ℂ)
    (v : H.E) : Graph (S.mult (absPower (r * θ))) (S.bounded (bandExp n r z) v)
      (S.bounded (bandExp n r (z + (θ : ℂ))) v) := by
  have hb : IsBoundedBorel (absPower (r * θ) * bandExp n r z) := by
    rw [power_mul_bandExp]
    exact bandExp_bb _ _ _
  simpa only [power_mul_bandExp] using
    multOnBounded S (absPower_measurable (r * θ)) (bandExp_bb n r z) hb v

private theorem bandExp_on_graph {H : Hilbert} (S : Spectrum H) (n : ℕ) (r θ : ℝ) (z : ℂ)
    {x y : H.E} (h : Graph (S.mult (absPower (r * θ))) x y) :
    S.bounded (bandExp n r z) y = S.bounded (bandExp n r (z + (θ : ℂ))) x := by
  have h' := boundedAfterGraph (absPower_measurable (r * θ)) (bandExp_bb n r z) h
  rw [mul_comm, power_mul_bandExp] at h'
  exact graphUnique h' (graphBounded S (bandExp_bb _ _ _) x)


private theorem boundedBandInterpolate {H K : Hilbert} (A : Spectrum H) (B : Spectrum K)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (U : Between H K) {C : ℝ}
    (hC : 0 ≤ C) (hU : ‖U‖ ≤ C)
    (hEndpoint : ∀ x y, Graph (A.mult (absPower p)) x y →
      ∃ w, Graph (B.mult (absPower q)) (U x) w ∧ ‖w‖ ≤ C * ‖y‖)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (m n : ℕ) (v : H.E) :
    ‖B.bounded (bandExp n q (θ : ℂ)) (U (A.bounded (bandExp m p (-(θ : ℂ))) v))‖ ≤ C * ‖v‖ := by
  let F (z : ℂ) : K.E :=
    B.bounded (bandExp n q z) (U (A.bounded (bandExp m p (-z)) v))
  have hDiff : Differentiable ℂ F := by
    unfold F
    simp_rw [bandExp_eval B]
    exact (expOperator_differentiable B n q).clm_apply
      ((B.P (spectralBand n)).differentiable.comp (U.differentiable.comp
        ((bandExp_differentiable A m p v).comp (differentiable_id.neg))))
  have hIn {z : ℂ} (hz : 0 ≤ z.re) : ‖A.bounded (bandExp m p (-z)) v‖ ≤ ‖v‖ :=
    bandExp_le_neg A m hp (by simpa only [Complex.neg_re, neg_nonpos] using hz) v
  have hBound : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    refine ⟨Real.exp (q * Real.log (1 + (n : ℝ))) * (C * ‖v‖), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change z.re ∈ Icc (0 : ℝ) 1 at hz
    calc
      ‖F z‖ ≤ Real.exp (q * Real.log (1 + (n : ℝ))) * ‖U (A.bounded (bandExp m p (-z)) v)‖ :=
        bandExp_le_one B n hq hz.2 _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((U.le_of_opNorm_le hU _).trans (mul_le_mul_of_nonneg_left (hIn hz.1) hC))
        (Real.exp_nonneg _)
  have hLeft (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖F z‖ ≤ C * ‖v‖ := by
    change z.re = 0 at hz
    exact (bandExp_le_neg B n hq hz.le _).trans
      ((U.le_of_opNorm_le hU _).trans (mul_le_mul_of_nonneg_left (hIn hz.ge) hC))
  have hRight (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖F z‖ ≤ C * ‖v‖ := by
    change z.re = 1 at hz
    let x := A.bounded (bandExp m p (-z)) v
    let y := A.bounded (bandExp m p (-z + 1)) v
    have hx : Graph (A.mult (absPower p)) x y := by
      simpa only [mul_one, Complex.ofReal_one] using graph_bandExp A m p 1 (-z) v
    obtain ⟨w, hw, hwy⟩ := hEndpoint x y hx
    have he : B.bounded (bandExp n q (z - 1)) w = F z := by
      have hh : Graph (B.mult (absPower (q * 1))) (U x) w := by simpa only [mul_one] using hw
      simpa only [Complex.ofReal_one, sub_add_cancel, F, x] using
        bandExp_on_graph B n q 1 (z - 1) hh
    rw [← he]
    have hzr : (z - 1).re ≤ 0 := by simp [Complex.sub_re, hz]
    have hzr' : (-z + 1).re ≤ 0 := by simp [Complex.add_re, Complex.neg_re, hz]
    exact (bandExp_le_neg B n hq hzr w).trans
      (hwy.trans (mul_le_mul_of_nonneg_left (bandExp_le_neg A m hp hzr' v) hC))
  have hz : (θ : ℂ) ∈ verticalClosedStrip 0 1 := by
    simpa only [verticalClosedStrip, mem_preimage, Complex.ofReal_re] using hθ
  have hb := norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz hDiff.diffContOnCl hBound hLeft hRight
  rw [Complex.ofReal_re, ← Real.rpow_add_of_nonneg (mul_nonneg hC (norm_nonneg v))
    (sub_nonneg.mpr hθ.2) hθ.1, sub_add_cancel, Real.rpow_one] at hb
  exact hb

private theorem bandExp_eq_cut (n : ℕ) (r θ : ℝ) :
    bandExp n r (θ : ℂ) = (spectralBand n).indicator (absPower (r * θ)) := by
  ext t
  by_cases ht : t ∈ spectralBand n
  · simp [bandExp, ind, ht, capExp_ofReal_of_mem ht]
  · simp [bandExp, ind, ht]

private theorem graph_of_bandExp_bound {H : Hilbert} (S : Spectrum H) (r θ : ℝ) (x : H.E)
    {M : ℝ} (h : ∀ n, ‖S.bounded (bandExp n r (θ : ℂ)) x‖ ≤ M) :
    ∃ y, Graph (S.mult (absPower (r * θ))) x y ∧ ‖y‖ ≤ M := by
  apply graphOfCutBound (l := atTop) (absPower_measurable _)
    (fun n => (bandExp_bb n r (θ : ℂ)).1)
  · apply ae_of_all
    intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [bandMem freq t] with n hn
    rw [bandExp_eq_cut, indicator_of_mem hn]
  exact Frequently.of_forall fun n => ⟨_, graphBounded S (bandExp_bb _ _ _) x, h n⟩

/-- The endpoint graph bound on two nonnegative spectra interpolates with the same
operator bound at every intermediate order. -/
theorem powerGraphBoundInterpolate {H K : Hilbert} (A : Spectrum H) (B : Spectrum K)
    (hA : A.nonnegative) (hB : B.nonnegative) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (U : Between H K) {C : ℝ}
    (hC : 0 ≤ C) (hU : ‖U‖ ≤ C)
    (hEndpoint : ∀ x y, Graph (A.power p) x y → B.graphBound q (U x) (C * ‖y‖))
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (x y : H.E)
    (h : Graph (A.power (p * θ)) x y) :
    B.graphBound (q * θ) (U x) (C * ‖y‖) := by
  have hθ₀ : 0 ≤ θ := hθ.1
  have hx := (power_graph_absPower A hA (mul_nonneg hp hθ₀) x y).mp h
  have hEnd x y (hx : Graph (A.mult (absPower p)) x y) :
      ∃ w, Graph (B.mult (absPower q)) (U x) w ∧ ‖w‖ ≤ C * ‖y‖ := by
    obtain ⟨w, hw, hn⟩ := hEndpoint x y ((power_graph_absPower A hA hp x y).mpr hx)
    exact ⟨w, (power_graph_absPower B hB hq (U x) w).mp hw, hn⟩
  have hcut (n : ℕ) : ‖B.bounded (bandExp n q (θ : ℂ)) (U x)‖ ≤ C * ‖y‖ := by
    have ht := (((B.bounded (bandExp n q (θ : ℂ))).continuous.tendsto _).comp
      ((U.continuous.tendsto _).comp (bandLimit A freqMeas x))).norm
    apply le_of_tendsto' ht
    intro m
    have he := bandExp_on_graph A m p θ (-(θ : ℂ)) hx
    rw [neg_add_cancel, bandExp_zero, boundedInd A (bandMeas freqMeas m)] at he
    simp only [Function.comp_apply]
    rw [← he]
    exact boundedBandInterpolate A B hp hq U hC hU hEnd hθ m n y
  obtain ⟨w, hw, hn⟩ := graph_of_bandExp_bound B q θ (U x) hcut
  exact ⟨w, (power_graph_absPower B hB (mul_nonneg hq hθ₀) (U x) w).mpr hw, hn⟩

end QG.Spectral
