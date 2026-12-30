import QG.Scalar.Geometry.Radial.Mesh.RadialStageTube

/-! Scalar L² placement for the compressed translated orbit of a native stage. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000

variable {s : Schedule} {j : ℕ}

private theorem amplitude_translated {z : Amp} (hz : Amplitude z) (a : Space3) :
    Amplitude (DS.translate a z) := by
  refine ⟨fun c => ?_, ?_⟩
  · have hc : Continuous (fun k : Space3 => cis (-⟪k,a⟫_ℝ)) := by unfold cis; fun_prop
    refine (hz.1 c).congr_norm (hc.aestronglyMeasurable.mul (hz.1 c).aestronglyMeasurable) ?_
    exact .of_forall fun k => by
      simp only [DS.translate, Pi.smul_apply, smul_eq_mul, norm_mul,
        show ∀ t : ℝ, ‖cis t‖ = 1 from Complex.norm_exp_I_mul_ofReal, one_mul]
  · filter_upwards [hz.2] with k hk
    exact screen_smul _ hk

private theorem amplitude_sum {ι : Type*} (q : ι → Amp) (t : Finset ι)
    (hq : ∀ i ∈ t, Amplitude (q i)) : Amplitude (∑ i ∈ t, q i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_amplitude
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact amplitude_add (hq i (Finset.mem_insert_self ..))
      (ih fun k hk => hq k (Finset.mem_insert_of_mem hk))

theorem stage_project_amplitude (S : Stage s j) (z : Amp) : Amplitude (S.project z) := by
  unfold Stage.project meshProject
  exact amplitude_sum _ Finset.univ fun i _ => amplitude_smul _ (S.modes.valid i)

private theorem scalar_part_sub (z w : Amp) : scalar (z - w) = scalar z - scalar w := by
  funext k c
  cases c <;> simp [scalar]

private theorem project_sub (S : Stage s j) {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) :
    S.project (z - w) = S.project z - S.project w := by
  have pair_sub (i : Fin S.modes.d) : pairAmp (S.modes.b i) (z - w) =
      pairAmp (S.modes.b i) z - pairAmp (S.modes.b i) w := by
    rw [← ampLp_inner (S.modes.valid i) (amplitude_sub hz hw), ampLp_sub hz hw, inner_sub_right,
      ampLp_inner (S.modes.valid i) hz, ampLp_inner (S.modes.valid i) hw]
  simp only [Stage.project, meshProject, Matrix.mulVec, dotProduct, pair_sub, mul_sub,
    Finset.sum_sub_distrib, sub_smul]

private theorem normAmp_scalar_part_le {z : Amp} (hz : Amplitude z) :
    normAmp (scalar z) ≤ normAmp z := by
  have hsc := amplitude_scalar_part hz
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re, ← integral_re (amplitude_integrable hsc hsc),
    ← integral_re (amplitude_integrable hz hz)]
  refine Real.sqrt_le_sqrt (integral_mono (amplitude_integrable hsc hsc).re
    (amplitude_integrable hz hz).re (fun k => ?_))
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rcases c with ⟨i, l⟩ | ⟨⟩
  · change (conj (0 : ℂ) * 0).re ≤ (conj (z k (tt i l)) * z k (tt i l)).re
    rw [map_zero, zero_mul, Complex.zero_re, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · exact le_rfl

theorem normAmp_scalar_eq_lpNorm {z : Amp} (hz : Amplitude z) :
    normAmp (scalar z) = lpNorm (fun k => z k sc) 2 volume := by
  have hsc := amplitude_scalar_part hz
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (hz.1 sc).aestronglyMeasurable, ENNReal.toReal_ofNat,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re, ← integral_re (amplitude_integrable hsc hsc)]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun k => by
    change (∑ i : Component, conj (scalar z k i) * scalar z k i).re = ‖z k sc‖ ^ 2
    rw [Fintype.sum_sum_type]
    simp [scalar, sc, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]

private theorem normAmp_translate_exact (z : Amp) (a : Space3) :
    normAmp (DS.translate a z) = normAmp z := by
  unfold normAmp
  congr 2
  apply integral_congr_ae
  exact .of_forall fun k => Finset.sum_congr rfl fun i _ => by
    simp only [Complex.conj_mul', DS.translate, Pi.smul_apply, smul_eq_mul, norm_mul,
      show ∀ t : ℝ, ‖cis t‖ = 1 from Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Simultaneous physical translation preserves the scalar Lebesgue L²
distance exactly, regardless of the non-scalar components. -/
theorem scalar_L2_distance_translate {z w : Amp} (hz : Amplitude z) (hw : Amplitude w)
    (a : Space3) :
    lpNorm (fun k => DS.translate a z k sc - DS.translate a w k sc) 2 volume =
      lpNorm (fun k => z k sc - w k sc) 2 volume := by
  have he : DS.translate a z - DS.translate a w = DS.translate a (z - w) := by
    funext k c
    simp [DS.translate, mul_sub, smul_eq_mul]
  change lpNorm (fun k => (DS.translate a z - DS.translate a w) k sc) 2 volume =
    lpNorm (fun k => (z - w) k sc) 2 volume
  rw [← normAmp_scalar_eq_lpNorm (amplitude_sub (amplitude_translated hz a)
    (amplitude_translated hw a)), ← normAmp_scalar_eq_lpNorm (amplitude_sub hz hw),
    he, scalar_translate, normAmp_translate_exact]

/-- The spectral mesh contraction and scalar commutation law contract
errors in the scalar channel. -/
theorem stage_project_scalar_contract (S : Stage s j) {z w : Amp}
    (hz : Amplitude z) (hw : Amplitude w) :
    lpNorm (fun k => S.project z k sc - S.project w k sc) 2 volume ≤
      lpNorm (fun k => z k sc - w k sc) 2 volume := by
  change lpNorm (fun k => (S.project z - S.project w) k sc) 2 volume ≤
    lpNorm (fun k => (z - w) k sc) 2 volume
  rw [← normAmp_scalar_eq_lpNorm (amplitude_sub (stage_project_amplitude S z)
    (stage_project_amplitude S w)), ← normAmp_scalar_eq_lpNorm (amplitude_sub hz hw),
    ← project_sub S hz hw]
  rw [show scalar (S.project (z - w)) = scalar (S.project (scalar (z - w))) from S.projectScalar _]
  exact (normAmp_scalar_part_le (stage_project_amplitude S _)).trans
    (S.normControl _ (amplitude_scalar_part (amplitude_sub hz hw)))

private theorem scalar_L2_eq_dist {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) :
    dist (ampLp (scalar z)) (ampLp (scalar w)) =
      lpNorm (fun k => z k sc - w k sc) 2 volume := by
  rw [dist_eq_norm, ← ampLp_sub (amplitude_scalar_part hz) (amplitude_scalar_part hw),
    ← scalar_part_sub, ampLp_norm (amplitude_scalar_part (amplitude_sub hz hw))]
  exact normAmp_scalar_eq_lpNorm (amplitude_sub hz hw)

/-- Physical translations of a fixed amplitude are strongly continuous
in the amplitude Hilbert space with Fourier Lebesgue measure. -/
theorem ampLp_translate_continuous {z : Amp} (hz : Amplitude z) :
    Continuous (fun y : Space3 => ampLp (DS.translate y z)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  let F (y : Space3) := ampLp (DS.translate y z)
  let g (y : Space3) := normAmp z ^ 2 -
    2 * (pairAmp (DS.translate a z) (DS.translate y z)).re + normAmp z ^ 2
  have hgc : Continuous g :=
    (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
      (pair_translate_continuous (amplitude_translated hz a) hz)))).add continuous_const
  have he (y : Space3) : dist (F y) (F a) = Real.sqrt (g y) := by
    rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (F a - F y))]
    congr 1
    simp only [F, g, norm_sub_sq (𝕜 := ℂ),
      ampLp_inner (amplitude_translated hz a) (amplitude_translated hz y),
      ampLp_norm (amplitude_translated hz _), normAmp_translate_exact, RCLike.re_eq_complex_re]
  have hc : Continuous (fun y => dist (F y) (F a)) := hgc.sqrt.congr (fun y => (he y).symm)
  simpa only [dist_self] using (hc.continuousAt (x := a)).tendsto

private theorem scalar_translate_family_continuous {ι : Type*} [TopologicalSpace ι]
    {f : ι → Amp} (hf : ∀ t, Amplitude (f t))
    (hc : Continuous (fun t => ampLp (scalar (f t)))) :
    Continuous (fun v : ι × Space3 => ampLp (scalar (DS.translate v.2 (f v.1)))) := by
  let F (v : ι × Space3) := ampLp (scalar (DS.translate v.2 (f v.1)))
  let G (t : ι) := ampLp (scalar (f t))
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_iff_dist_tendsto_zero.mpr
  let H (y : Space3) := ampLp (scalar (DS.translate y (f v.1)))
  have hH : Continuous H := by
    simpa only [H, scalar_translate] using ampLp_translate_continuous (amplitude_scalar_part (hf v.1))
  have htG : Tendsto (fun u : ι × Space3 => dist (G u.1) (G v.1)) (𝓝 v) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ((hc.comp continuous_fst).continuousAt (x := v)).tendsto
  have htH : Tendsto (fun u : ι × Space3 => dist (H u.2) (H v.2)) (𝓝 v) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ((hH.comp continuous_snd).continuousAt (x := v)).tendsto
  refine squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) (by simpa only [add_zero] using htG.add htH)
  refine (dist_triangle (F u) (H u.2) (H v.2)).trans_eq ?_
  congr 1
  change dist (ampLp (scalar (DS.translate u.2 (f u.1)))) (ampLp (scalar (DS.translate u.2 (f v.1)))) =
    dist (ampLp (scalar (f u.1))) (ampLp (scalar (f v.1)))
  rw [scalar_L2_eq_dist (amplitude_translated (hf u.1) u.2) (amplitude_translated (hf v.1) u.2),
    scalar_L2_eq_dist (hf u.1) (hf v.1), scalar_L2_distance_translate (hf u.1) (hf v.1)]

private theorem scalar_L2_triangle {z w q : Amp} (hz : Amplitude z) (hw : Amplitude w)
    (hq : Amplitude q) :
    lpNorm (fun k => z k sc - q k sc) 2 volume ≤
      lpNorm (fun k => z k sc - w k sc) 2 volume + lpNorm (fun k => w k sc - q k sc) 2 volume := by
  rw [← scalar_L2_eq_dist hz hq, ← scalar_L2_eq_dist hz hw, ← scalar_L2_eq_dist hw hq]
  exact dist_triangle _ _ _

/-- Input perturbations cost their unshifted scalar L² size on the
projected translated orbit. The other error is just mesh approximation
on the reference translate. -/
theorem stage_project_translation_error (S : Stage s j) {z w : Amp}
    (hz : Amplitude z) (hw : Amplitude w) (y : Space3) :
    lpNorm (fun k => S.project (DS.translate y z) k sc - DS.translate y w k sc) 2 volume ≤
      lpNorm (fun k => z k sc - w k sc) 2 volume +
        lpNorm (fun k => S.project (DS.translate y w) k sc - DS.translate y w k sc) 2 volume := by
  refine (scalar_L2_triangle (stage_project_amplitude S _)
    (stage_project_amplitude S (DS.translate y w)) (amplitude_translated hw y)).trans ?_
  apply add_le_add_left
  exact (stage_project_scalar_contract S (amplitude_translated hz y)
    (amplitude_translated hw y)).trans_eq (scalar_L2_distance_translate hz hw y)

private theorem project_zero (S : Stage s j) : S.project 0 = 0 := by
  simp [Stage.project, meshProject, Matrix.mulVec, dotProduct, pairAmp]

private theorem translate_displacement_zero (z : Amp) : DS.translate 0 z = z := by
  funext k a
  simp [DS.translate, cis]

private theorem projected_probePower_sub_bound (S : Stage s j) {z w : Amp}
    (hz : Amplitude z) (hw : Amplitude w) (y : Space3) :
    let D := lpNorm (fun k => z k sc - w k sc) 2 volume
    let B := lpNorm (fun k => w k sc) 2 volume
    let C := ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume)^2
    |probePower S.probe (S.project (DS.translate y z)) -
      probePower S.probe (S.project (DS.translate y w))| ≤ D * (2 * B + D) * C := by
  intro D B C
  let u := S.project (DS.translate y z)
  let v := S.project (DS.translate y w)
  let d := lpNorm (fun k => u k sc - v k sc) 2 volume
  let b := lpNorm (fun k => v k sc) 2 volume
  have hd : d ≤ D := (stage_project_scalar_contract S (amplitude_translated hz y)
    (amplitude_translated hw y)).trans_eq (scalar_L2_distance_translate hz hw y)
  have hzero : DS.translate y (0 : Amp) = 0 := by
    funext k i
    exact mul_zero _
  have hb : b ≤ B := by
    have h := stage_project_scalar_contract S (amplitude_translated hw y) zero_amplitude
    rw [project_zero] at h
    have ht := scalar_L2_distance_translate hw zero_amplitude y
    rw [hzero] at ht
    simpa only [Pi.zero_apply, sub_zero] using
      h.trans_eq (by simpa only [Pi.zero_apply, sub_zero] using ht)
  have h := stage_probePower_sub_bound S (stage_project_amplitude S (DS.translate y z))
    (stage_project_amplitude S (DS.translate y w)) 0
  simp only [translate_displacement_zero] at h
  refine (show |probePower S.probe u - probePower S.probe v| ≤ d * (2 * b + d) * C from h).trans ?_
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hd (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hd)
      (add_nonneg (mul_nonneg (by positivity) lpNorm_nonneg) lpNorm_nonneg) lpNorm_nonneg) hC

/-- On a scalar L² neighbourhood of a fixed placed reference, every
active projected translation lies in one common physical spatial ball. -/
theorem stage_active_projected_bounded_near (S : Stage s j) {w : Amp} (hw : Amplitude w) :
    ∃ δ > (0 : ℝ), ∃ R : ℝ, ∀ z : Amp, Amplitude z →
      lpNorm (fun k => z k sc - w k sc) 2 volume < δ →
      ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
        y ∈ closedBall (0 : Space3) R := by
  let B := lpNorm (fun k => w k sc) 2 volume
  let C := ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume)^2
  let g (D : ℝ) := D * (2 * B + D) * C
  have hg : Continuous g := (continuous_id.mul (continuous_const.add continuous_id)).mul continuous_const
  have hsmall : ∀ᶠ D in 𝓝 0, g D < S.edge / 2 :=
    hg.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa [g] using half_pos S.edgePositive))
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  have htail := (stage_projected_probePower_continuous_tendsto S hw).2.eventually
    (Iio_mem_nhds (half_pos S.edgePositive))
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact htail (0 : Space3)
  refine ⟨δ, hδ, R, fun z hz hzδ y hy => by_contra fun hout => ?_⟩
  have hdiff := (projected_probePower_sub_bound S hz hw y).trans_lt
    (hδsmall _ (by rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg]))
  have htail' : probePower S.probe (S.project (DS.translate y w)) < S.edge / 2 := hR hout
  linarith [(abs_lt.mp hdiff).2]

/-- The physical input and all active projected translations satisfy
the exact `onTube` contract if the tube contains a common scalar L²
neighbourhood of the placed input and its needed reference translates. -/
theorem stage_onTube_of_scalar_placement (S : Stage s j) {z w : Amp}
    (hz : Amplitude z) (hw : Amplitude w) (hValid : S.valid) {δ ε : ℝ}
    (hδ : lpNorm (fun k => z k sc - w k sc) 2 volume < δ)
    (hInput : ∀ q : Amp, Amplitude q →
      lpNorm (fun k => q k sc - w k sc) 2 volume < δ → q ∈ S.tube)
    (hTube : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      ∀ q : Amp, Amplitude q →
        lpNorm (fun k => q k sc - DS.translate y w k sc) 2 volume < δ + ε → q ∈ S.tube)
    (hMesh : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      lpNorm (fun k => S.project (DS.translate y w) k sc - DS.translate y w k sc) 2 volume ≤ ε)
    (hCont : Continuous (fun y => S.localSymbol (S.project (DS.translate y z)))) :
    S.onTube z := by
  refine stage_onTube_of_continuous_active_projected S hz hValid (hInput z hz hδ) ?_ hCont
  intro y hy
  exact hTube y hy _ (stage_project_amplitude S _)
    ((stage_project_translation_error S hz hw y).trans_lt (add_lt_add_of_lt_of_le hδ (hMesh y hy)))

/-- A single bounded set of reference translates suffices for a
whole scalar L² neighbourhood at a fixed stage. -/
theorem stage_onTube_of_bounded_scalar_placement (S : Stage s j) {w : Amp}
    (hw : Amplitude w) (hValid : S.valid) :
    ∃ δ > (0 : ℝ), ∃ R : ℝ, ∀ d ≤ δ, ∀ ε : ℝ,
      (∀ q : Amp, Amplitude q →
        lpNorm (fun k => q k sc - w k sc) 2 volume < d → q ∈ S.tube) →
      (∀ y ∈ closedBall (0 : Space3) R, ∀ q : Amp, Amplitude q →
        lpNorm (fun k => q k sc - DS.translate y w k sc) 2 volume < d + ε → q ∈ S.tube) →
      (∀ y ∈ closedBall (0 : Space3) R,
        lpNorm (fun k => S.project (DS.translate y w) k sc - DS.translate y w k sc) 2 volume ≤ ε) →
      ∀ z : Amp, Amplitude z →
        lpNorm (fun k => z k sc - w k sc) 2 volume < d →
        Continuous (fun y => S.localSymbol (S.project (DS.translate y z))) → S.onTube z := by
  obtain ⟨δ, hδ, R, hR⟩ := stage_active_projected_bounded_near S hw
  refine ⟨δ, hδ, R, fun d hd ε hinput htube hmesh z hz hdist hcont => ?_⟩
  exact stage_onTube_of_scalar_placement S hz hw hValid hdist hinput
    (fun y hy => htube y (hR z hz (hdist.trans_le hd) y hy)) (fun y hy => hmesh y (hR z hz (hdist.trans_le hd) y hy)) hcont

/-- Pointwise mesh convergence becomes uniform on any fixed compact
family in scalar L², in particular on a compact set of placed
translations once its scalar L² compactness has been supplied. -/
theorem stage_project_scalar_uniform_of_pointwise (S : ∀ j, Stage s j)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0))
    {K : Set Amp} (hK : ∀ z ∈ K, Amplitude z)
    (hCompact : IsCompact ((fun z => ampLp (scalar z)) '' K)) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ z ∈ K,
      lpNorm (fun k => (S j).project z k sc - z k sc) 2 volume < ε := by
  intro ε hε
  let F (z : Amp) := ampLp (scalar z)
  obtain ⟨G, hGK, hG, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hCompact.totallyBounded (ε / 3) (by positivity)
  have hpoint : ∀ᶠ j in atTop, ∀ v ∈ G, ∀ w ∈ K, F w = v →
      dist (F ((S j).project w)) (F w) < ε / 3 := by
    apply (eventually_all_finite hG).mpr
    intro v hv
    obtain ⟨w, hw, rfl⟩ := hGK hv
    filter_upwards [(hconv w (hK w hw)).eventually_lt_const
      (show (0 : ℝ) < ε / 3 by positivity)] with j hj q hq he
    have hdist : dist (F ((S j).project w)) (F w) < ε / 3 := by
      change dist (ampLp (scalar ((S j).project w))) (ampLp (scalar w)) < ε / 3
      rw [dist_eq_norm, ← ampLp_sub (amplitude_scalar_part (stage_project_amplitude _ _))
        (amplitude_scalar_part (hK w hw)), ampLp_norm (amplitude_sub
        (amplitude_scalar_part (stage_project_amplitude _ _)) (amplitude_scalar_part (hK w hw)))]
      exact hj
    have hsame : F ((S j).project q) = F ((S j).project w) := by
      apply dist_eq_zero.mp
      have heq := dist_eq_zero.mpr he
      change dist (ampLp (scalar q)) (ampLp (scalar w)) = 0 at heq
      rw [scalar_L2_eq_dist (hK q hq) (hK w hw)] at heq
      change dist (ampLp (scalar ((S j).project q))) (ampLp (scalar ((S j).project w))) = 0
      rw [scalar_L2_eq_dist (stage_project_amplitude _ _) (stage_project_amplitude _ _)]
      exact le_antisymm ((stage_project_scalar_contract _ (hK q hq) (hK w hw)).trans_eq heq)
        lpNorm_nonneg
    rwa [hsame, he]
  filter_upwards [hpoint] with j hj z hz
  obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp (hcover ⟨z, hz, rfl⟩)
  obtain ⟨w, hw, rfl⟩ := hGK hv
  have hNear : dist (F z) (F w) < ε / 3 := mem_ball.mp hzv
  have hContract : dist (F ((S j).project z)) (F ((S j).project w)) ≤ dist (F z) (F w) := by
    change dist (ampLp (scalar ((S j).project z))) (ampLp (scalar ((S j).project w))) ≤
      dist (ampLp (scalar z)) (ampLp (scalar w))
    rw [scalar_L2_eq_dist (stage_project_amplitude _ _) (stage_project_amplitude _ _),
      scalar_L2_eq_dist (hK z hz) (hK w hw)]
    exact stage_project_scalar_contract _ (hK z hz) (hK w hw)
  have ht := dist_triangle4 (F ((S j).project z)) (F ((S j).project w)) (F w) (F z)
  rw [dist_comm (F w) (F z)] at ht
  rw [← scalar_L2_eq_dist (stage_project_amplitude _ _) (hK z hz)]
  change dist (F ((S j).project z)) (F z) < ε
  linarith [hj (F w) hv w hw rfl]

/-- A fixed compact reference family and a fixed bounded translation
set admit uniform scalar L² mesh approximation from pointwise convergence. -/
theorem stage_project_uniform_on_bounded_translates (S : ∀ j, Stage s j)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0))
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] (f : ι → Amp)
    (hf : ∀ t, Amplitude (f t)) (hc : Continuous (fun t => ampLp (scalar (f t))))
    (R : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t y, y ∈ closedBall (0 : Space3) R →
      lpNorm (fun k => (S j).project (DS.translate y (f t)) k sc -
        DS.translate y (f t) k sc) 2 volume < ε := by
  let g (v : ι × Space3) := DS.translate v.2 (f v.1)
  let T : Set (ι × Space3) := univ ×ˢ closedBall (0 : Space3) R
  let K := g '' T
  have hg : ∀ z ∈ K, Amplitude z := by
    rintro _ ⟨v, _, rfl⟩
    exact amplitude_translated (hf v.1) v.2
  have hT : IsCompact T := (isCompact_univ : IsCompact (univ : Set ι)).prod (isCompact_closedBall _ _)
  have hK : IsCompact ((fun z => ampLp (scalar z)) '' K) := by
    change IsCompact ((fun z => ampLp (scalar z)) '' (g '' T))
    rw [Set.image_image]
    exact hT.image (scalar_translate_family_continuous hf hc)
  have hApprox := stage_project_scalar_uniform_of_pointwise S hconv hg hK ε hε
  filter_upwards [hApprox] with j hj t y hy
  have ht : (t, y) ∈ T := ⟨mem_univ t, hy⟩
  exact hj (g (t, y)) (mem_image_of_mem g ht)

end QG.Scalar.Geometry
