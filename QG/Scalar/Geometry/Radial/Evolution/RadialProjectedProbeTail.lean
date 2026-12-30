import QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
import QG.Scalar.Geometry.Normalization.EpochProjection

/-! An active-translation ball uniform over stages with the same probe power. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule units)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection
open private amplitude_translated scalar_L2_eq_dist scalar_L2_triangle
  normAmp_scalar_part_le normAmp_translate_exact
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private pair_translate_tendsto from QG.Scalar.Geometry.Radial.Mesh.RadialStageTube
open private native_dilation_continuous from QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
open private reference_dilation_valid from QG.Scalar.Geometry.Radial.Mesh.RadialStageActualProbe
open private scalar_compact_finite_neighbourhoods translate_zero_amp
  from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube

variable {s : Schedule} {j j₀ : ℕ}

/-- Hermitian stage mesh matrices give a symmetric amplitude pairing. -/
theorem stage_project_pair (S : Stage s j) {u v : Amp} (hu : Amplitude u)
    (hv : Amplitude v) : pairAmp u (S.project v) = pairAmp (S.project u) v := by
  let c (x : Amp) (i : Fin S.modes.d) := S.mesh.mulVec (fun k => pairAmp (S.modes.b k) x) i
  have hLp (x : Amp) : ampLp (S.project x) = ∑ i, c x i • ampLp (S.modes.b i) := by
    change ampLp (∑ i, c x i • S.modes.b i) = _
    rw [ampLp_sum _ _ (fun i => amplitude_smul _ (S.modes.valid i))]
    simp only [ampLp_smul _ (S.modes.valid _)]
  rw [← ampLp_inner hu (stage_project_amplitude S v),
    ← ampLp_inner (stage_project_amplitude S u) hv, hLp, hLp, inner_sum, sum_inner]
  simp only [inner_smul_right, inner_smul_left, ampLp_inner hu (S.modes.valid _),
    ampLp_inner (S.modes.valid _) hv]
  have hpair (i : Fin S.modes.d) : conj (pairAmp (S.modes.b i) u) = pairAmp u (S.modes.b i) := by
    rw [← ampLp_inner (S.modes.valid i) hu, ← ampLp_inner hu (S.modes.valid i)]
    exact inner_conj_symm _ _
  simp only [c, Matrix.mulVec, dotProduct, map_sum, map_mul, hpair, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    have hm : conj (S.mesh i k) = S.mesh k i := congrFun (congrFun S.symmetric k) i
    rw [hm]
    ring

private theorem scalar_probe_pair_project_swap (S : Stage s j) {p v : Amp}
    (hp : Amplitude p) (hscalar : scalar p = p) (hv : Amplitude v) :
    pairAmp p (scalar (S.project v)) = pairAmp (scalar (S.project p)) (scalar v) := by
  have hright (q : Amp) : pairAmp p (scalar q) = pairAmp p q := by
    apply integral_congr_ae
    exact .of_forall fun k => Finset.sum_congr rfl fun i _ => by
      cases i with
      | inl t =>
        have hz : p k (Sum.inl t) = 0 := (congrFun (congrFun hscalar k) _).symm
        simp [hz]
      | inr t => cases t; rfl
  have hleft (q : Amp) : pairAmp (scalar q) (scalar v) = pairAmp q (scalar v) := by
    apply integral_congr_ae
    exact .of_forall fun k => Finset.sum_congr rfl fun i _ => by
      cases i with
      | inl t => simp [scalar]
      | inr t => cases t; rfl
  rw [show scalar (S.project v) = scalar (S.project (scalar v)) from S.projectScalar v,
    hright, hleft]
  exact stage_project_pair S hp (amplitude_scalar_part hv)

private theorem fixed_probe_translation_tail (T : Stage s j₀) (S : ∀ n, Stage s n)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun n => normAmp (scalar ((S n).project z) - scalar z)) atTop (𝓝 0))
    {w : Amp} (hw : Amplitude w) {ε : ℝ} (hε : 0 < ε) :
    ∃ H ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ y ∉ closedBall (0 : Space3) H,
      probePower T.probe ((S n).project (DS.translate y w)) ≤ ε := by
  let κ := Real.sqrt (ε / (T.count + 1))
  have hκ : 0 < κ := Real.sqrt_pos.2 (div_pos hε (by positivity))
  let B := normAmp (scalar w)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hpair (i : Fin T.count) : ∀ᶠ y in cocompact Space3,
      ‖pairAmp (T.probe i) (scalar (DS.translate y w))‖ < κ / 2 := by
    simp only [scalar_translate]
    apply Tendsto.eventually _ (Iio_mem_nhds (half_pos hκ))
    simpa only [norm_zero] using (pair_translate_tendsto (T.probe i) (scalar w)).norm
  have htail := (eventually_all.2 hpair)
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact htail (0 : Space3)
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  have hsmall (i : Fin T.count) : ∀ᶠ n in atTop,
      normAmp (scalar ((S n).project (T.probe i)) - T.probe i) <
        κ / (2 * (B + 1)) := by
    simpa only [(T.probes i).2] using (hconv _ (T.probes i).1.1).eventually_lt_const
      (show 0 < κ / (2 * (B + 1)) by positivity)
  filter_upwards [eventually_all.2 hsmall] with n hn y hy
  have hy' : y ∉ closedBall (0 : Space3) R :=
    fun h => hy (closedBall_subset_closedBall (le_max_left _ _) h)
  have hBound (i : Fin T.count) :
      ‖pairAmp (T.probe i) (scalar ((S n).project (DS.translate y w)))‖ ≤ κ := by
    let p := T.probe i
    let q := scalar ((S n).project p)
    let v := scalar (DS.translate y w)
    have hp : Amplitude p := (T.probes i).1.1
    have hq : Amplitude q := amplitude_scalar_part (stage_project_amplitude _ _)
    have hv : Amplitude v := amplitude_scalar_part (amplitude_translated hw y)
    have hsub : pairAmp q v - pairAmp p v = pairAmp (q - p) v := by
      rw [← ampLp_inner hq hv, ← ampLp_inner hp hv,
        ← ampLp_inner (amplitude_sub hq hp) hv, ampLp_sub hq hp, inner_sub_left]
    have hnorm : normAmp v = B := by
      rw [show v = DS.translate y (scalar w) from scalar_translate w y,
        normAmp_translate_exact]
    have herr : ‖pairAmp q v - pairAmp p v‖ ≤ κ / 2 := by
      rw [hsub]
      refine (pair_bound (amplitude_sub hq hp) hv).trans ?_
      rw [hnorm]
      have he : normAmp (q - p) ≤ κ / (2 * (B + 1)) := (hn i).le
      have hden : 0 < 2 * (B + 1) := by positivity
      calc
        _ ≤ κ / (2 * (B + 1)) * B := mul_le_mul_of_nonneg_right he hB
        _ ≤ κ / (2 * (B + 1)) * (B + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = κ / 2 := by field_simp
    rw [scalar_probe_pair_project_swap (S n) hp (T.probes i).2 (amplitude_translated hw y)]
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add herr (hR hy' i).le).trans_eq (add_halves κ))
  calc
    _ ≤ ∑ i : Fin T.count, κ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hBound i) 2
    _ ≤ ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, κ,
        Real.sq_sqrt (show 0 ≤ ε / (T.count + 1) by positivity)]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < T.count + 1),
        mul_comm (T.count : ℝ) ε]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le

private theorem uniformly_active_projected_near (T : Stage s j₀) (S : ∀ n, Stage s n)
    (hpower : ∀ n v, probePower (S n).probe v = probePower T.probe v)
    (hedge : ∀ n, (S n).edge = T.edge)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun n => normAmp (scalar ((S n).project z) - scalar z)) atTop (𝓝 0))
    {w : Amp} (hw : Amplitude w) :
    ∃ d > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Amp, Amplitude z →
      lpNorm (fun k => z k sc - w k sc) 2 volume < d →
      ∀ y, (S n).edge < probePower (S n).probe ((S n).project (DS.translate y z)) →
        y ∈ closedBall (0 : Space3) H := by
  let g (D : ℝ) := D * (2 * lpNorm (fun k => w k sc) 2 volume + D) *
    ∑ i, (lpNorm (fun k => T.probe i k sc) 2 volume) ^ 2
  have hg : Continuous g :=
    (continuous_id.mul (continuous_const.add continuous_id)).mul continuous_const
  have hsmall : ∀ᶠ D in 𝓝 0, g D < T.edge / 2 :=
    hg.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa [g] using half_pos T.edgePositive))
  obtain ⟨d, hd, hdist⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  obtain ⟨H, hH, htail⟩ := fixed_probe_translation_tail T S hconv hw (half_pos T.edgePositive)
  refine ⟨d, hd, H, hH, ?_⟩
  filter_upwards [htail] with n hn z hz hzw y hy
  by_contra hout
  have hzero (v : Amp) : DS.translate 0 v = v := by
    funext k i
    simp [DS.translate, cis]
  let zw := (S n).project (DS.translate y w)
  let zz := (S n).project (DS.translate y z)
  have he := stage_probePower_sub_bound T (stage_project_amplitude (S n) (DS.translate y z))
    (stage_project_amplitude (S n) (DS.translate y w)) 0
  simp only [hzero] at he
  have hD : lpNorm (fun k => zz k sc - zw k sc) 2 volume ≤
      lpNorm (fun k => z k sc - w k sc) 2 volume :=
    (stage_project_scalar_contract (S n) (amplitude_translated hz y)
      (amplitude_translated hw y)).trans_eq (scalar_L2_distance_translate hz hw y)
  have hB : lpNorm (fun k => zw k sc) 2 volume ≤ lpNorm (fun k => w k sc) 2 volume := by
    rw [← normAmp_scalar_eq_lpNorm (stage_project_amplitude (S n) _),
      ← normAmp_scalar_eq_lpNorm hw,
      show scalar ((S n).project (DS.translate y w)) =
        scalar ((S n).project (scalar (DS.translate y w))) from (S n).projectScalar _,
      scalar_translate, ← normAmp_translate_exact (scalar w) y]
    exact (normAmp_scalar_part_le (stage_project_amplitude (S n) _)).trans
      ((S n).normControl _ (amplitude_translated (amplitude_scalar_part hw) y))
  have hdiff := he.trans_lt ((mul_le_mul_of_nonneg_right
    (mul_le_mul hD (add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) hD)
      (add_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg) lpNorm_nonneg) lpNorm_nonneg)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_lt
      (hdist _ (by rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg])))
  rw [hedge, hpower] at hy
  linarith [(abs_lt.mp hdiff).2, hn y hout]

private theorem uniformly_active_projected_near_compact (T : Stage s j₀) (S : ∀ n, Stage s n)
    (hpower : ∀ n v, probePower (S n).probe v = probePower T.probe v)
    (hedge : ∀ n, (S n).edge = T.edge)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun n => normAmp (scalar ((S n).project z) - scalar z)) atTop (𝓝 0))
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    (f : ι → Amp) (hf : ∀ t, Amplitude (f t)) (hc : Continuous (fun t => ampLp (scalar (f t)))) :
    ∃ d > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ t (z : Amp), Amplitude z →
      lpNorm (fun k => z k sc - f t k sc) 2 volume < d →
      ∀ y, (S n).edge < probePower (S n).probe ((S n).project (DS.translate y z)) →
        y ∈ closedBall (0 : Space3) H := by
  classical
  choose D hD R hR hactive using fun t =>
    uniformly_active_projected_near T S hpower hedge hconv (hf t)
  obtain ⟨d, hd, U, hU⟩ := scalar_compact_finite_neighbourhoods hc D hD
  let H := ∑ u ∈ U, R u
  refine ⟨d, hd, H, Finset.sum_nonneg fun u _ => hR u, ?_⟩
  have htail := (eventually_all_finset U).2 (fun u _ => hactive u)
  filter_upwards [htail] with n hn t z hz hzt y hy
  obtain ⟨u, hu, hdu, htu⟩ := hU t
  rw [scalar_L2_eq_dist (hf t) (hf u)] at htu
  have hzu := (scalar_L2_triangle hz (hf t) (hf u)).trans_lt
    ((add_lt_add (hzt.trans_le hdu) htu).trans_eq (add_halves (D u)))
  have hRu : R u ≤ H := Finset.single_le_sum (fun v _ => hR v) hu
  exact closedBall_subset_closedBall hRu (hn u hu z hz hzu y hy)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- With fixed probe power and edge and pointwise scalar mesh convergence,
one fixed physical radius captures the active projected translations near
the actual native dilation family. For an input placed at `a` the
relative orbit displacement is `y + a`. The scalar Fourier L² width
and the physical radius are chosen before the stage tail. -/
theorem continuation_uniform_active_projected_radius
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) (T : Stage s j₀) (S : ∀ n, Stage s n)
    (hpower : ∀ n v, probePower (S n).probe v = probePower T.probe v)
    (hedge : ∀ n, (S n).edge = T.edge)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun n => normAmp (scalar ((S n).project z) - scalar z)) atTop (𝓝 0)) :
    ∃ d > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∀ᶠ n in atTop,
      ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ (z : Amp) (a : Space3), Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc)
        2 volume < d →
      ∀ y, (S n).edge < probePower (S n).probe ((S n).project (DS.translate y z)) →
        y + a ∈ closedBall (0 : Space3) H := by
  let I := Icc (1 / 4 : ℝ) 4
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty I := ⟨⟨1, by norm_num [I]⟩⟩
  let w := toAmp units (A.y t)
  let f (L : I) : Amp := (L : ℝ) • dilate L w
  have hw := (continuation_scalar_reference_fourier A t).1
  have hf (u : I) : Amplitude (f u) := reference_dilation_valid hw u
  obtain ⟨d, hd, H, hH, htail⟩ := uniformly_active_projected_near_compact T S hpower hedge hconv
    f hf (native_dilation_continuous hw)
  refine ⟨d, hd, H, hH, ?_⟩
  filter_upwards [htail] with n hn L hL z a hz hnear y hy
  let u : I := ⟨L, hL⟩
  let v := DS.translate (-a) z
  have he : DS.translate (-a) (DS.translate a (f u)) = f u := by
    rw [QG.Canonical.BH.FractionSymbol.translate_add, neg_add_cancel, translate_zero_amp]
  have hdist : lpNorm (fun k => v k sc - f u k sc) 2 volume < d := by
    rw [← he, scalar_L2_distance_translate hz (amplitude_translated (hf u) a)]
    exact hnear
  have hshift : DS.translate (y + a) v = DS.translate y z := by
    rw [show v = DS.translate (-a) z from rfl, QG.Canonical.BH.FractionSymbol.translate_add,
      add_assoc, add_neg_cancel, add_zero]
  exact hn u v (amplitude_translated hz _) hdist (y + a) (by simpa only [hshift] using hy)

/-- With one stage-independent scalar width and placement radius, all
active projected translates of half-width inputs lie in the full placed
tube on a common stage tail. The conclusion also holds at any smaller
fixed width, with a tail chosen after that width. -/
theorem continuation_eventually_projected_membership
    (A : QG.Canonical.BH.Continuation g J) (t H₀ : ℝ) (T : Stage s j₀) (S : ∀ n, Stage s n)
    (hpower : ∀ n v, probePower (S n).probe v = probePower T.probe v)
    (hedge : ∀ n, (S n).edge = T.edge)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun n => normAmp (scalar ((S n).project z) - scalar z)) atTop (𝓝 0)) :
    ∃ d > (0 : ℝ), ∃ H ≥ max H₀ 0, ∀ ρ ∈ Ioc 0 d, ∀ᶠ n in atTop,
      ∀ z ∈ nativePlacedScalarTube A t H (ρ / 2),
      z ∈ nativePlacedScalarTube A t H ρ ∧
      ∀ y, (S n).edge < probePower (S n).probe ((S n).project (DS.translate y z)) →
        (S n).project (DS.translate y z) ∈ nativePlacedScalarTube A t H ρ := by
  obtain ⟨d, hd, H₁, _, htail⟩ := continuation_uniform_active_projected_radius A t T S hpower hedge hconv
  let H := max (max H₀ 0) H₁
  refine ⟨d, hd, H, le_max_left _ _, fun ρ hρ => ?_⟩
  let I := Icc (1 / 4 : ℝ) 4
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let w := toAmp units (A.y t)
  let f (L : I) : Amp := (L : ℝ) • dilate L w
  have hw := (continuation_scalar_reference_fourier A t).1
  have hf (u : I) : Amplitude (f u) := reference_dilation_valid hw u
  have hmesh := stage_project_uniform_on_bounded_translates S hconv f hf
    (native_dilation_continuous hw) H (ρ / 2) (half_pos hρ.1)
  filter_upwards [htail, hmesh] with n hn hMesh z hz
  obtain ⟨hz, L, hL, a, ha, hza⟩ := hz
  let u : I := ⟨L, hL⟩
  refine ⟨⟨hz, L, hL, a, ha, hza.trans (half_lt_self hρ.1)⟩, fun y hy => ?_⟩
  have hball : y + a ∈ closedBall (0 : Space3) H :=
    closedBall_subset_closedBall (le_max_right _ _)
      (hn L hL z a hz (hza.trans_le ((half_lt_self hρ.1).le.trans hρ.2)) y hy)
  have herror := stage_project_translation_error (S n) hz (amplitude_translated (hf u) a) y
  rw [QG.Canonical.BH.FractionSymbol.translate_add] at herror
  exact ⟨stage_project_amplitude (S n) _, L, hL, y + a, hball, herror.trans_lt
    ((add_lt_add hza (hMesh u (y + a) hball)).trans_eq (add_halves ρ))⟩

end QG.Scalar.Geometry
