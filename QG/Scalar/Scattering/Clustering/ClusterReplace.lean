import QG.Scalar.Scattering.Clustering.ClusterSphere
import QG.Scalar.Scattering.Collision.Mixed.MixedSpectatorFibre
import QG.Scalar.Scattering.Collision.Generators.OrdinaryConservation
import QG.Scalar.Scattering.SoftLimits.Packets.Hard

/-! Pair replacement on the collision measure and decay of the angular translation phase. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private measurable_activePair_total from QG.Scalar.Scattering.Collision.Mixed.MixedSpectatorFibre
open private nullVec_smul minkowski_smul_self from QG.Scalar.Scattering.SoftLimits.Packets.Hard
open private clusterSphere_cis_add clusterSphere_cis_norm from QG.Scalar.Scattering.Clustering.ClusterSphere

private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

variable {c : Constants} {x : Realized c}
variable {a b n : ℕ}

local notation "Shells" => Shell (2+a) × Shell (2+b)
local notation "X" => Shell n × Shells

/-- Resample the first incoming pair and then read the incoming slots in order `σ`. -/
def clusterReplace (σ : Equiv.Perm (Fin (2+a))) (z : X × Angle) : X :=
  (z.1.1, (replacePair z.1.2.1 z.2 ∘ σ, z.1.2.2))

private theorem clusterReplace_measurable (σ : Equiv.Perm (Fin (2+a))) :
    Measurable (clusterReplace (n := n) (b := b) σ) := by
  have h := (measurable_replacePair a).comp
    (measurable_fst.snd.fst.prodMk measurable_snd : Measurable
      (fun z : X × Angle => (z.1.2.1, z.2)))
  apply measurable_fst.fst.prodMk
  apply Measurable.prodMk _ measurable_fst.snd.snd
  exact Measurable.of_eval fun k => (measurable_pi_apply (σ k)).comp h

private theorem clusterReplace_shell_lintegral (p : Packets x)
    (σ : Equiv.Perm (Fin (2+a))) {F : Shells → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : Shells, ∫⁻ t : Angle, F (replacePair z.1 t ∘ σ, z.2) ∂phaseTwo
      ∂p.measure (2+a) (2+b)) = phaseTwo univ * ∫⁻ z, F z ∂p.measure (2+a) (2+b) := by
  let π (z : Shells) : Shells := (z.1 ∘ σ, z.2)
  have hπ : MeasurePreserving π (p.measure (2+a) (2+b)) (p.measure (2+a) (2+b)) :=
    conservation_permute_preserving (p.coarea _ _ (by omega) (by omega)) σ (Equiv.refl _)
  have hG : Measurable (fun z : Shells => ∫⁻ t : Angle, F (replacePair z.1 t ∘ σ, z.2)
      ∂phaseTwo) := by
    have h : Measurable (fun z : Shells × Angle => F (replacePair z.1.1 z.2 ∘ σ, z.1.2)) :=
      (hF.comp hπ.measurable).comp
        (((measurable_replacePair a).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
          measurable_fst.snd)
    exact h.lintegral_prod_right'
  have hInner (v : Shell (2+b)) :
      (∫⁻ u : Shell (2+a), ∫⁻ t : Angle, F (replacePair u t ∘ σ, v) ∂phaseTwo
        ∂occupationFibreMeasure a (total v)) =
        phaseTwo univ * ∫⁻ u : Shell (2+a), F (u ∘ σ, v) ∂occupationFibreMeasure a (total v) := by
    have hTest : Measurable (fun u : Shell (2+a) => F (u ∘ σ, v)) :=
      (hF.comp hπ.measurable).comp measurable_prodMk_right
    have hTest' : Measurable (fun u : Shell (2+a) =>
        ∫⁻ t : Angle, F (replacePair u t ∘ σ, v) ∂phaseTwo) :=
      (hTest.comp (measurable_replacePair a)).lintegral_prod_right'
    rw [lintegral_occupationFibreMeasure a _ hTest',
      occupationFibreIntegral_replacePair a _ hTest, lintegral_occupationFibreMeasure a _ hTest]
  rw [lintegral_packets_measure_outgoing p a b hG]
  simp_rw [hInner, lintegral_const_mul' _ _ (measure_lt_top phaseTwo univ).ne]
  rw [mul_left_comm]
  exact congrArg (phaseTwo univ * ·)
    ((lintegral_packets_measure_outgoing p a b (hF.comp hπ.measurable)).symm.trans
      (hπ.lintegral_comp hF))

/-- Adding one independent rest direction and replacing the pair multiplies the
original spectator and collision measure by the exact angular mass. -/
theorem clusterReplace_measurePreserving (p : Packets x) (σ : Equiv.Perm (Fin (2+a))) :
    let μ := (volume : Measure (Shell n)).prod (p.measure (2+a) (2+b))
    MeasurePreserving (clusterReplace σ) (μ.prod phaseTwo) ((phaseTwo univ) • μ) := by
  intro μ
  let : SigmaFinite (p.measure (2+a) (2+b)) :=
    conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  have hm := clusterReplace_measurable (b := b) (n := n) σ
  have hTest (F : X → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ z, F (clusterReplace σ z) ∂μ.prod phaseTwo) =
        phaseTwo univ * ∫⁻ z, F z ∂μ := by
    have hA : Measurable (fun z : X × Angle => F (clusterReplace σ z)) := hF.comp hm
    have hG : Measurable (fun z : X => ∫⁻ t : Angle, F (clusterReplace σ (z,t)) ∂phaseTwo) :=
      hA.lintegral_prod_right'
    rw [lintegral_prod _ hA.aemeasurable, lintegral_prod _ hG.aemeasurable,
      lintegral_prod F hF.aemeasurable]
    have he (s : Shell n) :
        (∫⁻ z : Shells, ∫⁻ t : Angle, F (clusterReplace σ ((s,z),t)) ∂phaseTwo
          ∂p.measure (2+a) (2+b)) =
          phaseTwo univ * ∫⁻ z : Shells, F (s,z) ∂p.measure (2+a) (2+b) :=
      clusterReplace_shell_lintegral p σ (hF.comp measurable_prodMk_left)
    simp_rw [he]
    exact lintegral_const_mul' _ _ (measure_lt_top phaseTwo univ).ne
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  have h := hTest (s.indicator 1) (measurable_one.indicator hs)
  rw [← lintegral_map (measurable_one.indicator hs) hm,
    lintegral_indicator_one hs, lintegral_indicator_one hs] at h
  simpa only [Measure.smul_apply, smul_eq_mul] using h

private theorem clusterReplace_future_ae (p : Packets x) :
    ∀ᵐ z : Shells ∂p.measure (2+a) (2+b), total (activePair z.1) ∈ futureCone := by
  let s : Set Shells := (fun z : Shells => total (activePair z.1)) ⁻¹' futureConeᶜ
  have hs : MeasurableSet s :=
    (measurable_activePair_total a).comp measurable_fst isOpen_futureCone.measurableSet.compl
  apply ae_iff.mpr
  change p.measure (2+a) (2+b) s = 0
  rw [← lintegral_indicator_one hs, lintegral_packets_measure_outgoing p a b (measurable_one.indicator hs)]
  have hz (v : Shell (2+b)) :
      (∫⁻ u, s.indicator (1 : Shells → ℝ≥0∞) (u,v) ∂occupationFibreMeasure a (total v)) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_occupationFibre_activePair_future a (total v)] with u hu
    exact indicator_of_notMem (show (u,v) ∉ s from fun hn => hn hu) _
  simp_rw [hz, lintegral_zero, mul_zero]

/-- The incoming translation phase on a shell, with the physical momentum scale. -/
def clusterPhase (c : Constants) {r : ℕ} (Y : Fin r → Four) (u : Shell r) : ℂ :=
  ∏ i, Complex.exp (-Complex.I * (minkowski (Y i) (nullVec (c.hbar⁻¹ • u i)) : ℂ))

theorem clusterPhase_measurable (c : Constants) {r : ℕ} (Y : Fin r → Four) :
    Measurable (clusterPhase c Y) := by
  unfold clusterPhase
  apply Finset.measurable_prod
  intro i _
  unfold minkowski nullVec
  fun_prop

theorem clusterPhase_norm (c : Constants) {r : ℕ} (Y : Fin r → Four) (u : Shell r) :
    ‖clusterPhase c Y u‖ = 1 := by
  unfold clusterPhase
  rw [norm_prod]
  have h (i : Fin r) :
      ‖Complex.exp (-Complex.I * (minkowski (Y i) (nullVec (c.hbar⁻¹ • u i)) : ℂ))‖ = 1 := by
    rw [neg_mul, ← mul_neg, mul_comm Complex.I, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I]
  simp only [h, Finset.prod_const_one]

private theorem clusterPhase_leg (c : Constants) (Y : Four) (u : Space3) :
    Complex.exp (-Complex.I * (minkowski Y (nullVec (c.hbar⁻¹ • u)) : ℂ)) =
      cis (-(c.hbar⁻¹) * minkowski Y (nullVec u)) := by
  have hs : minkowski Y (c.hbar⁻¹ • nullVec u) = c.hbar⁻¹ * minkowski Y (nullVec u) := by
    simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right]
    ring
  rw [nullVec_smul _ (inv_nonneg.mpr c.quantum.le), hs, cis]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]
  congr 1
  ring

private theorem clusterPhase_perm {r : ℕ} (σ : Equiv.Perm (Fin r)) (Y : Fin r → Four) (q : Shell r) :
    clusterPhase c Y (q ∘ σ) = clusterPhase c (Y ∘ σ.symm) q := by
  unfold clusterPhase
  apply Fintype.prod_equiv σ
  intro k
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

private theorem clusterMinkowski_split (s : ℝ) (u v k l : Four) :
    s * minkowski u k + s * minkowski v l =
      minkowski (s • (u-v)) k + s * minkowski v (k+l) := by
  simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, real_inner_smul_left, inner_sub_left, inner_add_right]
  ring

private theorem clusterPhase_activePair (q : Shell (2+a)) (t : Angle)
    (hP : total (activePair q) ∈ futureCone) (Y : Fin (2+a) → Four) :
    let P := total (activePair q)
    let s := -(c.hbar⁻¹)
    let Y₀ := Y ((0 : Fin 2).castAdd a)
    let Y₁ := Y ((1 : Fin 2).castAdd a)
    let C := cis (s * minkowski Y₁ P) *
      clusterPhase c (fun j : Fin a => Y (j.natAdd 2)) (fun j => q (j.natAdd 2))
    clusterPhase c Y (replacePair q t) =
      C * cis (minkowski (s • (Y₀ - Y₁)) (nullVec (boostedRestPair P t 0))) := by
  intro P s Y₀ Y₁ C
  have ht : nullVec (boostedRestPair P t 0) + nullVec (boostedRestPair P t 1) = P := by
    simpa only [total, Fin.sum_univ_two] using total_boostedRestPair P hP t
  conv_lhs => rw [clusterPhase, Fin.prod_univ_add, Fin.prod_univ_two]
  simp only [replacePair, Fin.append_left, Fin.append_right]
  rw [clusterPhase_leg, clusterPhase_leg, ← clusterSphere_cis_add, clusterMinkowski_split, ht,
    clusterSphere_cis_add]
  change (_ * _) * _ = (_ * _) * _
  rw [mul_rotate]
  rfl

private theorem clusterReplace_pair_tendsto (q : Shell (2+a))
    (hP : total (activePair q) ∈ futureCone) (Y : ℕ → Fin (2+a) → Four)
    (hY : Tendsto (fun m =>
      let v := Y m ((0 : Fin 2).castAdd a) - Y m ((1 : Fin 2).castAdd a)
      minkowski v v) atTop atTop)
    (f : Angle → ℂ) (hf : Integrable f phaseTwo) :
    Tendsto (fun m => ∫ t : Angle, f t * clusterPhase c (Y m) (replacePair q t) ∂phaseTwo)
      atTop (𝓝 0) := by
  let P := total (activePair q)
  let s := -(c.hbar⁻¹)
  let y (m : ℕ) : Four := s • (Y m ((0 : Fin 2).castAdd a) - Y m ((1 : Fin 2).castAdd a))
  let C (m : ℕ) : ℂ := cis (s * minkowski (Y m ((1 : Fin 2).castAdd a)) P) *
    clusterPhase c (fun j : Fin a => Y m (j.natAdd 2)) (fun j => q (j.natAdd 2))
  have hs : s^2 > 0 :=
    sq_pos_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero (ne_of_gt c.quantum)))
  have hy : Tendsto (fun m => minkowski (y m) (y m)) atTop atTop := by
    simpa only [y, minkowski_smul_self] using Tendsto.const_mul_atTop hs hY
  have h := clusterPair_tendsto P hP f hf y hy
  have hC (m : ℕ) : ‖C m‖ = 1 := by
    simp only [C, norm_mul, clusterSphere_cis_norm, clusterPhase_norm, mul_one]
  have he (m : ℕ) :
      (∫ t : Angle, f t * clusterPhase c (Y m) (replacePair q t) ∂phaseTwo) =
        C m * ∫ t : Angle, f t * cis (minkowski (y m) (nullVec (boostedRestPair P t 0))) ∂phaseTwo := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun t => ?_
    have ht := clusterPhase_activePair (c := c) q t hP (Y m)
    dsimp only at ht ⊢
    rw [ht]
    exact mul_left_comm _ _ _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with m hm
  simpa only [dist_zero_right, he, norm_mul, hC, one_mul] using hm

/-- If two incoming labels separate in invariant spacelike length, one reordering
selects those legs and gives angular decay for every integrable test on almost every fibre. -/
theorem clusterReplace_tendsto (p : Packets x) (Y : ℕ → Fin (2+a) → Four) (i j : Fin (2+a))
    (hY : Tendsto (fun m => minkowski (Y m i - Y m j) (Y m i - Y m j)) atTop atTop) :
    let μ := (volume : Measure (Shell n)).prod (p.measure (2+a) (2+b))
    ∃ σ : Equiv.Perm (Fin (2+a)), ∀ᵐ z ∂μ, ∀ f : Angle → ℂ, Integrable f phaseTwo →
      Tendsto (fun m => ∫ t : Angle, f t * clusterPhase c (Y m)
        (clusterReplace σ (z,t)).2.1 ∂phaseTwo) atTop (𝓝 0) := by
  intro μ
  let : SigmaFinite (p.measure (2+a) (2+b)) :=
    conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  have hij : i ≠ j := by
    intro he
    subst j
    obtain ⟨m, hm⟩ := (tendsto_atTop.1 hY (1 : ℝ)).exists
    norm_num [minkowski] at hm
  let i₀ := (0 : Fin 2).castAdd a
  let i₁ := (1 : Fin 2).castAdd a
  have h01 : i₀ ≠ i₁ := by intro h; have hn := congrArg Fin.val h; contradiction
  let ρ := Equiv.swap i i₀
  let σ := ρ.trans (Equiv.swap (ρ j) i₁)
  have hρi : ρ i = i₀ := Equiv.swap_apply_left _ _
  have hρj : i₀ ≠ ρ j := fun h => hij (ρ.injective (hρi.trans h))
  have hσi : σ i = i₀ := by
    change Equiv.swap (ρ j) i₁ (ρ i) = i₀
    rw [hρi, Equiv.swap_apply_of_ne_of_ne hρj h01]
  have hσj : σ j = i₁ := Equiv.swap_apply_left _ _
  let Y' (m : ℕ) := Y m ∘ σ.symm
  have hi' : σ.symm i₀ = i := σ.symm_apply_eq.mpr hσi.symm
  have hj' : σ.symm i₁ = j := σ.symm_apply_eq.mpr hσj.symm
  have hY' : Tendsto (fun m =>
      let v := Y' m i₀ - Y' m i₁
      minkowski v v) atTop atTop := by
    simpa only [Y', Function.comp_apply, hi', hj'] using hY
  refine ⟨σ, ?_⟩
  have hGood : ∀ᵐ z ∂μ, total (activePair z.2.1) ∈ futureCone :=
    Measure.quasiMeasurePreserving_snd.ae (clusterReplace_future_ae (a := a) (b := b) p)
  filter_upwards [hGood] with z hz
  intro f hf
  refine (clusterReplace_pair_tendsto (c := c) z.2.1 hz Y' hY' f hf).congr fun m => ?_
  exact integral_congr_ae (.of_forall fun t =>
    congrArg (f t * ·) (clusterPhase_perm (c := c) σ (Y m) (replacePair z.2.1 t)).symm)

end QG.Scalar.Scattering
