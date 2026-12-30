import QG.Canonical.Faces
import QG.Canonical.CarrierLabels
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Flat cone scalar monopoles and testing of the geometric inverse. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff InnerProductSpace ComplexConjugate Classical
namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null Boson

/-- The single scalar harmonic of degree zero. -/
def scalarMonopoleMode : ModeIndex := ⟨.scalar, 0, 0, by simp⟩

/-- Insert a radial profile in the scalar degree-zero entry. -/
def scalarMonopole (g : ℝ → ℝ) : Profile := fun j => if j = scalarMonopoleMode then g else 0

@[simp] theorem scalarMonopole_at_mode (g : ℝ → ℝ) : scalarMonopole g scalarMonopoleMode = g := by
  simp [scalarMonopole]

theorem scalarMonopole_is_monopole (g : ℝ → ℝ) : QG.Canonical.FlatCone.monopole (scalarMonopole g) := by
  intro j hj
  have he : j = scalarMonopoleMode := by
    by_contra hn
    exact hj (by simp [scalarMonopole, hn])
  subst j
  exact ⟨rfl, rfl⟩

theorem transformShape_scalarMonopole (g : ℝ → ℝ) :
    transformShape (scalarMonopole g) = scalarMonopole g := by
  funext j t
  by_cases hj : j.type = .scalar
  · simp [transformShape, hj]
  · have he : j ≠ scalarMonopoleMode := fun he => hj (he ▸ rfl)
    simp [transformShape, hj, scalarMonopole, he, tensorT]

private theorem compact_iteratedDeriv {g : ℝ → ℝ} (hg : HasCompactSupport g) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n g) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.of_isClosed_subset isClosed_closure tsupport_deriv_subset

/-- One smooth compact monopole gives all angular and radial seminorms of the
certified profile class. -/
theorem smoothList_scalarMonopole {g : ℝ → ℝ} {U K : Set ℝ} (hg : ContDiff ℝ ∞ g)
    (hK : IsCompact K) (hKU : K ⊆ U) (hs : tsupport g ⊆ K) : smoothList (scalarMonopole g) U := by
  have hc : HasCompactSupport g := hK.of_isClosed_subset isClosed_closure hs
  refine ⟨⟨K, hK, hKU, ?_⟩, ?_, ?_⟩
  · intro j
    by_cases hj : j = scalarMonopoleMode
    · simpa only [hj, scalarMonopole_at_mode] using hs
    · simp [scalarMonopole, hj]
  · intro j n
    by_cases hj : j = scalarMonopoleMode
    · rw [hj, scalarMonopole_at_mode]
      exact hg.of_le (by simp)
    · rw [scalarMonopole, ite_eq_right hj]
      exact contDiff_const (c := (0 : ℝ))
  · intro n m
    rw [tsum_eq_single scalarMonopoleMode]
    · rw [scalarMonopole_at_mode]
      simp only [scalarMonopoleMode, Nat.cast_zero, zero_add, one_pow, one_mul]
      have hi : Integrable (fun t => (iteratedDeriv n g t)^2) := by
        apply ((hg.continuous_iteratedDeriv n (by simp)).pow 2).integrable_of_hasCompactSupport
        simpa only [pow_two] using (compact_iteratedDeriv hc n).mul_right (f' := iteratedDeriv n g)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => sq_nonneg _))]
      exact ENNReal.ofReal_lt_top
    · intro j hj
      simp [scalarMonopole, hj]

private theorem modular_scalarMonopole (I : Band) (g : ℝ → ℝ) :
    modular I (scalarMonopole g) =
      ∫ t in I.A..I.B, (t-I.A)*(I.B-t)/(I.B-I.A) * (deriv g t)^2 := by
  unfold modular
  rw [tsum_eq_single scalarMonopoleMode]
  · simp only [scalarMonopole_at_mode]
  · intro j hj
    simp [scalarMonopole, hj]

private theorem band_left_lt_right (I : Band) : I.A < I.B := by
  unfold Band.A Band.B
  linarith [I.inside.1]

private theorem modular_scalarMonopole_pos (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : t ∈ I.range) (hd : deriv g t ≠ 0) :
    0 < modular I (scalarMonopole g) := by
  rw [modular_scalarMonopole]
  have hab := band_left_lt_right I
  have hc : Continuous (fun s : ℝ => (s-I.A)*(I.B-s)/(I.B-I.A) * (deriv g s)^2) :=
    ((((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).div_const _).mul
        ((hg.continuous_deriv (by norm_num)).pow 2))
  apply intervalIntegral.integral_pos hab hc.continuousOn
  · intro s hs
    exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2))
      (sub_nonneg.mpr hab.le)) (sq_nonneg _)
  · exact ⟨t, ⟨ht.1.le, ht.2.le⟩, mul_pos (div_pos (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
      (sub_pos.mpr hab)) (sq_pos_of_ne_zero hd)⟩

private theorem modular_scalarMonopole_scale (I : Band) (g : ℝ → ℝ) (a : ℝ) :
    modular I (scalarMonopole (fun t => a * g t)) = a^2 * modular I (scalarMonopole g) := by
  rw [modular_scalarMonopole, modular_scalarMonopole, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change (t-I.A)*(I.B-t)/(I.B-I.A) * (deriv (fun s => a * g s) t)^2 =
    a^2 * ((t-I.A)*(I.B-t)/(I.B-I.A) * (deriv g t)^2)
  rw [deriv_const_mul_field]
  ring

/-- For each positive thickness and price, a smooth scalar monopole supported
strictly above the band centre reaches that exact modular price. -/
theorem normalized_scalar_monopole (I : Band) {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    ∃ (g : ℝ → ℝ) (K : Set ℝ), ContDiff ℝ ∞ g ∧ IsCompact K ∧
      tsupport g ⊆ K ∧ K ⊆ Set.Ioo I.center I.B ∧
      layer I d M (scalarMonopole g) ∧ QG.Canonical.FlatCone.monopole (scalarMonopole g) := by
  let lo := max I.center (I.B-d)
  have hlo : lo < I.B := by
    unfold lo
    exact max_lt (lt_add_of_pos_right _ I.inside.1) (sub_lt_self _ hd)
  let t₀ := (lo + I.B)/2
  let r := (I.B-lo)/4
  have hr : 0 < r := by dsimp [r]; linarith
  let g : ContDiffBump t₀ := ⟨r/2, r, by positivity, by linarith⟩
  have hs : tsupport (g : ℝ → ℝ) ⊆ Set.Ioo lo I.B := by
    rw [g.tsupport_eq]
    intro t ht
    have he := Metric.mem_closedBall.mp ht
    rw [Real.dist_eq, abs_le] at he
    change -(r : ℝ) ≤ t - t₀ ∧ t - t₀ ≤ r at he
    dsimp [t₀, r] at he
    exact ⟨by linarith [he.1], by linarith [he.2]⟩
  have hg₀ : g lo = 0 := by
    apply g.zero_of_le_dist
    rw [Real.dist_eq, abs_of_nonpos (by dsimp [t₀]; linarith)]
    dsimp [g, r, t₀]
    linarith
  have hgt : g t₀ = 1 := g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le)
  have hmid : lo < t₀ := by dsimp [t₀]; linarith
  have hg : ContDiff ℝ ∞ (g : ℝ → ℝ) := g.contDiff
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope (g : ℝ → ℝ) hmid hg.continuous.continuousOn
    (hg.differentiable (by simp)).differentiableOn
  have htI : t ∈ I.range := ⟨(sub_lt_self _ I.inside.1).trans_le (le_max_left _ _) |>.trans ht.1,
    ht.2.trans (by dsimp [t₀]; linarith)⟩
  have hdt : deriv g t ≠ 0 := by rw [he, hgt, hg₀, sub_zero]; exact div_ne_zero one_ne_zero (sub_pos.mpr hmid).ne'
  have hP := modular_scalarMonopole_pos I hg htI hdt
  let a := Real.sqrt (M / modular I (scalarMonopole g))
  let f := fun t => a * g t
  let K := tsupport (g : ℝ → ℝ)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hg
  have hK : IsCompact K := g.hasCompactSupport
  have hfK : tsupport f ⊆ K := tsupport_mul_subset_right
  have hKC : K ⊆ Set.Ioo I.center I.B := fun t ht => ⟨(le_max_left _ _).trans_lt (hs ht).1, (hs ht).2⟩
  have hKI : K ⊆ I.range := fun t ht =>
    ⟨(sub_lt_self _ I.inside.1).trans (hKC ht).1, (hKC ht).2⟩
  have hKl : K ⊆ Set.Ioo (I.B-d) I.B := fun t ht => ⟨(le_max_right _ _).trans_lt (hs ht).1, (hs ht).2⟩
  refine ⟨f, K, hf, hK, hfK, hKC,
    ⟨smoothList_scalarMonopole hf hK hKI hfK, smoothList_scalarMonopole hf hK hKl hfK, ?_⟩,
    scalarMonopole_is_monopole f⟩
  rw [modular_scalarMonopole_scale, Real.sq_sqrt (div_nonneg hM.le hP.le), div_mul_cancel₀ _ hP.ne']

private theorem bracket_ge_one (k : Space3) : 1 ≤ bracket k := by
  unfold bracket
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg ‖k‖]

private theorem xWeight_two_inverse_four (f : Amp) :
    xWeight 2 (weightedAmp f (fun k => (bracket k ^ 4)⁻¹)) =
      weightedAmp f (fun k => (bracket k ^ 2)⁻¹) := by
  funext k
  change bracket k ^ 2 • ((bracket k ^ 4)⁻¹ • f k) = (bracket k ^ 2)⁻¹ • f k
  rw [smul_smul]
  congr 1
  have hk : bracket k ≠ 0 := (zero_lt_one.trans_le (bracket_ge_one k)).ne'
  field_simp

private theorem inverse_weight_amplitude {f : Amp} (hf : Amplitude f) :
    Amplitude (weightedAmp f (fun k => (bracket k ^ 2)⁻¹)) := by
  have hpos (k : Space3) : 0 < bracket k ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le (bracket_ge_one k))
  have hcont : Continuous (fun k : Space3 => (bracket k ^ 2)⁻¹) := by
    apply Continuous.inv₀ _ (fun k => (hpos k).ne')
    unfold bracket
    fun_prop
  refine ⟨fun i => (hf.1 i).mono (hcont.aestronglyMeasurable.smul (hf.1 i).aestronglyMeasurable)
    (ae_of_all _ fun k => ?_), hf.2.mono fun k hk => screen_smul ((bracket k ^ 2)⁻¹ : ℝ) hk⟩
  change ‖(bracket k ^ 2)⁻¹ • f k i‖ ≤ ‖f k i‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hpos k).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one k)))

private theorem cancel_pair_weights (f g : Amp) :
    pairAmp (weightedAmp f (fun k => (bracket k ^ 2)⁻¹)) (xWeight 2 g) = pairAmp f g := by
  apply integral_congr_ae
  exact ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => by
    change conj ((bracket k ^ 2)⁻¹ • f k i) * (bracket k ^ 2 • g k i) = _
    simp only [Complex.real_smul, map_mul, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
    have hk : ((bracket k ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (zero_lt_one.trans_le (bracket_ge_one k))).ne'
    field_simp

private theorem rotate_annular {z : Amp} (hz : Annular z) : Annular (Complex.I • z) := by
  obtain ⟨ha, hs, a, b, ha', hb, hzero⟩ := hz
  refine ⟨amplitude_smul _ ha, fun i m => (hs i m).const_smul Complex.I, a, b, ha', hb, ?_⟩
  intro k hk
  simp [hzero k hk]

/-- Imaginary pairings with free annular probes determine a transverse L² amplitude. -/
theorem amplitude_eq_of_annular_im {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ∀ z, Annular z → (pairAmp z f).im = (pairAmp z g).im) : f =ᵐ[volume] g := by
  have hall (z : Amp) (hz : Annular z) : pairAmp z f = pairAmp z g := by
    apply Complex.ext _ (h z hz)
    simpa [pair_smul_left, Complex.mul_im] using h _ (rotate_annular hz)
  obtain ⟨b, hb⟩ := Fields.exists_xBasis
  let y := weightedAmp (f - g) (fun k => (bracket k ^ 4)⁻¹)
  have hy : X 2 y := by
    unfold X y
    rw [xWeight_two_inverse_four]
    exact inverse_weight_amplitude (amplitude_sub hf hg)
  have he : y =ᵐ[volume] 0 := hb.2.2 y hy fun i => by
    dsimp only [y]
    rw [xWeight_two_inverse_four, cancel_pair_weights, ← pair_conj]
    have hz := (hb.1 i).1
    rw [← ampLp_inner hz (amplitude_sub hf hg), ampLp_sub hf hg, inner_sub_right,
      ampLp_inner hz hf, ampLp_inner hz hg, hall _ (hb.1 i), sub_self, map_zero, Complex.zero_re]
  filter_upwards [he] with k hk
  apply sub_eq_zero.mp
  have hp : bracket k ^ 4 ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le (bracket_ge_one k)).ne'
  change (bracket k ^ 4)⁻¹ • (f k - g k) = 0 at hk
  exact (smul_eq_zero.mp hk).resolve_left (inv_ne_zero hp)

open Canonical.Null in
/-- Identify a smooth candidate with the certified inverse from its full-ray
flux on the matched free rays. -/
theorem flatInverse_admitted_of_flux {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {H : Harmonics} {I : Band} (B : FlatInverse e H I) {Y : Profile} {f : Amp}
    (hY : smoothList Y I.range) (hf : Amplitude f) (hs : SmoothEnergy (toEnergy c f))
    (hflux : ∀ z, Annular z → ∀ U, Canonical.FlatCone.RaysAt c I z U →
      HasSum (fun j => ∫ t in Set.Ioi 0,
        deriv (Canonical.FlatCone.profile c H z U j) t * transformShape Y j t)
        (c.hbar * (pairAmp z f).im)) :
    B.test Y =ᵐ[volume] f ∧ B.Admitted Y := by
  have he : B.test Y =ᵐ[volume] f := by
    apply amplitude_eq_of_annular_im (B.finite Y hY).1 hf
    intro z hz
    obtain ⟨U, hU, hB⟩ := B.duality z hz
    exact mul_left_cancel₀ c.quantum.ne' ((hB Y hY).2.unique (hflux z hz U hU))
  refine ⟨he, hY, fun m => ?_⟩
  have hm : xWeight m (toEnergy c (B.test Y)) =ᵐ[volume] xWeight m (toEnergy c f) :=
    he.mono fun k hk => by simp only [xWeight, toEnergy, weightedAmp, hk]
  exact ⟨fun i => (hs m).1 i |>.ae_eq (hm.fun_comp fun v => v i).symm,
    ((hs m).2.and hm).mono fun k ⟨hsk, hk⟩ => hk ▸ hsk⟩

/-- The normalized degree-zero harmonic is constant on all of space. -/
theorem degreeZero_harmonic_eq (H : Harmonics) (p : Space3) :
    H.atMode scalarMonopoleMode p = H.atMode scalarMonopoleMode 0 := by
  simpa [Harmonics.atMode, scalarMonopoleMode] using
    (H.homogeneous 0 scalarMonopoleMode.component 0 p).symm

private def atMarkRadial (I : Band) (g : ℝ → ℝ) (p : Space3) : ℝ :=
  g (I.center + ‖p‖ / 2) / ‖p‖

private theorem atMarkRadial_smooth (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Set.Ioo I.center I.B) : ContDiff ℝ ∞ (atMarkRadial I g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p = 0
  · subst p
    have he : g =ᶠ[𝓝 I.center] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl I.center (hs h).1)
    have ht : Tendsto (fun p : Space3 => I.center + ‖p‖ / 2) (𝓝 0) (𝓝 I.center) := by
      have hc : Continuous (fun p : Space3 => I.center + ‖p‖ / 2) := by fun_prop
      have h := hc.continuousAt (x := 0)
      unfold ContinuousAt at h
      simpa using h
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ht.eventually he] with p hp
    simp [atMarkRadial, hp]
  · have hn := contDiffAt_norm (𝕜 := ℝ) (n := ∞) hp
    exact (hg.contDiffAt.comp p (contDiffAt_const.add (hn.div_const 2))).div hn
      (norm_ne_zero_iff.mpr hp)

private theorem atMarkRadial_compact (I : Band) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ Set.Ioo I.center I.B) : HasCompactSupport (atMarkRadial I g) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space3) (2 * (I.B - I.center)))
  intro p hp
  apply div_eq_zero_iff.mpr
  left
  by_contra hg
  have hb := (hs (subset_tsupport g hg)).2
  have hn : 2 * (I.B - I.center) < ‖p‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp
  linarith

private def atMarkTest (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Set.Ioo I.center I.B) : Test :=
  (atMarkRadial_compact I hs).toSchwartzMap (atMarkRadial_smooth I hg hs)

/-- The scalar compact Cauchy pair at time zero, with zero tensor data and
the degree-zero harmonic of the specified sky as normalization. -/
def scalarMonopoleLabel (H : Harmonics) (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Set.Ioo I.center I.B) : Label :=
  let A := H.atMode scalarMonopoleMode 0
  let hd : ContDiff ℝ ∞ (deriv g) := ContDiff.deriv' (hg.of_le (by simp))
  ((0, A • atMarkTest I hg hs),
    (0, (-A / 2) • atMarkTest I hd (tsupport_deriv_subset.trans hs)))

/-- The actual Schwartz label has all energy orders and the indicated scalar
position and velocity at the physical mark. -/
theorem scalarMonopoleLabel_data (c : Constants) (H : Harmonics) (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Set.Ioo I.center I.B) :
    let z := scalarMonopoleLabel H I hg hs
    let y := energyData c z
    let A := H.atMode scalarMonopoleMode 0
    Amplitude (amplitude c.hbar z) ∧ SmoothEnergy y ∧
    (∀ p, position y sc p = A * (g (I.center + ‖p‖ / 2) / ‖p‖) ∧
      velocity y sc p = (-A / 2) * (deriv g (I.center + ‖p‖ / 2) / ‖p‖)) ∧
    ∀ i j, position y (tt i j) = 0 ∧ velocity y (tt i j) = 0 := by
  dsimp only
  refine ⟨amplitude_valid c.quantum _, Canonical.CarrierLabels.smoothLabels c _, ?_, ?_⟩
  · intro p
    obtain ⟨hq, hp⟩ := Canonical.CarrierLabels.readLabel c (scalarMonopoleLabel H I hg hs) sc
    rw [hq, hp]
    exact ⟨rfl, rfl⟩
  · intro i j
    obtain ⟨hq, hp⟩ := Canonical.CarrierLabels.readLabel c (scalarMonopoleLabel H I hg hs) (tt i j)
    rw [hq, hp]
    exact ⟨rfl, rfl⟩

/-- The radial two-translate quotient at nonzero radius in absolute time,
with the flat cone tip at time `2 * I.center`. -/
def scalarRadialWave (H : Harmonics) (I : Band) (g : ℝ → ℝ) (t r : ℝ) : ℝ :=
  H.atMode scalarMonopoleMode 0 *
    ((g ((2 * I.center + r - t) / 2) - g ((2 * I.center - r - t) / 2)) / r)

private theorem zero_below_center (I : Band) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ Set.Ioo I.center I.B) {t : ℝ} (ht : t ≤ I.center) : g t = 0 := by
  by_contra h
  exact (not_lt_of_ge ht) (hs (subset_tsupport g h)).1

/-- The translated radial formula agrees with the scalar label's position
and velocity at the physical Cauchy mark. -/
theorem scalarRadialWave_at_mark (c : Constants) (H : Harmonics) (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Set.Ioo I.center I.B) (p : Space3) :
    let y := energyData c (scalarMonopoleLabel H I hg hs)
    scalarRadialWave H I g 0 ‖p‖ = position y sc p ∧
      deriv (fun t => scalarRadialWave H I g t ‖p‖) 0 = velocity y sc p := by
  dsimp only
  obtain ⟨hq, hp⟩ := (scalarMonopoleLabel_data c H I hg hs).2.2.1 p
  have hn : 0 ≤ ‖p‖ := norm_nonneg _
  have h₀ : (2 * I.center + ‖p‖ - 0) / 2 = I.center + ‖p‖ / 2 := by ring
  have h₁ : (2 * I.center - ‖p‖ - 0) / 2 ≤ I.center := by linarith
  have hg₁ := zero_below_center I hs h₁
  have h'g₁ := zero_below_center I (tsupport_deriv_subset.trans hs) h₁
  refine ⟨by rw [scalarRadialWave, h₀, hg₁, sub_zero, hq], ?_⟩
  have derivArg (a : ℝ) : HasDerivAt (fun t : ℝ => (a - t) / 2) (-1 / 2) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) a).sub (hasDerivAt_id' 0)).div_const 2
  have derivShift (a : ℝ) : HasDerivAt (fun t : ℝ => g ((a - t) / 2))
      (deriv g ((a - 0) / 2) * (-1 / 2)) 0 :=
    ((hg.differentiable (by simp) _).hasDerivAt.comp 0 (derivArg a))
  have he := ((derivShift (2 * I.center + ‖p‖)).sub
    (derivShift (2 * I.center - ‖p‖))).div_const ‖p‖
  have hD : HasDerivAt (fun t => scalarRadialWave H I g t ‖p‖) _ 0 :=
    he.const_mul (H.atMode scalarMonopoleMode 0)
  rw [hD.deriv, hp, h₀, h'g₁]
  ring

/-- On each positive radius the radial formula restricted to the flat cone
is exactly the target scalar harmonic, including its normalization. -/
theorem scalarRadialWave_cone (H : Harmonics) (I : Band) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ Set.Ioo I.center I.B) {r : ℝ} (hr : 0 < r) (j : ModeIndex) :
    r * readScalar H j (fun _ => scalarRadialWave H I g (2 * I.center - r) r) =
      if j.degree = 0 ∧ j.component.val = 0 then g r else 0 := by
  have hc : 0 ≤ I.center := by linarith [I.inside.1, I.inside.2]
  have harg₁ : (2 * I.center + r - (2 * I.center - r)) / 2 = r := by ring
  have harg₂ : (2 * I.center - r - (2 * I.center - r)) / 2 = 0 := by ring
  rw [scalarRadialWave, harg₁, harg₂, zero_below_center I hs hc, sub_zero]
  have he : readScalar H j (fun _ => H.atMode scalarMonopoleMode 0 * (g r / r)) =
      (g r / r) * ∫ n : Angle, H.atMode scalarMonopoleMode n.val * H.atMode j n.val ∂solid := by
    rw [readScalar, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by dsimp only; rw [degreeZero_harmonic_eq H n.val]; ring
  rw [he]
  have horth := H.orthogonal 0 j.degree scalarMonopoleMode.component j.component
  change (∫ n : Angle, H.atMode scalarMonopoleMode n.val * H.atMode j n.val ∂solid) =
    if 0 = j.degree ∧ 0 = j.component.val then 1 else 0 at horth
  rw [horth]
  by_cases hj : j.degree = 0 ∧ j.component.val = 0
  · rw [ite_eq_left hj, ite_eq_left ⟨hj.1.symm, hj.2.symm⟩, mul_one, mul_div_cancel₀ _ hr.ne']
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj ⟨h.1.symm, h.2.symm⟩), mul_zero, mul_zero]

private theorem position_real_smul (a : ℝ) (v : Amp) (i : Component) (p : Space3) :
    position (a • v) i p = a * position v i p := by
  have h (k : Space3) :
      (((a • v) k i + realMate (a • v) k i) / (Real.sqrt 2 * ‖k‖ : ℝ)) =
        (a : ℂ) * ((v k i + realMate v k i) / (Real.sqrt 2 * ‖k‖ : ℝ)) := by
    simp only [Pi.smul_apply, Complex.real_smul, realMate, map_mul, Complex.conj_ofReal]
    ring
  simp only [position, inverseReal, h, mul_left_comm _ (a : ℂ), integral_const_mul,
    Complex.re_ofReal_mul]
  ring

private theorem annular_free_scalar_continuous (c : Constants) {z : Amp} (hz : Annular z) :
    Continuous (fun p : Four => position (freeFlight p.1 (toEnergy c z)) sc p.2) := by
  obtain ⟨_, hs, a, b, ha, _, hzero⟩ := hz
  let y := toEnergy c z
  have hy : Continuous (fun k => y k sc) := by
    have h : Continuous (fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖) : ℂ)) := by fun_prop
    exact h.mul (hs sc 0).continuous
  have hyzero (k : Space3) (hk : ‖k‖ ∉ Set.Icc a b) : y k sc = 0 := by
    simp [y, toEnergy, weightedAmp, hzero k hk]
  let q (k : Space3) := (Real.sqrt 2 * ‖k‖ : ℝ)
  let bound (k : Space3) := (‖y k sc‖ + ‖y (-k) sc‖) / q k
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hq_pos (k : Space3) (hk : k ≠ 0) : 0 < q k :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (norm_pos_iff.mpr hk)
  have hbound : Continuous bound := by
    apply continuous_iff_continuousAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      have hloc : bound =ᶠ[𝓝 (0 : Space3)] (fun _ => 0) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with k hk
        have hn : ‖k‖ < a := mem_ball_zero_iff.mp hk
        have hne : ‖k‖ ∉ Set.Icc a b := fun h => hn.not_ge h.1
        have hne' : ‖-k‖ ∉ Set.Icc a b := by simpa using hne
        simp [bound, hyzero k hne, hyzero (-k) hne']
      exact continuousAt_const.congr hloc.symm
    · exact ((hy.norm.add ((hy.comp continuous_neg).norm)).continuousAt.div hq.continuousAt
        (hq_pos k hk).ne')
  have hbound_int : Integrable bound := by
    apply hbound.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
    intro k hk
    have hn : b < ‖k‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hk
    have hne : ‖k‖ ∉ Set.Icc a b := fun h => hn.not_ge h.2
    have hne' : ‖-k‖ ∉ Set.Icc a b := by simpa using hne
    simp [bound, hyzero k hne, hyzero (-k) hne']
  let F (p : Four) (k : Space3) := cis ⟪k,p.2⟫_ℝ *
    ((freeFlight p.1 y k sc + realMate (freeFlight p.1 y) k sc) / (q k : ℂ))
  have hmeas (p : Four) : AEStronglyMeasurable (F p) (volume : Measure Space3) := by
    have ht : Continuous (fun k : Space3 => freeFlight p.1 y k sc) := by
      unfold freeFlight
      exact (by fun_prop : Continuous (fun k : Space3 => Complex.exp (-Complex.I * (p.1 * ‖k‖ : ℝ)))).mul hy
    have hm : Continuous (fun k : Space3 => realMate (freeFlight p.1 y) k sc) :=
      Complex.continuous_conj.comp (ht.comp continuous_neg)
    have hcis : Continuous (fun k : Space3 => cis ⟪k,p.2⟫_ℝ) := by unfold cis; fun_prop
    exact (hcis.measurable.mul ((ht.add hm).measurable.div
      (Complex.continuous_ofReal.comp hq).measurable)).aestronglyMeasurable
  have hflight (t : ℝ) (k : Space3) : ‖freeFlight t y k sc‖ = ‖y k sc‖ := by
    rw [freeFlight, norm_mul, neg_mul, ← mul_neg, ← Complex.ofReal_neg,
      Complex.norm_exp_I_mul_ofReal, one_mul]
  have hle (p : Four) (k : Space3) : ‖F p k‖ ≤ bound k := by
    have hq_nonneg : 0 ≤ q k := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    simp only [F, cis, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq_nonneg, bound]
    apply div_le_div_of_nonneg_right _ hq_nonneg
    refine (norm_add_le _ _).trans_eq ?_
    rw [realMate, Complex.norm_conj, hflight, hflight]
  have hFc (k : Space3) : Continuous (fun p => F p k) := by
    dsimp [F, realMate, freeFlight, cis]
    fun_prop
  have hI : Continuous (fun p : Four => ∫ k, F p k) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hmeas)
      (Eventually.of_forall fun p' => ae_of_all _ (hle p')) hbound_int
    exact ae_of_all _ fun k => (hFc k).continuousAt
  exact continuous_const.mul (Complex.continuous_re.comp hI)

private theorem continuousAt_matched_ray {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (n : Angle) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun a => U a n.val t) 0 := by
  obtain ⟨_, _, _, h⟩ := hU.2.1
  obtain ⟨ε, hε, hreg, _⟩ := h (t + 1) (by linarith)
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hslice : ContinuousOn (fun a => U a n.val t) (Set.Ioo (-ε) ε) := by
    have hpair : Continuous (fun a : ℝ => (a, n.val, t)) := by fun_prop
    exact (hreg 0).2.1.continuousOn.comp hpair.continuousOn
      (fun a ha => ⟨ha, show 0 < ‖n.val‖ from hn.symm ▸ zero_lt_one,
        ⟨ht.le, le_add_of_nonneg_right zero_le_one⟩⟩)
  exact hslice.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)

private theorem hasDerivAt_mul_at_zero {F : ℝ → ℝ} (hF : ContinuousAt F 0) :
    HasDerivAt (fun a => a * F a) (F 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Tendsto.congr' _ (hF.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := by simpa using ha
  simp [smul_eq_mul, ha']

/-- The scalar free trace on the undeformed cone from the physical mark. -/
def flatScalarTrace (c : Constants) (H : Harmonics) (I : Band) (z : Amp) (t : ℝ) : ℝ :=
  t * readScalar H scalarMonopoleMode (fun n =>
    position (freeFlight (2 * I.center - t) (toEnergy c z)) sc (t • n))

/-- The scalar first variation on any matched family agrees with the free
scalar trace evaluated on the undeformed cone. -/
theorem flatScalarTrace_eq_profile {c : Constants} {H : Harmonics} {I : Band} {z : Amp}
    (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    {t : ℝ} (ht : 0 < t) :
    Canonical.FlatCone.profile c H z U scalarMonopoleMode t = flatScalarTrace c H I z t := by
  have hmode : scalarMonopoleMode.type = .scalar := rfl
  simp only [Canonical.FlatCone.profile, transformShape, variationTrace, hmode, ite_true, flatScalarTrace]
  congr 1
  unfold readScalar
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    have hc := (annular_free_scalar_continuous c hz).continuousAt.comp (continuousAt_matched_ray hU n ht)
    have hD := (hasDerivAt_mul_at_zero hc).deriv
    simp only [Function.comp_apply] at hD
    have hpoint : U 0 n.val t = (2 * I.center - t, t • n.val) := by
      rw [hU.1]
      change (2 * I.center + t * (-1), 0 + t • n.val) = _
      simp [sub_eq_add_neg]
    dsimp only
    simp_rw [scalarPath, Canonical.FlatCone.wave, position_real_smul]
    rw [hD, hpoint]

private theorem flatScalarTrace_deriv_eq_profile {c : Constants} {H : Harmonics} {I : Band} {z : Amp}
    (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    {t : ℝ} (ht : 0 < t) :
    deriv (Canonical.FlatCone.profile c H z U scalarMonopoleMode) t = deriv (flatScalarTrace c H I z) t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact flatScalarTrace_eq_profile hz hU hs

/-- The scalar monopole uses only the degree-zero scalar flux on the matched
free rays. This is the integral identity required for admission of the label. -/
def ScalarMonopoleFlux (c : Constants) (H : Harmonics) (I : Band) (g : ℝ → ℝ) (f : Amp) : Prop :=
  ∀ z, Annular z →
    (∫ t in Set.Ioi 0, deriv (flatScalarTrace c H I z) t * g t) =
      c.hbar * (pairAmp z f).im

private theorem hasSum_scalarMonopole_flux {c : Constants} {H : Harmonics} {I : Band} {z : Amp}
    (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) (g : ℝ → ℝ) :
    HasSum (fun j => ∫ t in Set.Ioi 0, deriv (Canonical.FlatCone.profile c H z U j) t *
      transformShape (scalarMonopole g) j t)
      (∫ t in Set.Ioi 0, deriv (flatScalarTrace c H I z) t * g t) := by
  rw [transformShape_scalarMonopole]
  have he : (∫ t in Set.Ioi 0, deriv (flatScalarTrace c H I z) t * g t) =
      ∫ t in Set.Ioi 0, deriv (Canonical.FlatCone.profile c H z U scalarMonopoleMode) t * g t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact congrArg (fun v => v * g t) (flatScalarTrace_deriv_eq_profile (H := H) hz hU ht).symm
  rw [he]
  let f := fun j => ∫ t in Set.Ioi 0,
    deriv (Canonical.FlatCone.profile c H z U j) t * scalarMonopole g j t
  have hz' : ∀ j ≠ scalarMonopoleMode, f j = 0 := by
    intro j hj
    simp [f, scalarMonopole, hj]
  simpa only [f, scalarMonopole_at_mode] using hasSum_single scalarMonopoleMode hz'

open Canonical.Null in
/-- For every band-smooth scalar monopole, the certified test has the
degree-zero flux pairing on the undeformed cone. -/
theorem scalarMonopoleFlux_inverse {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {H : Harmonics} {I : Band} (B : FlatInverse e H I) {g : ℝ → ℝ}
    (hY : smoothList (scalarMonopole g) I.range) :
    ScalarMonopoleFlux c H I g (B.test (scalarMonopole g)) := by
  intro z hz
  obtain ⟨U, hU, hB⟩ := B.duality z hz
  exact (hasSum_scalarMonopole_flux hz hU g).unique (hB _ hY).2

open Canonical.Null in
/-- A normalized scalar monopole is admitted once the scalar full-ray
identity is supplied for its compact Cauchy label. -/
theorem scalarMonopole_admitted {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {H : Harmonics} {I : Band} (B : FlatInverse e H I) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Set.Ioo I.center I.B)
    (hY : smoothList (scalarMonopole g) I.range)
    (hflux : ScalarMonopoleFlux c H I g (amplitude c.hbar (scalarMonopoleLabel H I hg hs))) :
    B.test (scalarMonopole g) =ᵐ[volume] amplitude c.hbar (scalarMonopoleLabel H I hg hs) ∧
      B.Admitted (scalarMonopole g) := by
  have h := scalarMonopoleLabel_data c H I hg hs
  apply flatInverse_admitted_of_flux B hY h.1 h.2.1
  intro z hz U hU
  rw [← hflux z hz]
  exact hasSum_scalarMonopole_flux hz hU g

open Canonical.Null in
/-- The sharp-slope existence clause follows at every positive thickness
from the scalar full-ray identity for the normalized radial labels. -/
theorem normalized_admitted_scalar_monopole {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    {d M : ℝ} (hd : 0 < d) (hM : 0 < M)
    (hflux : ∀ (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Set.Ioo I.center I.B),
      layer I d M (scalarMonopole g) →
        ScalarMonopoleFlux c H I g (amplitude c.hbar (scalarMonopoleLabel H I hg hs))) :
    ∃ Y, layer I d M Y ∧ B.Admitted Y ∧ Canonical.FlatCone.monopole Y := by
  obtain ⟨g, _, hg, _, hgs, hs, hY, hm⟩ := normalized_scalar_monopole I hd hM
  exact ⟨scalarMonopole g, hY,
    (scalarMonopole_admitted B hg (hgs.trans hs) hY.1 (hflux g hg (hgs.trans hs) hY)).2, hm⟩

end QG.Scalar.Laboratory
