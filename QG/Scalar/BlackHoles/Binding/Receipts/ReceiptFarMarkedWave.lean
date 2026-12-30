import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarSpatial
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFrame
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMenu
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarWickSymbol
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The actual scalar receipt packets in crossing momentum and their spatial Fourier bounds. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null
open scoped Classical ComplexConjugate ContDiff FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Binding.ReceiptFarMarkedWave

open QG.Recognition (wave)
open ReceiptFarSpatial (radialDensity uniform_fourier_bound)

/-- The unmodulated scalar coefficient in Cartesian crossing momentum. -/
def profile (H : Harmonics) (m : ModeIndex) (G : BandPackets) (k : Space3) : ℂ :=
  (G.g ‖k‖ * H.atMode m (‖k‖⁻¹ • k) / ‖k‖ : ℝ)

/-- The two crossing waves for a receipt address. The positive phase belongs to the
conjugate momentum reflection. -/
def row (H : Harmonics) (m : ModeIndex) (G : BandPackets) (τ : ℝ) (reflected : Bool) :
    Space3 → ℂ :=
  if reflected then ReceiptFarSpatial.marked τ (profile H m G ∘ Neg.neg) else ReceiptFarSpatial.marked (-τ) (profile H m G)

/-- Read the scalar coordinate and undo the unitary change from crossing to lab momentum. -/
def crossingScalar (L : ℝ) (f : Amp) (k : Space3) : ℂ :=
  f (L⁻¹ • k) sc / (L ^ (3/2 : ℝ) : ℝ)

private theorem length_pos (c : Constants) {R : ℝ} (hR : 0 < R) : 0 < length c R :=
  mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))

private theorem crossingScalar_dilate {L : ℝ} (hL : 0 < L) (f : Amp) (k : Space3) :
    crossingScalar L (dilate L f) k = f k sc := by
  unfold crossingScalar dilate
  rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hpow := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hL (3/2)))
  exact mul_div_cancel_left₀ _ hpow

private theorem row_mode (H : Harmonics) (m : ModeIndex) (G : BandPackets) (j : ℕ)
    (hm : m.type = .scalar) (k : Space3) :
    mode H m (bandWave G j) k sc = row H m G (j * G.sep) false k := by
  simp only [mode, angularFiber, hm, ite_true, sc, Sum.elim_inr, row, Bool.false_eq_true,
    ite_false, ReceiptFarSpatial.marked, profile, bandWave, wave, cis, Complex.ofReal_div, Complex.ofReal_mul]
  have he : Complex.I * (↑(-‖k‖) * ↑(j : ℝ) * ↑G.sep) =
      Complex.I * (↑(-(↑j * G.sep) * ‖k‖) : ℂ) := by push_cast; ring
  rw [he]
  push_cast
  ring_nf

private theorem row_reflect (H : Harmonics) (m : ModeIndex) (G : BandPackets) (τ : ℝ)
    (k : Space3) : conj (row H m G τ false (-k)) = row H m G τ true k := by
  simp only [row, Bool.false_eq_true, ite_false, ite_true, ReceiptFarSpatial.marked, norm_neg, comp_apply, profile,
    map_mul, Complex.conj_ofReal, wave, ← Complex.exp_conj, Complex.conj_I]
  push_cast
  ring_nf

/-- The literal canonical scalar packet and its real mate read as the two crossing waves. -/
theorem packet_crossing {F : Barrier} {s : Span F} {R T a b : ℝ} (l : Catch s R T a b)
    (c : Constants) (H : Harmonics) (hR : 0 < R) (i : Fin l.count)
    (hm : (s.tags (l.address i).1).type = .scalar) (k : Space3) :
    let G := s.g (l.address i).1
    let m := s.tags (l.address i).1
    let τ := (l.address i).2 * G.sep
    crossingScalar (length c R) (l.packet c H i) k = row H m G τ false k ∧
      crossingScalar (length c R) (realMate (l.packet c H i)) k = row H m G τ true k := by
  have h (p : Space3) : crossingScalar (length c R) (l.packet c H i) p =
      row H (s.tags (l.address i).1) (s.g (l.address i).1)
        ((l.address i).2 * (s.g (l.address i).1).sep) false p := by
    rw [Catch.packet, crossingScalar_dilate (length_pos c hR)]
    exact row_mode _ _ _ _ hm _
  refine ⟨h k, ?_⟩
  rw [← row_reflect, ← h]
  simp [crossingScalar, realMate, smul_neg, map_div₀]

/-- Both real white quadratures are the exact sum of the addressed packet and its mate,
with the scalar rotation and the quadrature coefficient left explicit. -/
theorem packet_whiteAxis_crossing {F : Barrier} {s : Span F} {R T a b : ℝ} (l : Catch s R T a b)
    (c : Constants) (H : Harmonics) (hR : 0 < R) (i : Fin l.count)
    (hm : (s.tags (l.address i).1).type = .scalar) (α : ℂ) (k : Space3) :
    let G := s.g (l.address i).1
    let m := s.tags (l.address i).1
    let τ := (l.address i).2 * G.sep
    crossingScalar (length c R) (whiteAxis (α • l.packet c H i)) k =
      -(α * row H m G τ false k + conj α * row H m G τ true k) := by
  obtain ⟨hrow, hmate⟩ := packet_crossing l c H hR i hm k
  dsimp only at hrow hmate ⊢
  rw [← hrow, ← hmate]
  simp [crossingScalar, whiteAxis, realMate, map_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem packetEnvelope_smooth (G : BandPackets) : ContDiff ℝ ∞ G.g := by
  have h : ContDiff ℝ ∞ (fun r => (G.g r : ℂ)) := contDiff_infty.mpr G.positive.2.1
  have he : ((Complex.reCLM : ℂ → ℝ) ∘ fun r => (G.g r : ℂ)) = G.g := funext fun _ => rfl
  rw [← he]
  exact Complex.reCLM.contDiff.comp h

private theorem profile_smooth {a b : ℝ} (ha : 0 < a) (H : Harmonics) (m : ModeIndex)
    (G : BandPackets) (hs : tsupport G.g ⊆ Icc a b) : ContDiff ℝ ∞ (profile H m G) := by
  refine contDiff_iff_contDiffAt.mpr fun k => ?_
  by_cases hk : k = 0
  · subst k
    have hz : profile H m G =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with p hp
      have hg : G.g ‖p‖ = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
        (not_le_of_gt (mem_ball_zero_iff.mp hp)) (hs h).1)
      simp [profile, hg]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · have hn := contDiffAt_norm (𝕜 := ℝ) hk (n := ∞)
    have hG := packetEnvelope_smooth G
    have hH : ContDiff ℝ ∞ (H.atMode m) := contDiff_infty.mpr (H.smooth m.degree m.component)
    have hnrm : ContDiffAt ℝ ∞ (fun p : Space3 => ‖p‖⁻¹ • p) k :=
      (hn.inv (norm_ne_zero_iff.mpr hk)).smul contDiffAt_id
    have hY : ContDiffAt ℝ ∞ (fun p : Space3 => H.atMode m (‖p‖⁻¹ • p)) k :=
      hH.contDiffAt.comp k hnrm
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp k
      (((hG.contDiffAt.comp k hn).mul hY).div hn (norm_ne_zero_iff.mpr hk))

private theorem profile_support {a b : ℝ} (H : Harmonics) (m : ModeIndex) (G : BandPackets)
    (hs : tsupport G.g ⊆ Icc a b) (k : Space3) (hk : ‖k‖ ∉ Icc a b) : profile H m G k = 0 := by
  have hz : G.g ‖k‖ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hk (hs h))
  simp [profile, hz]

private theorem profile_neg (H : Harmonics) (m : ModeIndex) (G : BandPackets) (k : Space3) :
    profile H m G (-k) = ((-1 : ℝ) ^ m.degree : ℝ) * profile H m G k := by
  simp only [profile, norm_neg, smul_neg, ← neg_one_smul ℝ (‖k‖⁻¹ • k), Harmonics.atMode,
    H.homogeneous, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]
  ring

/-- The actual occupied band of a canonical packet controls its unmodulated profile. -/
theorem occupiedBand_support {F : Barrier} (s : Span F) (i : Fin s.n) :
    tsupport (s.g i).g ⊆ Icc (s.edges i).A (s.edges i).B :=
  (s.supports i).1.trans (closure_minimal Ioo_subset_Icc_self isClosed_Icc)

/-- Every canonical receipt address in a fixed interior window has crossing travel phase
at least `(T - b) * R²`. This applies to both launches using the actual address law. -/
theorem travel_lower {F : Barrier} {s : Span F} {R T a b : ℝ} (l : Catch s R T a b)
    (hR : 0 < R) (i : Fin l.count) :
    (T - b) * R ^ 2 ≤ (l.address i).2 * (s.g (l.address i).1).sep := by
  have h := (l.all (l.address i).1 (l.address i).2).mp ⟨i, rfl⟩
  have h' : T - b ≤ (l.address i).2 * (s.g (l.address i).1).sep / R ^ 2 := by linarith [h.2]
  exact (le_div_iff₀ (sq_pos_of_pos hR)).mp h'

/-- The radial density includes the Cartesian Jacobian. Its remaining radial factor
is exactly `r * g r`, including in the zero extension. -/
theorem radialDensity_profile {a b : ℝ} (ha : 0 < a) (H : Harmonics) (m : ModeIndex) (G : BandPackets)
    (hs : tsupport G.g ⊆ Icc a b) {u : Space3} (hu : ‖u‖ = 1) (r : ℝ) :
    radialDensity (profile H m G) u r = (r * G.g r * H.atMode m u : ℝ) := by
  by_cases hr : 0 < r
  · rw [radialDensity, ite_eq_left hr, profile, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    have hc := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
    push_cast
    ring
  · have hz : G.g r = 0 := image_eq_zero_of_notMem_tsupport (fun h => hr (ha.trans_le (hs h).1))
    simp [radialDensity, hr, hz]

/-- The amplitude and derivative costs used by the near and far Fourier estimates. -/
structure ProfileBounds (H : Harmonics) (m : ModeIndex) (G : BandPackets) (a b : ℝ) where
  value : ℝ
  gradient : ℝ
  radial : ℕ → ℝ
  value_nonneg : 0 ≤ value
  gradient_nonneg : 0 ≤ gradient
  radial_nonneg : ∀ n, 0 ≤ radial n
  value_le : ∀ k, ‖k‖ ∈ Icc a b → ‖profile H m G k‖ ≤ value
  gradient_le : ∀ k, ‖k‖ ∈ Icc a b → ‖fderiv ℝ (profile H m G) k‖ ≤ gradient
  radial_le : ∀ u : Space3, ‖u‖ = 1 → ∀ n, ∀ r ∈ Icc a b,
    ‖iteratedDeriv n (radialDensity (profile H m G) u) r‖ ≤ radial n

/-- The constant is explicit in the physical endpoints and the first derivative costs. -/
def ProfileBounds.fourierCost {H : Harmonics} {m : ModeIndex} {G : BandPackets} {a b : ℝ}
    (D : ProfileBounds H m G a b) : ℝ :=
  max (32 * Real.pi ^ 2 * (b - a) * (D.radial 0 + D.radial 1))
    ((b - a) * b ^ 2 * (2 * D.value + 2 * (b * D.gradient) * Real.pi) * (4 * Real.pi / a))

private theorem ProfileBounds.fourierCost_nonneg {H : Harmonics} {m : ModeIndex} {G : BandPackets}
    {a b : ℝ} (D : ProfileBounds H m G a b) (hab : a ≤ b) : 0 ≤ D.fourierCost :=
  (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
      (add_nonneg (D.radial_nonneg 0) (D.radial_nonneg 1))).trans (le_max_left _ _)

private theorem compact_bound {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Continuous f) : ∃ B ≥ 0, ∀ x ∈ K, f x ≤ B := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC (mem_image_of_mem f hx)).trans (le_max_left _ _)⟩

/-- All required derivative bounds exist at fixed band and harmonic, independently of
packet address, travel date, and spatial shift. -/
theorem exists_profileBounds {a b : ℝ} (ha : 0 < a) (H : Harmonics) (m : ModeIndex) (G : BandPackets)
    (hs : tsupport G.g ⊆ Icc a b) : Nonempty (ProfileBounds H m G a b) := by
  have hK : IsCompact ((fun k : Space3 => ‖k‖) ⁻¹' Icc a b) := by
    apply (isCompact_closedBall (0 : Space3) b).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    exact fun k hk => mem_closedBall_zero_iff.mpr hk.2
  have hf := profile_smooth ha H m G hs
  obtain ⟨B₀, h₀, hb₀⟩ := compact_bound hK hf.continuous.norm
  obtain ⟨B₁, h₁, hb₁⟩ := compact_bound hK (hf.continuous_fderiv (by simp)).norm
  let F (r : ℝ) : ℂ := (r * G.g r : ℝ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp
    (contDiff_id.mul (packetEnvelope_smooth G))
  have hH : Continuous (H.atMode m) := (H.smooth m.degree m.component 0).continuous
  choose B hB hrad using fun n => compact_bound (isCompact_Icc.prod (isCompact_sphere (0 : Space3) 1))
    (((hF.continuous_iteratedDeriv n (by simp)).comp continuous_fst).norm.mul
      ((hH.comp continuous_snd).norm)) (K := Icc a b ×ˢ Metric.sphere (0 : Space3) 1)
  refine ⟨⟨B₀, B₁, B, h₀, h₁, hB, hb₀, hb₁, ?_⟩⟩
  intro u hu n r hr
  have he : radialDensity (profile H m G) u = fun t => F t * (H.atMode m u : ℂ) := by
    funext t
    rw [radialDensity_profile ha H m G hs hu]
    exact Complex.ofReal_mul _ _
  rw [he, iteratedDeriv_mul_const_field, norm_mul, Complex.norm_real]
  exact hrad n (r, u) ⟨hr, mem_sphere_zero_iff_norm.mpr hu⟩

/-- A crossing-space translation is multiplication by the Fourier character in momentum. -/
def translate (y : Space3) (f : Space3 → ℂ) (k : Space3) : ℂ :=
  wave (2 * Real.pi) ⟪k, y⟫_ℝ * f k

/-- The spatial Fourier supremum is invariant under every common marked translation. -/
theorem fourier_translate (y : Space3) (f : Space3 → ℂ) (x : Space3) :
    𝓕 (translate y f) x = 𝓕 f (x - y) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  apply integral_congr_ae
  apply ae_of_all
  intro k
  simp only [smul_eq_mul, translate, wave, ← mul_assoc, ← Complex.exp_add, inner_sub_right]
  congr 2
  push_cast
  ring

private theorem fourier_const_mul (z : ℂ) (f : Space3 → ℂ) (x : Space3) :
    𝓕 (fun k => z * f k) x = z * 𝓕 f x := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun k => by simp only [smul_eq_mul]; ring)

/-- The phase and reflection preserve the occupied annulus. -/
theorem row_support {a b : ℝ} (H : Harmonics) (m : ModeIndex) (G : BandPackets)
    (hs : tsupport G.g ⊆ Icc a b) (τ : ℝ) (reflected : Bool) (k : Space3) (hk : ‖k‖ ∉ Icc a b) :
    row H m G τ reflected k = 0 := by
  cases reflected
  · simp [row, ReceiptFarSpatial.marked, profile_support H m G hs k hk]
  · simp [row, ReceiptFarSpatial.marked, profile_support H m G hs (-k) (by simpa only [norm_neg] using hk)]

/-- The occupied crossing band transports back to the literal lab scalar packet and its mate
with physical frequency `‖p‖` and crossing frequency `length c R * ‖p‖`. -/
theorem packet_lab_occupiedBand {F : Barrier} {s : Span F} {R T a b : ℝ} (l : Catch s R T a b)
    (c : Constants) (H : Harmonics) (hR : 0 < R) (i : Fin l.count)
    (hm : (s.tags (l.address i).1).type = .scalar) (p : Space3)
    (hp : length c R * ‖p‖ ∉ Icc (s.edges (l.address i).1).A (s.edges (l.address i).1).B) :
    l.packet c H i p sc = 0 ∧ realMate (l.packet c H i) p sc = 0 := by
  let j := (l.address i).1
  let k := length c R • p
  have hL := length_pos c hR
  have hk : ‖k‖ ∉ Icc (s.edges j).A (s.edges j).B := by
    simpa only [k, norm_smul, Real.norm_of_nonneg hL.le] using hp
  obtain ⟨hu, hv⟩ := packet_crossing l c H hR i hm k
  rw [row_support _ _ _ (occupiedBand_support s j) _ _ _ hk] at hu hv
  have hpull : (length c R)⁻¹ • k = p := by
    dsimp only [k]
    rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  have hn : (↑((length c R) ^ (3/2 : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hL _))
  simpa only [crossingScalar, hpull, div_eq_zero_iff, hn, or_false] using And.intro hu hv

/-- The same spatial Fourier bound holds for either sign of the travel phase and every shift. -/
theorem row_fourier_bound {a b τ : ℝ} (ha : 0 < a) (hab : a ≤ b) (H : Harmonics) (m : ModeIndex)
    (G : BandPackets) (hs : tsupport G.g ⊆ Icc a b) (D : ProfileBounds H m G a b) (hτ : 0 < τ)
    (reflected : Bool) (y x : Space3) :
    ‖𝓕 (translate y (row H m G τ reflected)) x‖ ≤ D.fourierCost / τ := by
  rw [fourier_translate]
  have hb {t : ℝ} (ht : t ≠ 0) := uniform_fourier_bound ha hab D.value_nonneg D.gradient_nonneg
    (profile_smooth ha H m G hs) (profile_support H m G hs) D.value_le D.gradient_le
    D.radial D.radial_nonneg D.radial_le ht (x - y)
  cases reflected
  · simpa [row, ProfileBounds.fourierCost, abs_of_pos hτ] using hb (neg_ne_zero.mpr hτ.ne')
  · have he : row H m G τ true = fun k => (-1 : ℂ) ^ m.degree *
        ReceiptFarSpatial.marked τ (profile H m G) k := by
      funext k
      simp only [row, ite_true, ReceiptFarSpatial.marked, comp_apply, profile_neg,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    rw [he, fourier_const_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    simpa only [abs_of_pos hτ, ProfileBounds.fourierCost] using hb hτ.ne'

private theorem band_pos (band : Band) : 0 < band.A := sub_pos.mpr band.inside.2

private theorem band_order (band : Band) : band.A ≤ band.B := by
  unfold Band.A Band.B
  linarith [band.inside.1]

private theorem marked_smooth {a b : ℝ} (ha : 0 < a) {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ k, ‖k‖ ∉ Icc a b → f k = 0) (t : ℝ) : ContDiff ℝ ∞ (ReceiptFarSpatial.marked t f) := by
  refine contDiff_iff_contDiffAt.mpr fun k => ?_
  by_cases hk : k = 0
  · subst k
    have hz : ReceiptFarSpatial.marked t f =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with p hp
      have hn : ‖p‖ ∉ Icc a b := fun h => (not_le_of_gt (mem_ball_zero_iff.mp hp)) h.1
      simp [ReceiptFarSpatial.marked, hs _ hn]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · have hn := contDiffAt_norm (𝕜 := ℝ) hk (n := ∞)
    have hphase : ContDiff ℝ ∞ (wave t) := by
      unfold wave
      have ht : ContDiff ℝ ∞ (fun r : ℝ => t * r) := by fun_prop
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ht)).cexp
    exact (hphase.contDiffAt.comp k hn).mul hf.contDiffAt

private theorem row_smooth {a b : ℝ} (ha : 0 < a) (H : Harmonics) (m : ModeIndex) (G : BandPackets)
    (hs : tsupport G.g ⊆ Icc a b) (τ : ℝ) (reflected : Bool) : ContDiff ℝ ∞ (row H m G τ reflected) := by
  have hf := profile_smooth ha H m G hs
  cases reflected
  · exact marked_smooth ha hf (profile_support H m G hs) (-τ)
  · exact marked_smooth ha (hf.comp contDiff_id.neg)
      (fun k hk => profile_support H m G hs (-k) (by simpa only [norm_neg] using hk)) τ

/-- Each translated packet and its mate provide a literal Schwartz input, with the same
occupied annulus as the unshifted packet. -/
theorem exists_rowSchwartz {a b : ℝ} (ha : 0 < a) (H : Harmonics) (m : ModeIndex) (G : BandPackets)
    (hs : tsupport G.g ⊆ Icc a b) (τ : ℝ) (reflected : Bool) (y : Space3) :
    ∃ w : 𝓢(Space3, ℂ), ⇑w = translate y (row H m G τ reflected) := by
  let f := translate y (row H m G τ reflected)
  have hf : ContDiff ℝ ∞ f := by
    have hl : ContDiff ℝ ∞ (fun k : Space3 => ⟪k, y⟫_ℝ) := by
      have he : (fun k : Space3 => ⟪k, y⟫_ℝ) = ⇑(innerSL ℝ y) := by
        funext k
        exact real_inner_comm y k
      rw [he]
      exact (innerSL ℝ y).contDiff
    have ht := (contDiff_const (c := 2 * Real.pi)).mul hl
    have hphase : ContDiff ℝ ∞ (fun k : Space3 => wave (2 * Real.pi) ⟪k, y⟫_ℝ) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ht)).cexp
    exact hphase.mul (row_smooth ha H m G hs τ reflected)
  have hc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
    (fun k hk => by
      have hn : ‖k‖ ∉ Icc a b := fun h => hk (mem_closedBall_zero_iff.mpr h.2)
      simp [f, translate, row_support H m G hs τ reflected k hn])
  exact ⟨hc.toSchwartzMap hf, rfl⟩

/-- A lab modulation `cis (-⟪X,p⟫)` is a crossing translation with displacement
`-(2π L)⁻¹ X` in the Fourier convention of `ReceiptFarSpatial`. -/
theorem crossingScalar_modulate {L : ℝ} (hL : 0 < L) (X : Space3) (f : Amp) (k : Space3) :
    crossingScalar L (fun p i => cis (-⟪X, p⟫_ℝ) * f p i) k =
      translate (-((2 * Real.pi * L)⁻¹ • X)) (crossingScalar L f) k := by
  simp only [crossingScalar, translate, wave, cis, inner_neg_right,
    real_inner_smul_right, ← real_inner_comm X k, ← mul_div_assoc]
  have hπ := Real.pi_ne_zero
  have hphase : -(L⁻¹ * ⟪k, X⟫_ℝ) = 2 * Real.pi * -((2 * Real.pi * L)⁻¹ * ⟪k, X⟫_ℝ) := by
    field_simp [hπ, hL.ne']
  rw [hphase]

/-- A translated physical scalar white axis, for either quadrature, is a Schwartz wave
with the Fourier bound obtained from the literal time address and occupied band. -/
theorem packet_white_fourier_at_date {F : Barrier} {s : Span F} {R T a b : ℝ} (l : Catch s R T a b)
    (c : Constants) (H : Harmonics) (hR : 0 < R) (hdate : b < T) (i : Fin l.count)
    (hm : (s.tags (l.address i).1).type = .scalar)
    (D : ProfileBounds H (s.tags (l.address i).1) (s.g (l.address i).1)
      (s.edges (l.address i).1).A (s.edges (l.address i).1).B) (α : ℂ) (y : Space3) :
    ∃ w : 𝓢(Space3, ℂ),
      ⇑w = translate y (crossingScalar (length c R) (whiteAxis (α • l.packet c H i))) ∧
      (∀ k, ‖k‖ ∉ Icc (s.edges (l.address i).1).A (s.edges (l.address i).1).B → w k = 0) ∧
      ∀ x, ‖(𝓕 w) x‖ ≤ 2 * ‖α‖ * D.fourierCost / ((T - b) * R ^ 2) := by
  let j := (l.address i).1
  let τ := (l.address i).2 * (s.g j).sep
  let m := s.tags j
  let G := s.g j
  have hgap : 0 < (T - b) * R ^ 2 := mul_pos (sub_pos.mpr hdate) (sq_pos_of_pos hR)
  have htravel : (T - b) * R ^ 2 ≤ τ := travel_lower l hR i
  have hτ := hgap.trans_le htravel
  have ha := band_pos (s.edges j)
  have hab := band_order (s.edges j)
  have hs := occupiedBand_support s j
  obtain ⟨u, hu⟩ := exists_rowSchwartz ha H m G hs τ false y
  obtain ⟨v, hv⟩ := exists_rowSchwartz ha H m G hs τ true y
  let w := -(α • u + (conj α) • v)
  refine ⟨w, ?_, ?_, ?_⟩
  · funext k
    rw [translate, packet_whiteAxis_crossing l c H hR i hm]
    simp only [w, neg_apply, add_apply, smul_apply, smul_eq_mul]
    rw [hu, hv, translate, translate]
    ring
  · intro k hk
    have hu₀ : u k = 0 := by
      rw [hu, translate, row_support H m G hs τ false k hk, mul_zero]
    have hv₀ : v k = 0 := by
      rw [hv, translate, row_support H m G hs τ true k hk, mul_zero]
    simp [w, hu₀, hv₀]
  · intro x
    have hU : ‖(𝓕 u) x‖ ≤ D.fourierCost / τ := by
      rw [SchwartzMap.fourier_coe, hu]
      exact row_fourier_bound ha hab H m G hs D hτ false y x
    have hV : ‖(𝓕 v) x‖ ≤ D.fourierCost / τ := by
      rw [SchwartzMap.fourier_coe, hv]
      exact row_fourier_bound ha hab H m G hs D hτ true y x
    have hsum : ‖(𝓕 w) x‖ ≤ 2 * ‖α‖ * (D.fourierCost / τ) := by
      change ‖(SchwartzMap.fourierTransformCLM ℂ w) x‖ ≤ _
      simp only [w, map_neg, map_add, map_smul, neg_apply, add_apply,
        smul_apply, norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_conj]
      exact (add_le_add (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hV (norm_nonneg _))).trans_eq (by ring)
    calc
      ‖(𝓕 w) x‖ ≤ 2 * ‖α‖ * (D.fourierCost / τ) := hsum
      _ = 2 * ‖α‖ * D.fourierCost / τ := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by positivity) (D.fourierCost_nonneg hab)) hgap htravel

/-- Bounds for every band of a fixed finite receipt design. -/
abbrev DesignBounds {F : Barrier} (H : Harmonics) (s : Span F) :=
  ∀ j : Fin s.n, ProfileBounds H (s.tags j) (s.g j) (s.edges j).A (s.edges j).B

/-- The finite design admits bounds simultaneously on all addresses and harmonics. -/
theorem exists_designBounds {F : Barrier} (H : Harmonics) (s : Span F) : Nonempty (DesignBounds H s) := by
  exact ⟨fun j => Classical.choice (exists_profileBounds (band_pos (s.edges j)) H (s.tags j) (s.g j)
    (occupiedBand_support s j))⟩

/-- The worst profile cost on the finite spectral list, including a positive baseline. -/
def designFourierCost {F : Barrier} {H : Harmonics} {s : Span F} (D : DesignBounds H s) : ℝ :=
  max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp s.present))
    (fun j : Fin s.n => (D j).fourierCost))

private theorem profile_le_designCost {F : Barrier} {H : Harmonics} {s : Span F} (D : DesignBounds H s)
    (j : Fin s.n) : (D j).fourierCost ≤ designFourierCost D :=
  (Finset.le_sup' (fun j : Fin s.n => (D j).fourierCost) (Finset.mem_univ j)).trans (le_max_right _ _)

/-- One fixed-design bound applies to both dates, all of their actual scalar addresses,
both white quadratures, and arbitrary spatial translations. -/
theorem packet_white_fourier_both_dates {F : Barrier} {s : Span F} {R T a b : ℝ}
    (hdate : T = 100 ∨ T = 120) (hwindow : b < 100) (l : Catch s R T a b)
    (c : Constants) (H : Harmonics) (hR : 0 < R) (D : DesignBounds H s) (i : Fin l.count)
    (hm : (s.tags (l.address i).1).type = .scalar) (α : ℂ) (y : Space3) :
    ∃ w : 𝓢(Space3, ℂ),
      ⇑w = translate y (crossingScalar (length c R) (whiteAxis (α • l.packet c H i))) ∧
      (∀ k, ‖k‖ ∉ Icc (s.edges (l.address i).1).A (s.edges (l.address i).1).B → w k = 0) ∧
      ∀ x, ‖(𝓕 w) x‖ ≤ 2 * ‖α‖ * designFourierCost D / ((100 - b) * R ^ 2) := by
  have hT : 100 ≤ T := by rcases hdate with h | h <;> linarith
  obtain ⟨w, hw, hs, hbound⟩ := packet_white_fourier_at_date l c H hR (hwindow.trans_le hT)
    i hm (D (l.address i).1) α y
  refine ⟨w, hw, hs, fun x => (hbound x).trans ?_⟩
  have hgap : 0 < (100 - b) * R ^ 2 := mul_pos (sub_pos.mpr hwindow) (sq_pos_of_pos hR)
  have hnum : 0 ≤ 2 * ‖α‖ * (D (l.address i).1).fourierCost :=
    mul_nonneg (by positivity) ((D (l.address i).1).fourierCost_nonneg (band_order _))
  exact (div_le_div_of_nonneg_left hnum hgap
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hT b) (sq_nonneg R))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (profile_le_designCost D _) (by positivity)) hgap.le)

/-- On a varying design, the explicit finite-design cost is the only additional
uniformity premise for the two-date `R^(-2 + ε)` Fourier estimate. -/
theorem packet_white_fourier_varying {F : Barrier} (s : ℝ → Span F) (c : Constants) (H : Harmonics)
    (D : ∀ R, DesignBounds H (s R))
    (hCost : subpower atTop id (fun R => designFourierCost (D R)) 0)
    {a b : ℝ} (hwindow : b < 100) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ T, (T = 100 ∨ T = 120) → ∀ l : Catch (s R) R T a b,
      ∀ i : Fin l.count, ((s R).tags (l.address i).1).type = .scalar → ∀ (α : ℂ) (y : Space3),
      ∃ w : 𝓢(Space3, ℂ),
        ⇑w = translate y (crossingScalar (length c R) (whiteAxis (α • l.packet c H i))) ∧
        (∀ k, ‖k‖ ∉ Icc ((s R).edges (l.address i).1).A ((s R).edges (l.address i).1).B → w k = 0) ∧
        ∀ x, ‖(𝓕 w) x‖ ≤ (2 * ‖α‖ / (100 - b)) * R ^ (-2 + ε) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hCost ε hε] with R hR hbound
  intro T hdate l i hm α y
  obtain ⟨w, hw, hs, hwall⟩ := packet_white_fourier_both_dates hdate hwindow l c H hR (D R) i hm α y
  refine ⟨w, hw, hs, fun x => (hwall x).trans ?_⟩
  have hc : 0 ≤ designFourierCost (D R) := zero_le_one.trans (le_max_left _ _)
  simp only [abs_of_nonneg hc, id_eq, zero_add] at hbound
  calc
    _ ≤ 2 * ‖α‖ * R ^ ε / ((100 - b) * R ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity)) (by positivity)
    _ = (2 * ‖α‖ / (100 - b)) * R ^ (-2 + ε) := by
      rw [show -2 + ε = ε - 2 by ring, Real.rpow_sub hR, Real.rpow_two]
      field_simp

/-- Any prescribed finite menu can be traversed slowly enough for its actual Fourier
costs to be subpower. The stage is bounded by the existing receipt stage at every radius. -/
theorem exists_slow_designBounds {F : Barrier} (H : Harmonics) (menu : ℕ → Span F) :
    ∃ (D : ∀ n, DesignBounds H (menu n)) (stage : ℝ → ℕ),
      Monotone stage ∧ Tendsto stage atTop atTop ∧ (∀ R, stage R ≤ receiptStage R) ∧
      subpower atTop id (fun R => designFourierCost (D (stage R))) 0 := by
  let D (n : ℕ) := Classical.choice (exists_designBounds H (menu n))
  let B (n : ℕ) := designFourierCost (D n)
  let threshold (n : ℕ) := B n ^ (n + 1)
  let stage (R : ℝ) := Nat.findGreatest (fun n => threshold n ≤ R) (receiptStage R)
  have hmono : Monotone stage := fun _ _ h =>
    Nat.findGreatest_mono (fun _ hn => hn.trans h) (receiptStage_monotone h)
  have htop : Tendsto stage atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [receiptStage_top.eventually_ge_atTop n, eventually_ge_atTop (threshold n)]
      with R hstage hthreshold
    exact Nat.le_findGreatest hstage hthreshold
  have hB (n : ℕ) : 0 ≤ B n := zero_le_one.trans (le_max_left _ _)
  refine ⟨D, stage, hmono, htop, fun R => Nat.findGreatest_le (receiptStage R), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [htop.eventually_ge_atTop N, eventually_ge_atTop (threshold 0), eventually_ge_atTop (1 : ℝ)]
    with R hstage hthreshold hR
  have hp : 0 < ((stage R + 1 : ℕ) : ℝ) := by positivity
  have hpow : B (stage R) ^ ((stage R + 1 : ℕ) : ℝ) ≤ R := by
    rw [Real.rpow_natCast]
    exact Nat.findGreatest_spec (P := fun n => threshold n ≤ R) (Nat.zero_le (receiptStage R)) hthreshold
  have hε₀ : ((stage R + 1 : ℕ) : ℝ)⁻¹ ≤ ε := by
    rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    have hN' := (div_lt_iff₀ hε).mp hN
    have hcast : (N : ℝ) ≤ ((stage R + 1 : ℕ) : ℝ) := by exact_mod_cast hstage.trans (Nat.le_succ _)
    nlinarith [mul_le_mul_of_nonneg_right hcast hε.le]
  change |B (stage R)| ≤ R ^ (0 + ε)
  rw [abs_of_nonneg (hB _), zero_add]
  exact ((Real.le_rpow_inv_iff_of_pos (hB _) (zero_le_one.trans hR) hp).mpr hpow).trans
    (Real.rpow_le_rpow_of_exponent_le hR hε₀)

set_option maxHeartbeats 800000 in
/-- Slowing the actual receipt menu preserves its spectral and date exhaustion, at either
mark, while making the literal scalar packet derivative costs subpower. -/
theorem exists_slow_receiptMenu (F : Barrier) (H : Harmonics) :
    ∃ (D : ∀ n, DesignBounds H (receiptMenu F n)) (stage : ℝ → ℕ),
      Monotone stage ∧ Tendsto stage atTop atTop ∧ (∀ R, stage R ≤ receiptStage R) ∧
      subpower atTop id (fun R => designFourierCost (D (stage R))) 0 ∧
      ∀ {T a b : ℝ}, b ≤ T → QG.Canonical.BH.Body.datedExhaustion T a b (fun R => receiptMenu F (stage R)) := by
  obtain ⟨D, stage, hmono, htop, hcap, hCost⟩ := exists_slow_designBounds H (receiptMenu F)
  refine ⟨D, stage, hmono, htop, hcap, hCost, ?_⟩
  intro T a b hb
  let r (R : ℝ) := Real.exp (stage R : ℝ)
  have hrTop : Tendsto r atTop atTop := Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp htop)
  have hrStage (R : ℝ) : receiptStage (r R) = stage R := by
    rw [receiptStage, max_eq_right (Real.one_le_exp (Nat.cast_nonneg _)), Real.log_exp, Nat.floor_natCast]
  have hrLe {R : ℝ} (hR : 1 ≤ R) : r R ≤ R := by
    have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
    have hfloor : (receiptStage R : ℝ) ≤ Real.log R := by
      rw [receiptStage, max_eq_right hR]
      exact Nat.floor_le hlog
    exact (Real.exp_le_exp.mpr ((Nat.cast_le.mpr (hcap R)).trans hfloor)).trans_eq
      (Real.exp_log (zero_lt_one.trans_le hR))
  have he (R : ℝ) : receiptDesign (receiptMenu F) (r R) = receiptMenu F (stage R) := by
    simp only [receiptDesign, hrStage]
  have hex : exhausts (fun R => receiptMenu F (stage R)) := by
    intro m z hz
    obtain ⟨h₁, h₂, h₃⟩ := receiptMenu_exhausts F m z hz
    refine ⟨?_, ?_, ?_⟩
    · exact (h₁.comp hrTop).congr' (Eventually.of_forall fun R =>
        congrArg (fun d : Span F => volume.real (Icc (1 / z) z \ ⋃ j, ⋃ (_ : d.tags j = m),
          (d.edges j).range)) (he R))
    · exact (h₂.comp hrTop).congr' (Eventually.of_forall fun R =>
        congrArg (fun d : Span F => ∑ j : Fin d.n, if d.tags j = m then
          ∫ k in Icc (1 / z) z, (d.g j).g k ^ 2 * (2 * Real.pi / (d.g j).sep) else 0) (he R))
    · exact (h₃.comp hrTop).congr' (Eventually.of_forall fun R =>
        congrArg (fun d : Span F => (Finset.univ : Finset (Fin d.n)).sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp d.present))
          (fun j => (d.edges j).width)) (he R))
  apply datedExhaustion_of_uniformMesh hb _ hex
  · exact ⟨receiptMenu F, stage, hmono, htop, Eventually.of_forall fun _ => rfl⟩
  · intro η hη
    have hold := (receiptMenu_datedExhaustion F (a := a) hb).2.2.1 η hη
    have hnew := hrTop.eventually hold
    filter_upwards [eventually_ge_atTop (1 : ℝ), hnew] with R hR hmesh
    rw [he R] at hmesh
    intro j
    refine ⟨(hmesh j).1, ?_⟩
    have hr₀ : 0 < r R := Real.exp_pos _
    have hs := ((receiptMenu F (stage R)).g j).positive.1.le
    exact (div_le_div_of_nonneg_left hs (sq_pos_of_pos hr₀)
      (pow_le_pow_left₀ hr₀.le (hrLe hR) 2)).trans_lt (hmesh j).2

section WickOperator

open ReceiptFarConvolution (WaveLp)
open ReceiptFarKernelOperator (maskedKernel)
open ReceiptFarSymbolSeries (cartesianPair)
open ReceiptFarWickSymbol (AnnularCut cutSymbol markedContraction markedContraction_operator_scaled
  annuli markedPlane_pair)
open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

/-- The selected literal Wick operator with an actual translated white scalar receipt packet.
The marked occupied band and both retained leg bands fit inside the same cut annulus. -/
theorem packet_white_wick_operator :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {F : Barrier} {s : Span F} {R T a b δ M P : ℝ},
      (T = 100 ∨ T = 120) → b < 100 → 0 < R → 0 < P → M < P / 2 →
      ∀ (l : Catch s R T a b) (c : Constants) (H : Harmonics) (D : DesignBounds H s)
        (i : Fin l.count),
      (s.tags (l.address i).1).type = .scalar → δ ≤ (s.edges (l.address i).1).A →
      (s.edges (l.address i).1).B ≤ M →
      ∀ (α : ℂ) (y : Space3) (χ : AnnularCut δ M P) (cut : ShearCut) (e : Component) {B : ℝ},
      (∀ j : ℕ, j ≤ 7 → ∀ x, P ^ j * ‖iteratedFDeriv ℝ j (cutSymbol χ cut (length c R) e) x‖ ≤ B) →
      ∀ (U V : Set Space3), MeasurableSet U → MeasurableSet V →
      (∀ k ∈ U, ‖k‖ ∈ Icc δ M) → (∀ l ∈ V, ‖l‖ ∈ Icc δ M) →
      ∃ (w : 𝓢(Space3, ℂ)) (K : WaveLp →L[ℂ] WaveLp),
        ⇑w = translate y (crossingScalar (length c R) (whiteAxis (α • l.packet c H i))) ∧
        ‖K‖ ≤ (‖(mixedNormalization c / length c R : ℝ)‖ *
          ((1 + 2 * ‖α‖ * designFourierCost D) / ((100 - b) * R ^ 2))) * (A * B) ∧
        ∀ v : WaveLp, ⇑(K v) =ᵐ[volume] fun k =>
          ∫ l, maskedKernel (markedContraction c cut (length c R) e w) U V k l * v l := by
  obtain ⟨A, hA, hOperator⟩ := markedContraction_operator_scaled
  refine ⟨A, hA, ?_⟩
  intro F s R T a b δ M P hdate hwindow hR hP hMP l c H D i hm hδ hM α y χ cut e B hB U V hU hV hUK hVL
  obtain ⟨w, hw, hs, hwall⟩ := packet_white_fourier_both_dates hdate hwindow l c H hR D i hm α y
  let C := (1 + 2 * ‖α‖ * designFourierCost D) / ((100 - b) * R ^ 2)
  have hdesign : 0 ≤ designFourierCost D := zero_le_one.trans (le_max_left _ _)
  have hden : 0 < (100 - b) * R ^ 2 := mul_pos (sub_pos.mpr hwindow) (sq_pos_of_pos hR)
  have hC : 0 < C := div_pos (by positivity) hden
  have hFourier (x : Space3) : ‖(𝓕 w) x‖ ≤ C :=
    (hwall x).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hden.le)
  have hAnn (k : Space3) (hk : k ∈ U) (q : Space3) (hq : q ∈ V) (hn : w (-k-q) ≠ 0) :
      cartesianPair k q ∈ annuli δ M := by
    have hmarked := not_not.mp (fun h => hn (hs (-k-q) h))
    intro j
    rw [markedPlane_pair]
    fin_cases j
    · exact ⟨hδ.trans hmarked.1, hmarked.2.trans hM⟩
    · exact hUK k hk
    · exact hVL q hq
  obtain ⟨K, hK, hIntegral⟩ := hOperator hP hMP (length_pos c hR) χ c cut e hB w hC hFourier U V hU hV
    (fun k hk => (hUK k hk).2) (fun q hq => (hVL q hq).2) hAnn
  exact ⟨w, K, hw, hK, fun v => (hIntegral v).2⟩

end WickOperator

end QG.Scalar.Binding.ReceiptFarMarkedWave
