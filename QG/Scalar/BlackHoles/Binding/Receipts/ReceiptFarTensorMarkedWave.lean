import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarMarkedWave
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarTensorCubicSymbol
import QG.Geometry.Constraints.Momentum

/-! The physical Cartesian tensor entries of canonical receipt packets. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null
open scoped Classical ComplexConjugate ContDiff FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Binding.ReceiptFarTensorMarkedWave

open QG.Recognition (wave)
open QG.Geometry (partialD_smooth)
open ReceiptFarSpatial (radialDensity uniform_fourier_bound)
open ReceiptFarMarkedWave (occupiedBand_support travel_lower fourier_translate)
open ReceiptFarTensorWickSymbol (TensorIndex reflectedSchwartz reflectedSchwartz_apply reflectedSchwartz_fourier)
open private length_pos packetEnvelope_smooth compact_bound band_pos band_order marked_smooth
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarMarkedWave

private def angularEntry (H : Harmonics) (m : ModeIndex) (a : TensorIndex) (p : Space3) : ℝ :=
  tensorHarmonic H m p a.1 a.2

/-- Every Cartesian entry of either tensor polarization is smooth away from zero. -/
theorem angularEntry_smooth (H : Harmonics) (m : ModeIndex) (a : TensorIndex) {p : Space3}
    (hp : p ≠ 0) : ContDiffAt ℝ ∞ (angularEntry H m a) p := by
  have hess (i l : Axis) : ContDiffAt ℝ ∞ (fun q => partialD (partialD (H.atMode m) i) l q) p :=
    (contDiff_infty.mpr fun n => partialD_smooth (partialD_smooth (H.smooth _ _ (n + 2)) i) l).contDiffAt
  have hcoord (i : Axis) : ContDiff ℝ ∞ (fun q : Space3 => q i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hn := contDiffAt_norm (𝕜 := ℝ) (n := ∞) hp
  have hP (i l : Axis) : ContDiffAt ℝ ∞ (fun q => Project q i l) p := by
    simp only [Project, Matrix.of_apply]
    exact contDiffAt_const.sub (((hcoord i).contDiffAt.mul (hcoord l).contDiffAt).div (hn.pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hp)))
  have hS (i l : Axis) : ContDiffAt ℝ ∞ (fun q => sphereHess (H.atMode m) q i l) p := by
    simp only [sphereHess, TTproject, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.of_apply, smul_eq_mul]
    fun_prop
  have hC (i l : Axis) : ContDiffAt ℝ ∞ (fun q => crossMatrix q i l) p := by
    fin_cases i <;> fin_cases l <;>
      first | exact contDiffAt_const | exact (hcoord _).contDiffAt | exact (hcoord _).contDiffAt.neg
  unfold angularEntry tensorHarmonic
  by_cases hm : m.type = .polar
  · simp only [hm, ite_true, Matrix.smul_apply, smul_eq_mul]
    exact contDiffAt_const.mul (hS a.1 a.2)
  · simp only [hm, ite_false, Matrix.transpose_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul]
    fun_prop

/-- The radial envelope times the literal Cartesian angular entry of a tensor mode. -/
def profile (H : Harmonics) (m : ModeIndex) (G : BandPackets) (a : TensorIndex) (k : Space3) : ℂ :=
  (G.g ‖k‖ * angularEntry H m a (‖k‖⁻¹ • k) / ‖k‖ : ℝ)

/-- Crossing momentum wave or its conjugate momentum reflection. -/
def row (H : Harmonics) (m : ModeIndex) (G : BandPackets) (a : TensorIndex) (τ : ℝ)
    (reflected : Bool) : Space3 → ℂ :=
  if reflected then ReceiptFarSpatial.marked τ (profile H m G a ∘ Neg.neg)
  else ReceiptFarSpatial.marked (-τ) (profile H m G a)

/-- The entry of the inverse unitary dilation from lab to crossing momentum. -/
def crossingTensor (L : ℝ) (f : Amp) (a : TensorIndex) (k : Space3) : ℂ :=
  f (L⁻¹ • k) (tt a.1 a.2) / (L ^ (3/2 : ℝ) : ℝ)

private theorem crossingTensor_dilate {L : ℝ} (hL : 0 < L) (f : Amp) (a : TensorIndex) (k : Space3) :
    crossingTensor L (dilate L f) a k = f k (tt a.1 a.2) := by
  unfold crossingTensor dilate
  rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hpow := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hL (3/2)))
  exact mul_div_cancel_left₀ _ hpow

private theorem row_mode (H : Harmonics) (m : ModeIndex) (G : BandPackets) (j : ℕ)
    (hm : m.type ≠ .scalar) (a : TensorIndex) (k : Space3) :
    mode H m (bandWave G j) k (tt a.1 a.2) = row H m G a (j * G.sep) false k := by
  simp only [mode, angularFiber, hm, ite_false, tt, Sum.elim_inl, row, Bool.false_eq_true,
    ReceiptFarSpatial.marked, profile, angularEntry, bandWave, wave, cis, Complex.ofReal_div, Complex.ofReal_mul]
  have he : Complex.I * (↑(-‖k‖) * ↑(j : ℝ) * ↑G.sep) =
      Complex.I * (↑(-(↑j * G.sep) * ‖k‖) : ℂ) := by push_cast; ring
  rw [he]
  push_cast
  ring_nf

private theorem row_reflect (H : Harmonics) (m : ModeIndex) (G : BandPackets) (a : TensorIndex)
    (τ : ℝ) (k : Space3) : conj (row H m G a τ false (-k)) = row H m G a τ true k := by
  simp only [row, Bool.false_eq_true, ite_false, ite_true, ReceiptFarSpatial.marked, norm_neg, comp_apply,
    profile, map_mul, Complex.conj_ofReal, wave, ← Complex.exp_conj, Complex.conj_I]
  push_cast
  ring_nf

/-- Every tensor entry of the canonical packet and its mate is the corresponding crossing wave. -/
theorem packet_crossing {F : Barrier} {s : Span F} {R T a b : ℝ} (l : Catch s R T a b)
    (c : Constants) (H : Harmonics) (hR : 0 < R) (i : Fin l.count)
    (hm : (s.tags (l.address i).1).type ≠ .scalar) (e : TensorIndex) (k : Space3) :
    let G := s.g (l.address i).1
    let m := s.tags (l.address i).1
    let τ := (l.address i).2 * G.sep
    crossingTensor (length c R) (l.packet c H i) e k = row H m G e τ false k ∧
      crossingTensor (length c R) (realMate (l.packet c H i)) e k = row H m G e τ true k := by
  have h (p : Space3) : crossingTensor (length c R) (l.packet c H i) e p =
      row H (s.tags (l.address i).1) (s.g (l.address i).1) e
        ((l.address i).2 * (s.g (l.address i).1).sep) false p := by
    rw [Catch.packet, crossingTensor_dilate (length_pos c hR)]
    exact row_mode _ _ _ _ hm _ _
  refine ⟨h k, ?_⟩
  rw [← row_reflect, ← h]
  simp [crossingTensor, realMate, smul_neg, map_div₀]

/-- Each tensor white-axis entry has the physical tensor sign and both conjugate coefficients. -/
theorem packet_whiteAxis_crossing {F : Barrier} {s : Span F} {R T a b : ℝ} (l : Catch s R T a b)
    (c : Constants) (H : Harmonics) (hR : 0 < R) (i : Fin l.count)
    (hm : (s.tags (l.address i).1).type ≠ .scalar) (α : ℂ) (e : TensorIndex) (k : Space3) :
    let G := s.g (l.address i).1
    let m := s.tags (l.address i).1
    let τ := (l.address i).2 * G.sep
    crossingTensor (length c R) (whiteAxis (α • l.packet c H i)) e k =
      Complex.I * (α * row H m G e τ false k - conj α * row H m G e τ true k) := by
  obtain ⟨hrow, hmate⟩ := packet_crossing l c H hR i hm e k
  dsimp only at hrow hmate ⊢
  rw [← hrow, ← hmate]
  simp [crossingTensor, whiteAxis, realMate, tt, sc, map_mul]
  ring

private theorem profile_support {a b : ℝ} (H : Harmonics) (m : ModeIndex) (G : BandPackets) (e : TensorIndex)
    (hs : tsupport G.g ⊆ Icc a b) (k : Space3) (hk : ‖k‖ ∉ Icc a b) : profile H m G e k = 0 := by
  have hz : G.g ‖k‖ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hk (hs h))
  simp [profile, hz]

private theorem profile_smooth {a b : ℝ} (ha : 0 < a) (H : Harmonics) (m : ModeIndex)
    (G : BandPackets) (e : TensorIndex) (hs : tsupport G.g ⊆ Icc a b) : ContDiff ℝ ∞ (profile H m G e) := by
  refine contDiff_iff_contDiffAt.mpr fun k => ?_
  by_cases hk : k = 0
  · subst k
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with p hp
    exact profile_support H m G e hs p (fun h => (not_le_of_gt (mem_ball_zero_iff.mp hp)) h.1)
  · have hn := contDiffAt_norm (𝕜 := ℝ) hk (n := ∞)
    have hnrm : ContDiffAt ℝ ∞ (fun p : Space3 => ‖p‖⁻¹ • p) k :=
      (hn.inv (norm_ne_zero_iff.mpr hk)).smul contDiffAt_id
    have hunit : ‖‖k‖⁻¹ • k‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
    have hup : ‖k‖⁻¹ • k ≠ 0 := fun h => by simp [h] at hunit
    have hY : ContDiffAt ℝ ∞ (fun p => angularEntry H m e (‖p‖⁻¹ • p)) k :=
      (angularEntry_smooth H m e hup).comp (f := fun p : Space3 => ‖p‖⁻¹ • p) k hnrm
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp k
      ((((packetEnvelope_smooth G).contDiffAt.comp k hn).mul hY).div hn (norm_ne_zero_iff.mpr hk))

/-- The Cartesian Jacobian leaves the same radial factor `r * g r` as at scalar entries. -/
theorem radialDensity_profile {a b : ℝ} (ha : 0 < a) (H : Harmonics) (m : ModeIndex) (G : BandPackets)
    (e : TensorIndex) (hs : tsupport G.g ⊆ Icc a b) {u : Space3} (hu : ‖u‖ = 1) (r : ℝ) :
    radialDensity (profile H m G e) u r = (r * G.g r * angularEntry H m e u : ℝ) := by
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

/-- The hypotheses of the Cartesian near- and far-field estimate for one tensor entry. -/
structure ProfileBounds (H : Harmonics) (m : ModeIndex) (G : BandPackets) (e : TensorIndex) (a b : ℝ) where
  value : ℝ
  gradient : ℝ
  radial : ℕ → ℝ
  value_nonneg : 0 ≤ value
  gradient_nonneg : 0 ≤ gradient
  radial_nonneg : ∀ n, 0 ≤ radial n
  value_le : ∀ k, ‖k‖ ∈ Icc a b → ‖profile H m G e k‖ ≤ value
  gradient_le : ∀ k, ‖k‖ ∈ Icc a b → ‖fderiv ℝ (profile H m G e) k‖ ≤ gradient
  radial_le : ∀ u : Space3, ‖u‖ = 1 → ∀ n, ∀ r ∈ Icc a b,
    ‖iteratedDeriv n (radialDensity (profile H m G e) u) r‖ ≤ radial n

/-- The explicit constant for the `|τ|⁻¹` bound. -/
def ProfileBounds.fourierCost {H : Harmonics} {m : ModeIndex} {G : BandPackets} {e : TensorIndex} {a b : ℝ}
    (D : ProfileBounds H m G e a b) : ℝ :=
  max (32 * Real.pi ^ 2 * (b - a) * (D.radial 0 + D.radial 1))
    ((b - a) * b ^ 2 * (2 * D.value + 2 * (b * D.gradient) * Real.pi) * (4 * Real.pi / a))

private theorem fourierCost_nonneg {H : Harmonics} {m : ModeIndex} {G : BandPackets} {e : TensorIndex}
    {a b : ℝ} (D : ProfileBounds H m G e a b) (hab : a ≤ b) : 0 ≤ D.fourierCost :=
  (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
      (add_nonneg (D.radial_nonneg 0) (D.radial_nonneg 1))).trans (le_max_left _ _)

/-- Fixed-band profile bounds are independent of date, address, and spatial translation. -/
theorem exists_profileBounds {a b : ℝ} (ha : 0 < a) (H : Harmonics) (m : ModeIndex) (G : BandPackets)
    (e : TensorIndex) (hs : tsupport G.g ⊆ Icc a b) : Nonempty (ProfileBounds H m G e a b) := by
  have hK : IsCompact ((fun k : Space3 => ‖k‖) ⁻¹' Icc a b) := by
    apply (isCompact_closedBall (0 : Space3) b).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    exact fun _ hk => mem_closedBall_zero_iff.mpr hk.2
  have hf := profile_smooth ha H m G e hs
  obtain ⟨B₀, h₀, hb₀⟩ := compact_bound hK hf.continuous.norm
  obtain ⟨B₁, h₁, hb₁⟩ := compact_bound hK (hf.continuous_fderiv (by simp)).norm
  let F (r : ℝ) : ℂ := (r * G.g r : ℝ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp
    (contDiff_id.mul (packetEnvelope_smooth G))
  have hY : ContinuousOn (fun u => ‖angularEntry H m e u‖) (Metric.sphere (0 : Space3) 1) := by
    intro u hu
    have hunit := mem_sphere_zero_iff_norm.mp hu
    have hne : u ≠ 0 := fun h => by simp [h] at hunit
    exact (angularEntry_smooth H m e hne).continuousAt.norm.continuousWithinAt
  obtain ⟨Y, hYb⟩ := (isCompact_sphere (0 : Space3) 1).bddAbove_image hY
  have hYle (u : Space3) (hu : ‖u‖ = 1) : ‖angularEntry H m e u‖ ≤ max Y 0 :=
    (hYb (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hu))).trans (le_max_left _ _)
  choose B hB hrad using fun n => compact_bound isCompact_Icc (hF.continuous_iteratedDeriv n (by simp)).norm
    (K := Icc a b)
  refine ⟨⟨B₀, B₁, fun n => B n * max Y 0, h₀, h₁,
    fun n => mul_nonneg (hB n) (le_max_right _ _), hb₀, hb₁, ?_⟩⟩
  intro u hu n r hr
  have he : radialDensity (profile H m G e) u = fun t => F t * (angularEntry H m e u : ℂ) := by
    funext t
    rw [radialDensity_profile ha H m G e hs hu]
    exact Complex.ofReal_mul _ _
  rw [he, iteratedDeriv_mul_const_field, norm_mul, Complex.norm_real]
  exact mul_le_mul (hrad n r hr) (hYle u hu) (norm_nonneg _) (hB n)

private theorem translate_smooth {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (y : Space3) :
    ContDiff ℝ ∞ (ReceiptFarMarkedWave.translate y f) := by
  have hl : ContDiff ℝ ∞ (fun k : Space3 => ⟪k, y⟫_ℝ) := by
    have he : (fun k : Space3 => ⟪k, y⟫_ℝ) = ⇑(innerSL ℝ y) := funext fun k => real_inner_comm y k
    rw [he]
    exact (innerSL ℝ y).contDiff
  have ht := (contDiff_const (c := 2 * Real.pi)).mul hl
  have hphase : ContDiff ℝ ∞ (fun k : Space3 => wave (2 * Real.pi) ⟪k, y⟫_ℝ) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ht)).cexp
  exact hphase.mul hf

private theorem translate_reflect (y : Space3) (f : Space3 → ℂ) (k : Space3) :
    conj (ReceiptFarMarkedWave.translate y f (-k)) = ReceiptFarMarkedWave.translate y (fun p => conj (f (-p))) k := by
  simp only [ReceiptFarMarkedWave.translate, inner_neg_left, map_mul, wave, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

/-- The packet and its momentum-reflected mate give Schwartz functions with a common
occupied band and a common Fourier bound, also after a common translation. -/
theorem exists_rowSchwartz {a b τ : ℝ} (ha : 0 < a) (hab : a ≤ b) (H : Harmonics) (m : ModeIndex)
    (G : BandPackets) (e : TensorIndex) (hs : tsupport G.g ⊆ Icc a b)
    (D : ProfileBounds H m G e a b) (hτ : 0 < τ) (y : Space3) :
    ∃ u v : 𝓢(Space3, ℂ),
      ⇑u = ReceiptFarMarkedWave.translate y (row H m G e τ false) ∧ ⇑v = ReceiptFarMarkedWave.translate y (row H m G e τ true) ∧
      (∀ k, ‖k‖ ∉ Icc a b → u k = 0 ∧ v k = 0) ∧
      ∀ x, ‖(𝓕 u) x‖ ≤ D.fourierCost / τ ∧ ‖(𝓕 v) x‖ ≤ D.fourierCost / τ := by
  let f := ReceiptFarMarkedWave.translate y (row H m G e τ false)
  have hf : ContDiff ℝ ∞ f := translate_smooth
    (marked_smooth ha (profile_smooth ha H m G e hs) (profile_support H m G e hs) (-τ)) y
  have hs₀ (k : Space3) (hk : ‖k‖ ∉ Icc a b) : f k = 0 := by
    simp [f, ReceiptFarMarkedWave.translate, row, ReceiptFarSpatial.marked, profile_support H m G e hs k hk]
  have hc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
    (fun k hk => hs₀ k (fun h => hk (mem_closedBall_zero_iff.mpr h.2)))
  let u := hc.toSchwartzMap hf
  refine ⟨u, reflectedSchwartz u, rfl, ?_, ?_, ?_⟩
  · funext k
    rw [reflectedSchwartz_apply]
    change conj (f (-k)) = _
    dsimp only [f]
    rw [translate_reflect]
    exact congrArg (fun F : Space3 → ℂ => ReceiptFarMarkedWave.translate y F k) (funext (row_reflect H m G e τ))
  · intro k hk
    exact ⟨hs₀ k hk, by
      rw [reflectedSchwartz_apply]
      change conj (f (-k)) = 0
      rw [hs₀ (-k) (by simpa only [norm_neg] using hk), map_zero]⟩
  · intro x
    have hu : ‖(𝓕 u) x‖ ≤ D.fourierCost / τ := by
      rw [SchwartzMap.fourier_coe]
      change ‖𝓕 f x‖ ≤ _
      dsimp only [f]
      rw [fourier_translate]
      simpa only [row, Bool.false_eq_true, ite_false, abs_neg, abs_of_pos hτ, ProfileBounds.fourierCost] using
        uniform_fourier_bound ha hab D.value_nonneg D.gradient_nonneg (profile_smooth ha H m G e hs)
          (profile_support H m G e hs) D.value_le D.gradient_le D.radial D.radial_nonneg D.radial_le
          (neg_ne_zero.mpr hτ.ne') (x - y)
    exact ⟨hu, by rw [reflectedSchwartz_fourier, Complex.norm_conj]; exact hu⟩

/-- A white-axis tensor entry at either date is a literal band-supported Schwartz wave.
Its Fourier bound keeps the actual radial travel gap. -/
theorem packet_white_fourier_at_date {F : Barrier} {s : Span F} {R T a b : ℝ} (l : Catch s R T a b)
    (c : Constants) (H : Harmonics) (hR : 0 < R) (hdate : b < T) (i : Fin l.count)
    (hm : (s.tags (l.address i).1).type ≠ .scalar) (e : TensorIndex)
    (D : ProfileBounds H (s.tags (l.address i).1) (s.g (l.address i).1) e
      (s.edges (l.address i).1).A (s.edges (l.address i).1).B) (α : ℂ) (y : Space3) :
    ∃ w : 𝓢(Space3, ℂ),
      ⇑w = ReceiptFarMarkedWave.translate y (crossingTensor (length c R) (whiteAxis (α • l.packet c H i)) e) ∧
      (∀ k, ‖k‖ ∉ Icc (s.edges (l.address i).1).A (s.edges (l.address i).1).B → w k = 0) ∧
      ∀ x, ‖(𝓕 w) x‖ ≤ 2 * ‖α‖ * D.fourierCost / ((T - b) * R ^ 2) := by
  let j := (l.address i).1
  let τ := (l.address i).2 * (s.g j).sep
  have hgap : 0 < (T - b) * R ^ 2 := mul_pos (sub_pos.mpr hdate) (sq_pos_of_pos hR)
  have htravel : (T - b) * R ^ 2 ≤ τ := travel_lower l hR i
  have hτ := hgap.trans_le htravel
  have ha := band_pos (s.edges j)
  have hab := band_order (s.edges j)
  obtain ⟨u, v, hu, hv, hs, hnorm⟩ := exists_rowSchwartz ha hab H (s.tags j) (s.g j) e
    (occupiedBand_support s j) D hτ y
  let w := Complex.I • (α • u - conj α • v)
  refine ⟨w, ?_, ?_, ?_⟩
  · funext k
    rw [ReceiptFarMarkedWave.translate, packet_whiteAxis_crossing l c H hR i hm]
    simp only [w, smul_apply, sub_apply, smul_eq_mul]
    rw [hu, hv, ReceiptFarMarkedWave.translate, ReceiptFarMarkedWave.translate]
    ring
  · intro k hk
    obtain ⟨h₁, h₂⟩ := hs k hk
    simp [w, h₁, h₂]
  · intro x
    have hsum : ‖(𝓕 w) x‖ ≤ 2 * ‖α‖ * (D.fourierCost / τ) := by
      change ‖(SchwartzMap.fourierTransformCLM ℂ w) x‖ ≤ _
      simp only [w, map_sub, map_smul, sub_apply, smul_apply, norm_smul, Complex.norm_I, one_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_conj]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hnorm x).1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hnorm x).2 (norm_nonneg _))).trans_eq (by ring)
    calc
      _ ≤ 2 * ‖α‖ * (D.fourierCost / τ) := hsum
      _ = 2 * ‖α‖ * D.fourierCost / τ := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by positivity) (fourierCost_nonneg D hab)) hgap htravel

/-- A finite list of bounds indexed by the spectral band and the Cartesian entry. -/
abbrev DesignBounds {F : Barrier} (H : Harmonics) (s : Span F) :=
  ∀ (j : Fin s.n) (e : TensorIndex), ProfileBounds H (s.tags j) (s.g j) e (s.edges j).A (s.edges j).B

theorem exists_designBounds {F : Barrier} (H : Harmonics) (s : Span F) : Nonempty (DesignBounds H s) :=
  ⟨fun j e => Classical.choice (exists_profileBounds (band_pos (s.edges j)) H (s.tags j) (s.g j) e
    (occupiedBand_support s j))⟩

/-- A common positive Fourier cost covering every band and entry. -/
def designFourierCost {F : Barrier} {H : Harmonics} {s : Span F} (D : DesignBounds H s) : ℝ :=
  1 + ∑ j, ∑ e, (D j e).fourierCost

private theorem designFourierCost_nonneg {F : Barrier} {H : Harmonics} {s : Span F} (D : DesignBounds H s) :
    0 ≤ designFourierCost D :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun e _ =>
    fourierCost_nonneg (D j e) (band_order (s.edges j)))

private theorem profile_le_designCost {F : Barrier} {H : Harmonics} {s : Span F} (D : DesignBounds H s)
    (j : Fin s.n) (e : TensorIndex) : (D j e).fourierCost ≤ designFourierCost D := by
  have h (i : Fin s.n) (a : TensorIndex) := fourierCost_nonneg (D i a) (band_order (s.edges i))
  exact (Finset.single_le_sum (fun a _ => h j a) (Finset.mem_univ e)).trans
    ((Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun a _ => h i a) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one))

/-- One fixed-design Fourier bound supplies all physical entries at both dates. -/
theorem packet_white_fourier_both_dates {F : Barrier} {s : Span F} {R T a b : ℝ}
    (hdate : T = 100 ∨ T = 120) (hwindow : b < 100) (l : Catch s R T a b)
    (c : Constants) (H : Harmonics) (hR : 0 < R) (D : DesignBounds H s) (i : Fin l.count)
    (hm : (s.tags (l.address i).1).type ≠ .scalar) (α : ℂ) (y : Space3) :
    ∃ w : TensorIndex → 𝓢(Space3, ℂ),
      (∀ e, ⇑(w e) = ReceiptFarMarkedWave.translate y (crossingTensor (length c R) (whiteAxis (α • l.packet c H i)) e)) ∧
      (∀ e k, ‖k‖ ∉ Icc (s.edges (l.address i).1).A (s.edges (l.address i).1).B → w e k = 0) ∧
      ∀ e x, ‖(𝓕 (w e)) x‖ ≤ 2 * ‖α‖ * designFourierCost D / ((100 - b) * R ^ 2) := by
  have hT : 100 ≤ T := by rcases hdate with h | h <;> linarith
  choose w hw hs hbound using fun e => packet_white_fourier_at_date l c H hR (hwindow.trans_le hT)
    i hm e (D (l.address i).1 e) α y
  refine ⟨w, hw, hs, fun e x => (hbound e x).trans ?_⟩
  have hgap : 0 < (100 - b) * R ^ 2 := mul_pos (sub_pos.mpr hwindow) (sq_pos_of_pos hR)
  have hnum : 0 ≤ 2 * ‖α‖ * (D (l.address i).1 e).fourierCost :=
    mul_nonneg (by positivity) (fourierCost_nonneg _ (band_order _))
  exact (div_le_div_of_nonneg_left hnum hgap
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hT b) (sq_nonneg R))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (profile_le_designCost D _ e) (by positivity)) hgap.le)

/-- Subpower growth of the finite-menu costs gives the `R^(-2 + ε)` bound at both dates,
uniformly in the occupied address, entry, and marked translation. -/
theorem packet_white_fourier_varying {F : Barrier} (s : ℝ → Span F) (c : Constants) (H : Harmonics)
    (D : ∀ R, DesignBounds H (s R))
    (hCost : subpower atTop id (fun R => designFourierCost (D R)) 0)
    {a b : ℝ} (hwindow : b < 100) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ T, (T = 100 ∨ T = 120) → ∀ l : Catch (s R) R T a b,
      ∀ i : Fin l.count, ((s R).tags (l.address i).1).type ≠ .scalar → ∀ (α : ℂ) (y : Space3),
      ∃ w : TensorIndex → 𝓢(Space3, ℂ),
        (∀ e, ⇑(w e) = ReceiptFarMarkedWave.translate y (crossingTensor (length c R) (whiteAxis (α • l.packet c H i)) e)) ∧
        (∀ e k, ‖k‖ ∉ Icc ((s R).edges (l.address i).1).A ((s R).edges (l.address i).1).B → w e k = 0) ∧
        ∀ e x, ‖(𝓕 (w e)) x‖ ≤ (2 * ‖α‖ / (100 - b)) * R ^ (-2 + ε) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hCost ε hε] with R hR hbound
  intro T hdate l i hm α y
  obtain ⟨w, hw, hs, hwall⟩ := packet_white_fourier_both_dates hdate hwindow l c H hR (D R) i hm α y
  refine ⟨w, hw, hs, fun e x => (hwall e x).trans ?_⟩
  simp only [abs_of_nonneg (designFourierCost_nonneg (D R)), id_eq, zero_add] at hbound
  calc
    _ ≤ 2 * ‖α‖ * R ^ ε / ((100 - b) * R ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity)) (by positivity)
    _ = (2 * ‖α‖ / (100 - b)) * R ^ (-2 + ε) := by
      rw [show -2 + ε = ε - 2 by ring, Real.rpow_sub hR, Real.rpow_two]
      field_simp

section WickOperators

open ReceiptFarConvolution (WaveLp)
open ReceiptFarKernelOperator (maskedKernel)
open ReceiptFarSymbolSeries (cartesianPair)
open ReceiptFarWickSymbol (AnnularCut annuli markedPlane_pair)
open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

/-- Both tensor-marked operators take the same actual white-axis packet and the same masks.
The only symbol costs supplied here are the respective scaled Cartesian derivatives. -/
theorem packet_white_wick_operators :
    ∃ Aₘ Aₜ : ℝ, 0 ≤ Aₘ ∧ 0 ≤ Aₜ ∧ ∀ {F : Barrier} {s : Span F} {R T a b δ M P : ℝ},
      (T = 100 ∨ T = 120) → b < 100 → 0 < R → 0 < P → M < P / 2 →
      ∀ (l : Catch s R T a b) (c : Constants) (H : Harmonics) (D : DesignBounds H s) (i : Fin l.count),
      (s.tags (l.address i).1).type ≠ .scalar → δ ≤ (s.edges (l.address i).1).A →
      (s.edges (l.address i).1).B ≤ M →
      ∀ (α : ℂ) (y : Space3) (χ : AnnularCut δ M P) (cut : ShearCut) (e f : TensorIndex)
        (Bₘ Bₜ : TensorIndex → ℝ),
      (∀ a j, j ≤ 7 → ∀ x, P ^ j * ‖iteratedFDeriv ℝ j
        (ReceiptFarTensorWickSymbol.cutSymbol χ cut (length c R) a) x‖ ≤ Bₘ a) →
      (∀ a j, j ≤ 7 → ∀ x, P ^ j * ‖iteratedFDeriv ℝ j
        (ReceiptFarTensorCubicSymbol.cutSymbol χ cut (length c R) a e f) x‖ ≤ Bₜ a) →
      ∀ (U V : Set Space3), MeasurableSet U → MeasurableSet V →
      (∀ k ∈ U, ‖k‖ ∈ Icc δ M) → (∀ l ∈ V, ‖l‖ ∈ Icc δ M) →
      ∃ (w : TensorIndex → 𝓢(Space3, ℂ)) (Kₘ Kₜ : WaveLp →L[ℂ] WaveLp),
        (∀ e, ⇑(w e) = ReceiptFarMarkedWave.translate y (crossingTensor (length c R) (whiteAxis (α • l.packet c H i)) e)) ∧
        (let C := (1 + 2 * ‖α‖ * designFourierCost D) / ((100 - b) * R ^ 2)
         ‖Kₘ‖ ≤ ∑ a, (‖(mixedNormalization c / length c R : ℝ)‖ * C) * (Aₘ * Bₘ a)) ∧
        (let C := (1 + 2 * ‖α‖ * designFourierCost D) / ((100 - b) * R ^ 2)
         ‖Kₜ‖ ≤ ∑ a, (‖ReceiptFarTensorCubicSymbol.tensorNormalization c / (length c R : ℂ)‖ * C) *
           (Aₜ * Bₜ a)) ∧
        (∀ v : WaveLp, ⇑(Kₘ v) =ᵐ[volume] fun k => ∫ q,
          maskedKernel (ReceiptFarTensorWickSymbol.markedContraction c cut (length c R) (fun a => w a)) U V k q * v q) ∧
        (∀ v : WaveLp, ⇑(Kₜ v) =ᵐ[volume] fun k => ∫ q,
          maskedKernel (ReceiptFarTensorCubicSymbol.markedContraction c cut (length c R) e f (fun a => w a))
            U V k q * v q) := by
  obtain ⟨Aₘ, hAₘ, hOperatorₘ⟩ := ReceiptFarTensorWickSymbol.markedContraction_operator
  obtain ⟨Aₜ, hAₜ, hOperatorₜ⟩ := ReceiptFarTensorCubicSymbol.markedContraction_operator
  refine ⟨Aₘ, Aₜ, hAₘ, hAₜ, ?_⟩
  intro F s R T a b δ M P hdate hwindow hR hP hMP l c H D i hm hδ hM α y χ cut e f Bₘ Bₜ hBₘ hBₜ
    U V hU hV hUK hVL
  obtain ⟨w, hw, hs, hwall⟩ := packet_white_fourier_both_dates hdate hwindow l c H hR D i hm α y
  let C := (1 + 2 * ‖α‖ * designFourierCost D) / ((100 - b) * R ^ 2)
  have hdesign := designFourierCost_nonneg D
  have hden : 0 < (100 - b) * R ^ 2 := mul_pos (sub_pos.mpr hwindow) (sq_pos_of_pos hR)
  have hC : 0 < C := div_pos (by positivity) hden
  have hFourier (e : TensorIndex) (x : Space3) : ‖(𝓕 (w e)) x‖ ≤ C :=
    (hwall e x).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hden.le)
  have hAnn (a : TensorIndex) (k : Space3) (hk : k ∈ U) (q : Space3) (hq : q ∈ V)
      (hn : w a (-k-q) ≠ 0) : cartesianPair k q ∈ annuli δ M := by
    have hmarked := not_not.mp (fun h => hn (hs a (-k-q) h))
    intro j
    rw [markedPlane_pair]
    fin_cases j
    · exact ⟨hδ.trans hmarked.1, hmarked.2.trans hM⟩
    · exact hUK k hk
    · exact hVL q hq
  obtain ⟨Kₘ, hKₘ, hIntegralₘ⟩ := hOperatorₘ hP hMP (length_pos c hR) χ c cut Bₘ hBₘ w
    (fun _ => C) (fun _ => hC) hFourier U V hU hV (fun k hk => (hUK k hk).2) (fun q hq => (hVL q hq).2) hAnn
  obtain ⟨Kₜ, hKₜ, hIntegralₜ⟩ := hOperatorₜ hP hMP (length_pos c hR) χ c cut e f Bₜ hBₜ w
    (fun _ => C) (fun _ => hC) hFourier U V hU hV (fun k hk => (hUK k hk).2) (fun q hq => (hVL q hq).2) hAnn
  exact ⟨w, Kₘ, Kₜ, hw, hKₘ, hKₜ, fun v => (hIntegralₘ v).2, fun v => (hIntegralₜ v).2⟩

end WickOperators

private theorem exists_slow_stage (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) :
    ∃ stage : ℝ → ℕ, Monotone stage ∧ Tendsto stage atTop atTop ∧ (∀ R, stage R ≤ receiptStage R) ∧
      subpower atTop id (fun R => B (stage R)) 0 := by
  let threshold (n : ℕ) := B n ^ (n + 1)
  let stage (R : ℝ) := Nat.findGreatest (fun n => threshold n ≤ R) (receiptStage R)
  have hmono : Monotone stage := fun _ _ h =>
    Nat.findGreatest_mono (fun _ hn => hn.trans h) (receiptStage_monotone h)
  have htop : Tendsto stage atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [receiptStage_top.eventually_ge_atTop n, eventually_ge_atTop (threshold n)]
      with R hstage hthreshold
    exact Nat.le_findGreatest hstage hthreshold
  refine ⟨stage, hmono, htop, fun R => Nat.findGreatest_le (receiptStage R), ?_⟩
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
private theorem slowed_datedExhaustion (F : Barrier) (stage : ℝ → ℕ)
    (hmono : Monotone stage) (htop : Tendsto stage atTop atTop) (hcap : ∀ R, stage R ≤ receiptStage R)
    {T a b : ℝ} (hb : b ≤ T) :
    QG.Canonical.BH.Body.datedExhaustion T a b (fun R => receiptMenu F (stage R)) := by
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

/-- Slowing one receipt menu controls both scalar and tensor Fourier costs. The same
menu still exhausts every allowed window and contains tensor bands at each stage. -/
theorem exists_common_slow_receiptMenu (F : Barrier) (H : Harmonics) :
    ∃ (S : ∀ n, ReceiptFarMarkedWave.DesignBounds H (receiptMenu F n))
      (D : ∀ n, DesignBounds H (receiptMenu F n)) (stage : ℝ → ℕ),
      Monotone stage ∧ Tendsto stage atTop atTop ∧ (∀ R, stage R ≤ receiptStage R) ∧
      subpower atTop id (fun R => ReceiptFarMarkedWave.designFourierCost (S (stage R))) 0 ∧
      subpower atTop id (fun R => designFourierCost (D (stage R))) 0 ∧
      (∀ R, hasTensor (receiptMenu F (stage R))) ∧
      ∀ {T a b : ℝ}, b ≤ T → QG.Canonical.BH.Body.datedExhaustion T a b (fun R => receiptMenu F (stage R)) := by
  let S (n : ℕ) := Classical.choice (ReceiptFarMarkedWave.exists_designBounds H (receiptMenu F n))
  let D (n : ℕ) := Classical.choice (exists_designBounds H (receiptMenu F n))
  let V (n : ℕ) := ReceiptFarMarkedWave.designFourierCost (S n)
  let W (n : ℕ) := designFourierCost (D n)
  have hV (n : ℕ) : 0 ≤ V n := zero_le_one.trans (le_max_left _ _)
  have hW (n : ℕ) : 0 ≤ W n := designFourierCost_nonneg (D n)
  obtain ⟨stage, hmono, htop, hcap, hcost⟩ := exists_slow_stage (fun n => max (V n) (W n))
    (fun n => (hV n).trans (le_max_left _ _))
  refine ⟨S, D, stage, hmono, htop, hcap, ?_, ?_, fun R => receiptMenu_hasTensor F (stage R),
    fun h => slowed_datedExhaustion F stage hmono htop hcap h⟩
  · intro ε hε
    filter_upwards [hcost ε hε] with R hR
    change |V (stage R)| ≤ _
    rw [abs_of_nonneg (hV _)]
    exact (le_max_left _ _).trans ((le_abs_self _).trans hR)
  · intro ε hε
    filter_upwards [hcost ε hε] with R hR
    change |W (stage R)| ≤ _
    rw [abs_of_nonneg (hW _)]
    exact (le_max_right _ _).trans ((le_abs_self _).trans hR)

end QG.Scalar.Binding.ReceiptFarTensorMarkedWave
