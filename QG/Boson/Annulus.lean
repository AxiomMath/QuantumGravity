import QG.Boson.Annulus.InverseSlice
import QG.Boson.Labels
import QG.Boson.TensorTests.Screen
import QG.ScalarModel.WickField

noncomputable section
open Filter
open scoped ComplexConjugate SchwartzMap ContDiff
namespace QG.Boson
open ScalarModel Annulus
open TensorTests (screenCoordinate contDiffAt_screenCoordinate)

private def sourceWeight (h : ℝ) (a : Component) (k : Space3) : ℂ :=
  match a with
  | .inl _ => (Real.sqrt (2 * h * ‖k‖) / ‖k‖ : ℝ)
  | .inr _ => -Complex.I * Real.sqrt (2 * h * ‖k‖)

private def projectedSource (h : ℝ) (a c : Component) (b : Space3 → ℂ) (k : Space3) : ℂ :=
  sourceWeight h c k * (b k * screenCoordinate a k c)

private theorem sourceWeight_contDiffAt {h : ℝ} (hh : 0 < h) (c : Component)
    {k : Space3} (hk : k ≠ 0) : ContDiffAt ℝ ∞ (sourceWeight h c) k := by
  have hn : ContDiffAt ℝ ∞ (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
  have hr : ContDiffAt ℝ ∞ (fun x : Space3 => Real.sqrt (2 * h * ‖x‖)) k :=
    (contDiffAt_const.mul hn).sqrt (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hk))
  rcases c with ij | u
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp k
      (hr.div hn (norm_ne_zero_iff.mpr hk))
  · exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp k hr)

private theorem projectedSource_contDiff {h : ℝ} (hh : 0 < h) (a c : Component) {b : Space3 → ℂ}
    (hs : ContDiff ℝ ∞ b) (hz : 0 ∉ tsupport b) : ContDiff ℝ ∞ (projectedSource h a c b) := by
  apply contDiff_iff_contDiffAt.2
  intro k
  by_cases hk : k = 0
  · subst k
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with k hk
    simp [projectedSource, hk]
  · exact (sourceWeight_contDiffAt hh c hk).mul (hs.contDiffAt.mul (contDiffAt_screenCoordinate a c hk))

private theorem projectedSource_compact (h : ℝ) (a c : Component) {b : Space3 → ℂ}
    (hc : HasCompactSupport b) : HasCompactSupport (projectedSource h a c b) :=
  (hc.mul_right (f' := fun k => screenCoordinate a k c)).mul_left (f := sourceWeight h c)

private theorem projectedSource_screen (h : ℝ) (a : Component) (b : Space3 → ℂ) (k : Space3) :
    Screen k (fun c => projectedSource h a c b k) := by
  simpa only [Screen, tt, projectedSource, sourceWeight, Pi.smul_apply, smul_eq_mul] using
    screen_smul (sourceWeight h (tt 0 0) k) (screen_smul (b k) (TensorTests.screenCoordinate_screen a k))

private def sliceLabel (s : Slice) : Label := ((s.1, 0), (0, s.2))

private theorem transform_zero (k : Space3) : transform (0 : Test) k = 0 := by
  rw [← Labels.transformSchwartz_apply, map_zero, zero_apply]

private theorem commutingShift_sliceLabel (s : Slice) : commutingShift (sliceLabel s) = 0 := by
  funext k a
  rcases a with ⟨i, j⟩ | u
  · change (if tt i j = sc then _ else transform (0 : Test) k) = 0
    rw [ite_eq_right (by simp [tt, sc] : tt i j ≠ sc), transform_zero]
  · cases u
    change (if sc = sc then ‖k‖ * transform (0 : Test) k else _) = 0
    rw [ite_eq_left rfl, transform_zero, mul_zero]

private def readWeight (h : ℝ) (c : Component) (k : Space3) : ℂ :=
  match c with
  | .inl _ => (‖k‖ : ℂ) / Real.sqrt (2 * h * ‖k‖)
  | .inr _ => Complex.I / Real.sqrt (2 * h * ‖k‖)

private theorem amplitude_sliceLabel (h : ℝ) (s : Slice) (k : Space3) (c : Component) :
    amplitude h (sliceLabel s) k c = readWeight h c k * fourierSlice s k c := by
  rcases c with ⟨i, j⟩ | u
  · change ((‖k‖ : ℂ) * transform (s.1.val i j) k + Complex.I * transform (0 : Test) k) /
        Real.sqrt (2 * h * ‖k‖) = _
    simp only [transform_zero, mul_zero, add_zero, readWeight, fourierSlice, Sum.elim_inl, div_eq_mul_inv]
    ring
  · change ((‖k‖ : ℂ) * transform (0 : Test) k + Complex.I * transform s.2 k) /
        Real.sqrt (2 * h * ‖k‖) = _
    simp only [transform_zero, mul_zero, zero_add, readWeight, fourierSlice, Sum.elim_inr, div_eq_mul_inv]
    ring

private theorem readWeight_sourceWeight {h : ℝ} (hh : 0 < h) (c : Component)
    {k : Space3} (hk : k ≠ 0) : readWeight h c k * sourceWeight h c k = 1 := by
  have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hr : (Real.sqrt (2 * h * ‖k‖) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr <| (Real.sqrt_pos.2 (by positivity [norm_pos_iff.2 hk])).ne'
  rcases c with ij | u
  · simp only [readWeight, sourceWeight, Complex.ofReal_div]
    field_simp [hn, hr]
  · simp only [readWeight, sourceWeight]
    field_simp [hr]
    rw [Complex.I_sq, neg_neg]

/-- An annular projected coordinate test has two commuting label amplitudes
supported in the original or reflected support. -/
theorem annular_label_with_support {h : ℝ} (hh : 0 < h) (a : Component) (b : Space3 → ℂ)
    (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hz : 0 ∉ tsupport b) :
    ∃ z w : Label, commutingShift z = 0 ∧ commutingShift w = 0 ∧
      (fun k => b k • screenCoordinate a k) = amplitude h z + Complex.I • amplitude h w ∧
      (∀ k, k ∉ tsupport b → -k ∉ tsupport b → amplitude h z k = 0 ∧ amplitude h w k = 0) := by
  let u : Component → 𝓢(Space3, ℂ) := fun c =>
    (projectedSource_compact h a c hc).toSchwartzMap (projectedSource_contDiff hh a c hs hz)
  have hu (k : Space3) : Screen k (fun c => u c k) := projectedSource_screen h a b k
  obtain ⟨s, hs'⟩ := fourierSlice_preimage (fun c => fixedPart (u c)) (fixedPart_screen hu)
    (fun c k => fixedPart_reflect (u c) k)
  obtain ⟨t, ht'⟩ := fourierSlice_preimage (fun c => otherFixedPart (u c)) (otherFixedPart_screen hu)
    (fun c k => otherFixedPart_reflect (u c) k)
  refine ⟨sliceLabel s, sliceLabel t, commutingShift_sliceLabel s, commutingShift_sliceLabel t, ?_, ?_⟩
  · funext k c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, amplitude_sliceLabel, hs', ht']
    rw [show readWeight h c k * fixedPart (u c) k +
        Complex.I * (readWeight h c k * otherFixedPart (u c) k) =
        readWeight h c k * (fixedPart (u c) k + Complex.I * otherFixedPart (u c) k) by ring,
      fixedParts_sum]
    change b k * screenCoordinate a k c = readWeight h c k * projectedSource h a c b k
    rw [projectedSource, ← mul_assoc]
    by_cases hk : k = 0
    · subst k
      simp [image_eq_zero_of_notMem_tsupport hz]
    · rw [readWeight_sourceWeight hh c hk, one_mul]
  · intro k hk hnk
    have hzero (x : Space3) (hx : x ∉ tsupport b) (c : Component) : u c x = 0 := by
      change projectedSource h a c b x = 0
      simp [projectedSource, image_eq_zero_of_notMem_tsupport hx]
    constructor <;> funext c
    · rw [amplitude_sliceLabel, hs', fixedPart_zero (hzero k hk c) (hzero (-k) hnk c), mul_zero]
      rfl
    · rw [amplitude_sliceLabel, ht', otherFixedPart_zero (hzero k hk c) (hzero (-k) hnk c), mul_zero]
      rfl

theorem annular_label {h : ℝ} (hh : 0 < h) (a : Component) (b : Space3 → ℂ)
    (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hz : 0 ∉ tsupport b) :
    ∃ z w : Label, commutingShift z = 0 ∧ commutingShift w = 0 ∧
      (fun k => b k • screenCoordinate a k) = amplitude h z + Complex.I • amplitude h w := by
  obtain ⟨z, w, hz', hw', hsum, _⟩ := annular_label_with_support hh a b hs hc hz
  exact ⟨z, w, hz', hw', hsum⟩

end QG.Boson
