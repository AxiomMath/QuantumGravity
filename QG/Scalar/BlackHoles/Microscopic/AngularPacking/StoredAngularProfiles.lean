import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularHaar
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerColumns

/-! The entire canonical matrix-element basis on a common physical
price envelope, in both reflected shape characters. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BindingRanges
open scoped Classical ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace QG.Scalar.Microscopic.StoredAngularProfiles

open StoredPolygonCoordinates StoredAngularAction StoredAngularHaar StoredPartnerRegularity
open StoredPartnerColumns (Profile count)
open private partnerShellNeg from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

variable {c : Constants} {s : IdleLaw.Setting} {μ : Measure Mat3} {e m τ C : ℝ}
  {W : Fin 3 → ℝ → ℝ} {odd : Bool}

structure PriceEnvelope (c : Constants) (s : IdleLaw.Setting) (e m τ C : ℝ)
    (W : Fin 3 → ℝ → ℝ) (odd : Bool) extends Envelope W (count odd) where
  coefficient : Space3 → ℝ → Shell (count odd) → ℂ
  read : fn = pull c coefficient
  perm : ∀ (π : Equiv.Perm (Fin (count odd))) k, fn (k ∘ π) = fn k
  angular_const : ∀ P E y {G : Mat3}, spinFrame G → coefficient P E (spun G y) = coefficient P E y
  regular : tsupport fn ⊆ {k | Regular c k}
  support : ∀ k, fn k ≠ 0 →
    (∀ j, frequency c (k j) ∈ BodyPlacement.partnerBand s C) ∧
    |Body.energy c k-e| + ‖Body.momentum c k‖ ≤ C*m^(-1+τ)

variable (D : PartnerFrame.Data s μ) (U : PriceEnvelope c s e m τ C W odd)
  (hW : ∀ i, ContDiff ℝ ∞ (W i))

/-- Each constructed envelope has a nonzero point in both reflected patches. -/
theorem reflected_support : ∃ k, U.fn k ≠ 0 ∧ U.fn (-k) ≠ 0 ∧
    0 < StoredAngularFrame.orientation W (shape k) ∧
    StoredAngularFrame.orientation W (shape (-k)) < 0 := by
  have hn : ∃ k, U.fn k ≠ 0 := by
    by_contra! hz
    simpa [hz] using U.unit
  obtain ⟨k, hk⟩ := hn
  have ho := U.oriented _ (subset_tsupport _ hk)
  have hr : StoredAngularFrame.orientation W (shape (-k)) =
      -StoredAngularFrame.orientation W (shape k) := by
    rw [StoredPartnerGeometry.shape_neg, StoredAngularFrame.orientation_neg]
  rcases lt_or_gt_of_ne ho with h | h
  · refine ⟨-k, fun hz => hk ((U.even k).symm.trans hz), ?_, ?_, ?_⟩
    · simpa only [neg_neg] using hk
    · rw [hr]; exact neg_pos.mpr h
    · simpa only [neg_neg] using h
  · exact ⟨k, hk, fun hz => hk ((U.even k).symm.trans hz), h, hr.trans_lt (neg_neg_of_pos h)⟩

def factor (j : Fin D.n × Bool) (y : Shell (count odd)) : ℂ :=
  D.section (j.1, j.2, odd) (StoredAngularFrame.frame W y) (label W false y)

def wave (j : Fin D.n × Bool) (k : Shell (count odd)) : ℂ :=
  U.fn k * factor (W := W) (odd := odd) D j (shape k)

theorem factor_perm (j : Fin D.n × Bool) (y : Shell (count odd))
    (π : Equiv.Perm (Fin (count odd))) :
    factor (W := W) (odd := odd) D j (y ∘ π) = factor (W := W) (odd := odd) D j y := by
  simp only [factor, StoredAngularFrame.frame_perm, label, StoredAngularFrame.orientation_perm]

theorem factor_reflect (j : Fin D.n × Bool) {y : Shell (count odd)}
    (hy : StoredAngularFrame.orientation W y ≠ 0) :
    factor (W := W) (odd := odd) D j (-y) =
      PartnerFrame.character (j.2, odd) (true,false) * factor (W := W) (odd := odd) D j y := by
  simp only [factor, StoredAngularFrame.frame_neg hy, label_neg false hy]
  exact section_reflection D (j.1, j.2, odd) _ (label W false y)

theorem wave_reflect (j : Fin D.n × Bool) (k : Shell (count odd)) :
    wave D U j (-k) = PartnerFrame.character (j.2, odd) (true,false) * wave D U j k := by
  rw [wave, U.even, StoredPartnerGeometry.shape_neg, wave]
  by_cases h : U.fn k = 0
  · simp [h]
  · rw [factor_reflect D j (U.oriented _ (subset_tsupport _ h))]
    ring

theorem wave_permute (j : Fin D.n × Bool) (π : Equiv.Perm (Fin (count odd))) (k : Shell (count odd)) :
    wave D U j (k ∘ π) = wave D U j k := by
  rw [wave, U.perm, StoredPartnerGeometry.shape_perm, factor_perm, wave]

include hW in
private theorem factor_smooth (j : Fin D.n × Bool) {y : Shell (count odd)}
    (hy : StoredAngularFrame.orientation W y ≠ 0) :
    ContDiffAt ℝ ∞ (factor (W := W) (odd := odd) D j) y := by
  have hb := (degree_smooth (D.angular j.1)).contDiffAt.comp y (StoredAngularFrame.frame_smooth hW hy)
  apply (hb.mul (contDiffAt_const (c := PartnerFrame.character (j.2,odd) (label W false y)))).congr_of_eventuallyEq
  have hc := (StoredAngularFrame.orientation_smooth (n := count odd) hW).continuous.continuousAt (x := y)
  rcases lt_or_gt_of_ne hy with hn | hp
  · filter_upwards [hc.eventually (eventually_lt_nhds hn)] with z hz
    simp [factor, PartnerFrame.Data.section, label, hn, hz]
  · filter_upwards [hc.eventually (eventually_gt_nhds hp)] with z hz
    simp [factor, PartnerFrame.Data.section, label, not_lt_of_ge hp.le, not_lt_of_ge hz.le]

include hW in
theorem wave_smooth (j : Fin D.n × Bool) :
    ContDiff ℝ ∞ (wave D U j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k ∈ tsupport U.fn
  · obtain ⟨_, hC, hR, _⟩ := U.regular hk
    exact U.smooth.contDiffAt.mul
      ((factor_smooth (W := W) (odd := odd) D hW j (U.oriented k hk)).comp k (shape_contDiffAt hC hR.ne'))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hk] with q hq
    simp [wave, hq]

theorem wave_compact (j : Fin D.n × Bool) : HasCompactSupport (wave D U j) :=
  U.compact.mul_right

include hW in
/-- Every fixed stored column has a finite squared derivative integral on
its original Cartesian sector, at each finite derivative order. -/
theorem wave_derivative_integrable (q : ℕ) (j : Fin D.n × Bool) :
    Integrable (fun k => ‖iteratedFDeriv ℝ q (wave D U j) k‖^2) volume := by
  have hs : ContDiff ℝ q (wave D U j) := (wave_smooth D U hW j).of_le (by simp)
  have hc := hs.continuous_iteratedFDeriv'.norm.pow 2
  have hk := ((wave_compact D U j).iteratedFDeriv (𝕜 := ℝ) q).comp_left
    (g := fun a => ‖a‖^2) (by simp)
  exact hc.integrable_of_hasCompactSupport hk

private theorem count_pos : 0 < count odd := by cases odd <;> decide

theorem wave_angular (j : Fin D.n × Bool) : BodyPlacement.PolygonAngular (c := c) s (wave D U j) := by
  let A (P : Space3) (E : ℝ) (y : Shell (count odd)) :=
    U.coefficient P E y * factor (W := W) (odd := odd) D j y
  have hA : wave D U j = pull c A := by
    funext k
    rw [wave, U.read, pull, pull]
    dsimp only [A]
    ring
  rw [hA]
  apply StoredPolygonCoordinates.angular count_pos
  intro P E y _ _
  let a := (U.coefficient P E y * PartnerFrame.character (j.2, odd) (label W false y)) •
    (fun G => D.basis j.1 (G * StoredAngularFrame.frame W y))
  refine ⟨a, Submodule.smul_mem _ _ (degree_right_translate (D.angular j.1) _), fun G hG => ?_⟩
  simp only [a, Pi.smul_apply, smul_eq_mul, A, U.angular_const P E y hG, factor,
    StoredAngularFrame.frame_rotate W y hG, label_rotate W false y hG, PartnerFrame.Data.section]
  ring

theorem wave_forward {G : Mat3} (hG : spinFrame G) (j : Fin D.n × Bool) (k : Shell (count odd)) :
    wave D U j k = ∑ i : Fin D.n,
      D.rotation G (i, j.2, odd) (j.1, j.2, odd) * wave D U (i,j.2) (spun G k) := by
  by_cases hz : U.fn k = 0
  · simp only [wave, U.rotate hG, hz, zero_mul, mul_zero, Finset.sum_const_zero]
  · let y := shape k
    have ho := U.oriented _ (subset_tsupport _ hz)
    have h := section_forward D (H := StoredAngularFrame.frame W y) hG
      (StoredAngularFrame.frame_proper ho) (j.1, j.2, odd) (label W false y)
    rw [Fintype.sum_prod_type] at h
    have hsum (i : Fin D.n) :
        (∑ b : PartnerFrame.Signs, D.rotation G (i,b) (j.1,j.2,odd) *
          D.section (i,b) (G * StoredAngularFrame.frame W y) (label W false y)) =
        D.rotation G (i,j.2,odd) (j.1,j.2,odd) *
          D.section (i,j.2,odd) (G * StoredAngularFrame.frame W y) (label W false y) := by
      rw [Finset.sum_eq_single (j.2,odd)]
      · intro b _ hb
        simp [PartnerFrame.Data.rotation, hb]
      · simp
    simp_rw [hsum] at h
    simp only [wave, U.rotate hG, StoredAngularPull.shape_spun hG, factor,
      StoredAngularFrame.frame_rotate W (shape k) hG, label_rotate W false (shape k) hG]
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem factor_pair_same (i j : Fin D.n) (a : Bool) (k : Shell (count odd)) :
    conj (wave D U (i,a) k) * wave D U (j,a) k =
      (‖U.fn k‖^2 : ℂ) * (conj (D.basis i (StoredAngularFrame.frame W (shape k))) *
      D.basis j (StoredAngularFrame.frame W (shape k))) := by
  have h : (‖U.fn k‖^2 : ℂ) = conj (U.fn k) * U.fn k := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [h]
  cases a <;> cases hb : decide (StoredAngularFrame.orientation W (shape k) < 0) <;>
    simp [wave, factor, PartnerFrame.Data.section, PartnerFrame.character, label, hb, map_mul] <;> ring

include hW in
theorem wave_gram (hμ : uniformFrames μ) (i j : Fin D.n × Bool) :
    (∫ k, conj (wave D U i k) * wave D U j k) = if i = j then 1 else 0 := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  by_cases hab : a = b
  · subst b
    simp_rw [factor_pair_same]
    simpa using basis_gram hW U.toEnvelope hμ D i j
  · rw [ite_eq_right (fun he => hab (congrArg Prod.snd he))]
    let f (k : Shell (count odd)) := conj (wave D U (i,a) k) * wave D U (j,b) k
    have hf (k : Shell (count odd)) : f (-k) = -f k := by
      dsimp [f]
      rw [wave_reflect, wave_reflect]
      cases a <;> cases b <;> simp_all [PartnerFrame.character]
    have hF : Measurable f := (Complex.continuous_conj.comp
      (wave_smooth D U hW (i,a)).continuous).measurable.mul
      (wave_smooth D U hW (j,b)).continuous.measurable
    have hR := partnerShellNeg (count odd)
    have hneg := integral_map (μ := volume) hR.measurable.aemeasurable (f := f) hF.aestronglyMeasurable
    rw [hR.map_eq] at hneg
    simp_rw [hf, integral_neg] at hneg
    exact CharZero.eq_neg_self_iff.mp hneg

/-- A normalized stored scalar column for one matrix element and one
reflection character. Every member uses the same radial envelope. -/
def profile (hμ : uniformFrames μ) (j : Fin D.n × Bool) : Profile c s e m τ C odd where
  fn := wave D U j
  smooth := wave_smooth D U hW j
  compact := wave_compact D U j
  perm := wave_permute D U j
  angular := wave_angular D U j
  support k hk := U.support k (left_ne_zero_of_mul hk)
  unit := by
    have h := wave_gram D U hW hμ j j
    rw [ite_eq_left rfl] at h
    simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
    exact Complex.ofReal_injective ((integral_ofReal (f := fun k => ‖wave D U j k‖^2)).symm.trans h)

end QG.Scalar.Microscopic.StoredAngularProfiles
