import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularProfiles
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerCutoff
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularSeeds

/-! Paired determinant cutoffs for a single stored energy and momentum
window. The common envelope uses both orientations at equal weight. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.ScalarModel hiding coefficient
open QG.Canonical.BindingRanges
open scoped Classical ContDiff Topology

namespace QG.Scalar.Microscopic.StoredAngularCut

open StoredAngularProfiles StoredAngularHaar StoredPolygonCoordinates StoredAngularPull
open StoredPartnerGeometry StoredPartnerRegularity
open StoredPartnerColumns (count)
open StoredPartnerBands (centre)
open private bump bump_bound bump_center from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs
open private cutoffData coefficient leg raw raw_nonzero raw_smooth count_pos
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerCutoff
open private numerator mass from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerHalfDensity
open private asRotation asRotation_apply from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame

variable {c : Constants} {s : IdleLaw.Setting} {e m τ C t δ a : ℝ}
  {W : Fin 3 → ℝ → ℝ} {odd : Bool}

private def pairCut (ha : 0 < a) (q : ℝ) : ℝ :=
  bump a (show 0 < a/2 by positivity) q + bump a (show 0 < a/2 by positivity) (-q)

private theorem pairCut_even (ha : 0 < a) : Function.Even (pairCut ha) := by
  intro q
  simp only [pairCut, neg_neg, add_comm]

private theorem pairCut_zero (ha : 0 < a) {q : ℝ} (hq : |q| < a/2) :
    pairCut ha q = 0 := by
  have hz (r : ℝ) (hr : |r| < a/2) : bump a (show 0 < a/2 by positivity) r = 0 := by
    by_contra h
    have hb := bump_bound h
    linarith only [(abs_lt.mp hr).2, (abs_lt.mp hb).1]
  unfold pairCut
  rw [hz q hq, hz (-q) (by simpa only [abs_neg] using hq), add_zero]

private theorem pairCut_nonzero (ha : 0 < a) {q : ℝ} (h : |q| = a) : pairCut ha q ≠ 0 := by
  have hz : bump a (show 0 < a/2 by positivity) (-a) = 0 := by
    by_contra hn
    have hb := bump_bound hn
    linarith only [(abs_lt.mp hb).1, ha]
  have hp : q = a ∨ q = -a := by rcases abs_choice q with hp | hp <;> [left; right] <;> linarith
  rcases hp with rfl | rfl
  · simp [pairCut, bump_center, hz]
  · simp [pairCut, bump_center, hz]

private def gate (W : Fin 3 → ℝ → ℝ) (ha : 0 < a) (y : Shell (count odd)) : ℂ :=
  pairCut ha (StoredAngularFrame.orientation W y)

private theorem gate_diff (hW : ∀ j, ContDiff ℝ ∞ (W j)) (ha : 0 < a) :
    ContDiff ℝ ∞ (gate (odd := odd) W ha) :=
  Complex.ofRealCLM.contDiff.comp
    (((bump a (show 0 < a/2 by positivity)).contDiff.comp (StoredAngularFrame.orientation_smooth hW)).add
      ((bump a (show 0 < a/2 by positivity)).contDiff.comp (StoredAngularFrame.orientation_smooth hW).neg))

variable (ht : 0 < t) (hδ : 0 < δ) (hsmall : 4*δ < t/count odd)
  (hband : Icc (t/count odd-3*δ) (t/count odd+3*δ) ⊆ BodyPlacement.partnerBand s C)
  (hbudget : |t-e| + 2*δ ≤ C*m^(-1+τ))

private def data (hW : ∀ j, ContDiff ℝ ∞ (W j)) {k₀ : Shell (count odd)}
    (h₀ : raw c t odd ht hδ k₀ ≠ 0) (hk₀ : StoredAngularFrame.orientation W (shape k₀) ≠ 0) :
    StoredPartnerHalfDensity.Data c s e m τ C odd := by
  let D := cutoffData (c := c) ht hδ hsmall hband hbudget
  let ha := abs_pos.mpr hk₀
  let A (P : Space3) (E : ℝ) (y : Shell (count odd)) := D.coefficient P E y * gate W ha y
  have read : numerator c A = numerator c D.coefficient * (gate W ha ∘ shape) := rfl
  have hsub : tsupport (numerator c A) ⊆ tsupport (numerator c D.coefficient) := by
    rw [read]
    exact tsupport_mul_subset_left
  refine ⟨A, ?_, ?_, ?_, hsub.trans D.regular, ?_, ?_, ?_⟩
  · intro P E y hy hp
    obtain ⟨u, hu, hread⟩ := D.angular P E y hy hp
    refine ⟨gate W ha y • u, Submodule.smul_mem _ _ hu, fun G hG => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hread G hG, A, gate,
      StoredAngularFrame.orientation_rotate W y hG, mul_comm]
  · intro k hk
    obtain ⟨_, hC, hR, _⟩ := D.regular (hsub hk)
    rw [read]
    exact (D.smooth _ (hsub hk)).mul ((gate_diff hW ha).contDiffAt.comp k (shape_contDiffAt hC hR.ne'))
  · rw [read]
    exact D.compact.mul_right
  · intro π k
    rw [show pull c A (k ∘ π) = pull c D.coefficient (k ∘ π) * gate W ha (shape (k ∘ π)) by
      unfold pull A; ring, D.perm, shape_perm]
    simp only [gate, StoredAngularFrame.orientation_perm, pull, A]
    ring
  · intro k hk
    exact D.support k (left_ne_zero_of_mul hk)
  · exact ⟨k₀, mul_ne_zero h₀ (Complex.ofReal_ne_zero.mpr (pairCut_nonzero ha rfl))⟩

/-- One pair of genuinely reflected shape cuts, based at an oriented
Cartesian tuple in the original energy and momentum window. -/
def envelope (hW : ∀ j, ContDiff ℝ ∞ (W j)) {k₀ : Shell (count odd)}
    (h₀ : raw c t odd ht hδ k₀ ≠ 0) (hk₀ : StoredAngularFrame.orientation W (shape k₀) ≠ 0) :
    PriceEnvelope c s e m τ C W odd := by
  let D := data ht hδ hsmall hband hbudget hW h₀ hk₀
  let L : ℂ := ↑((Real.sqrt (mass D))⁻¹)
  let P := StoredPartnerHalfDensity.profile D
  let A (p : Space3) (E : ℝ) (y : Shell (count odd)) := L * D.coefficient p E y
  have hread : P.fn = pull c A := by
    funext k
    change L * pull c D.coefficient k = _
    simp only [pull, A, mul_div_assoc]
  have hA (p : Space3) (E : ℝ) (y : Shell (count odd)) :
      A p E y = L * coefficient t odd ht hδ p E y * gate W (abs_pos.mpr hk₀) y := by
    dsimp only [A, D, data, cutoffData]
    ring
  have hsub : tsupport P.fn ⊆ tsupport (numerator c D.coefficient) := by
    apply closure_mono
    intro k hk
    exact fun h => hk (StoredPartnerHalfDensity.profile_eq_zero D h)
  refine ⟨⟨P.fn, P.smooth, P.compact, ?_, ?_, ?_, P.unit⟩, A, hread, P.perm, ?_,
    hsub.trans D.regular, P.support⟩
  · intro G hG k
    have hnorm : ‖QG.Canonical.PolygonView.rotate G (Body.momentum c k)‖ = ‖Body.momentum c k‖ := by
      rw [← asRotation_apply G hG (Body.momentum c k)]
      exact (asRotation G hG).val.norm_map (Body.momentum c k)
    simp only [hread, pull, momentum_spun, energy_spun c hG, shape_spun hG,
      halfDensity_spun c hG, hA, gate, StoredAngularFrame.orientation_rotate W _ hG, coefficient, leg,
      hnorm, spun_norm hG]
  · intro k
    simp only [hread, pull, momentum_neg, energy_neg, shape_neg, halfDensity_neg, hA, gate,
      StoredAngularFrame.orientation_neg, pairCut_even _ _, coefficient, leg, norm_neg, Pi.neg_apply]
  · intro k hk hz
    have hr := D.regular (hsub hk)
    have hc := ((StoredAngularFrame.orientation_smooth (n := count odd) hW).contDiffAt.comp k
      (shape_contDiffAt hr.2.1 hr.2.2.1.ne')).continuousAt
    have hb : ∀ᶠ q in 𝓝 k, |StoredAngularFrame.orientation W (shape q)| < |StoredAngularFrame.orientation W (shape k₀)| / 2 :=
      hc.abs.eventually (eventually_lt_nhds (by
        change |StoredAngularFrame.orientation W (shape k)| < _
        rw [hz, abs_zero]
        exact half_pos (abs_pos.mpr hk₀)))
    have hbad : k ∉ tsupport (numerator c D.coefficient) := notMem_tsupport_iff_eventuallyEq.mpr
      (hb.mono fun q hq => by
        change coefficient t odd ht hδ (Body.momentum c q) (Body.energy c q) (shape q) *
          gate W (abs_pos.mpr hk₀) (shape q) = 0
        rw [gate, pairCut_zero (abs_pos.mpr hk₀) hq, Complex.ofReal_zero, mul_zero])
    exact hbad (hsub hk)
  · intro p E y G hG
    simp only [hA, coefficient, leg, gate, StoredAngularFrame.orientation_rotate W y hG, spun_norm hG]

/-- Construct the common envelope at the literal original price, for either
scalar count, whenever its equal-frequency centre lies inside the band. -/
theorem exists_envelope (hroom : StoredPartnerBands.room s e C) (he : 0 < e)
    (hm : 0 < m) (hC : 0 < C) (odd : Bool) :
    ∃ W : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (W i)) ∧
      Nonempty (PriceEnvelope c s e m τ C W odd) := by
  let l := PartnerPorts.bandScale s / C
  let u := C * PartnerPorts.bandScale s
  let N : ℝ := count odd
  have hn : 0 < N := Nat.cast_pos.mpr (count_pos odd)
  have hs : e/N ∈ interior (Icc l u) := hroom odd
  rw [interior_Icc] at hs
  let margin := min (min (u-e/N) (e/N-l)) (min (e/N) (C*m^(-1+τ)))
  have hb : 0 < C*m^(-1+τ) := mul_pos hC (Real.rpow_pos_of_pos hm _)
  have hr : 0 < margin := lt_min (lt_min (sub_pos.mpr hs.2) (sub_pos.mpr hs.1))
    (lt_min (div_pos he hn) hb)
  have hhi : margin ≤ u-e/N := (min_le_left _ _).trans (min_le_left _ _)
  have hlo : margin ≤ e/N-l := (min_le_left _ _).trans (min_le_right _ _)
  have hhe : margin ≤ e/N := (min_le_right _ _).trans (min_le_left _ _)
  have hhb : margin ≤ C*m^(-1+τ) := (min_le_right _ _).trans (min_le_right _ _)
  let δ := margin/8
  have hδ : 0 < δ := div_pos hr (by norm_num)
  have hsmall : 4*δ < e/count odd := by change 4*(margin/8) < e/N; linarith
  have hband : Icc (e/count odd-3*δ) (e/count odd+3*δ) ⊆ BodyPlacement.partnerBand s C := by
    intro v hv
    change v ∈ Icc l u
    change e/N-3*(margin/8) ≤ v ∧ v ≤ e/N+3*(margin/8) at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hbudget : |e-e| + 2*δ ≤ C*m^(-1+τ) := by
    simp only [sub_self, abs_zero, zero_add, δ]
    linarith
  let V := {k : Shell (count odd) | raw c e odd he hδ k ≠ 0}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro k hk
    have h := (raw_smooth (c := c) hsmall (k := k) (subset_tsupport _ hk)).continuousAt
    exact h.eventually_ne hk
  have hn₄ : 4 ≤ count odd := by cases odd <;> decide
  obtain ⟨k, hk, W, hW, ho⟩ := StoredAngularSeeds.exists_oriented hn₄ hV
    ⟨centre c e odd, raw_nonzero he hδ odd⟩
  exact ⟨W, hW, ⟨envelope he hδ hsmall hband hbudget hW hk ho⟩⟩

end QG.Scalar.Microscopic.StoredAngularCut
