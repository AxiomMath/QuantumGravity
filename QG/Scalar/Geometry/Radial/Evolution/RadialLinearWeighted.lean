import QG.Scalar.Geometry.Radial.Evolution.RadialLinearRawRates
import QG.Scalar.Geometry.Radial.Evolution.RadialInstalledPairing

/-! Conjugation on the exact strong L² rate and assembly of the signed
variation required by the installed inverse consumer. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
open private rawProfile_prices from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumClosure
open private radial_memLp_mul_of_sup from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private abbrev sqrtWeight (A : Canonical.BH.Continuation g J) (t : ℝ)
    (i : RadialEnergySlotSix) (x : Space3) : ℝ :=
  Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2)

private abbrev sqrtWeightRate (A : Canonical.BH.Continuation g J) (t : ℝ)
    (i : RadialEnergySlotSix) (x : Space3) : ℝ :=
  deriv (fun s => sqrtWeight A s i x) t

private theorem radial_spatial_sqrt_weight {m M B : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    {f : Function3} (hf : RadialCoefficientJets B f) (h : ∀ x, m ≤ f x ∧ f x ≤ M) :
    ContDiff ℝ 1 (fun x => Real.sqrt (f x)) ∧
      (∀ x, ‖Real.sqrt (f x)‖ ≤ Real.sqrt M) ∧
      ∀ k x, ‖partialD (fun y => Real.sqrt (f y)) k x‖ ≤ B / (2 * Real.sqrt m) := by
  refine ⟨(hf.smooth 1).sqrt (fun x => (hm.trans_le (h x).1).ne'), ?_, ?_⟩
  · intro x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (h x).2
  · intro k x
    have hp := hm.trans_le (h x).1
    have hd := ((hf.smooth 1).differentiable one_ne_zero x).hasFDerivAt.sqrt hp.ne'
    have he : partialD (fun y => Real.sqrt (f y)) k x = partialD f k x / (2 * Real.sqrt (f x)) := by
      rw [partialD, hd.fderiv, smul_apply, smul_eq_mul, partialD]
      ring
    rw [he, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (f x))]
    exact div_le_div₀ hB (hf.bound [k] (by simp) x) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h x).1) (by norm_num))

private theorem radial_linear_spatial (t : ℝ) (w : Amp) (hw : SmoothEnergy (toEnergy units w))
    {D : ℝ} (hD : 0 ≤ D) (hH : ∀ i, ContDiff ℝ 1 (sqrtWeight A t i) ∧
      (∀ x, ‖sqrtWeight A t i x‖ ≤ D) ∧ ∀ k x, ‖partialD (sqrtWeight A t i) k x‖ ≤ D) :
    ∀ i, ContDiff ℝ 1 (radialSymmetrizedProfileSix A t w i) ∧
      ∀ k, MemLp (partialD (radialSymmetrizedProfileSix A t w i) k) 2 volume := by
  intro i
  let u := rawRadialProfileSix (toEnergy units w) i
  have hU := rawProfile_prices hw i
  refine ⟨(hH i).1.mul hU.1, fun k => ?_⟩
  have hDiff : MemLp (partialD u k) 2 volume := by
    rcases i with ⟨⟨l,c⟩,a⟩
    have hl : (k :: List.ofFn l.2).length ≤ 7 := by
      simp only [List.length_cons, List.length_ofFn]; omega
    cases a with
    | none => exact (radial_velocity_word_l2 (k :: List.ofFn l.2) hl hw c).1
    | some a =>
      simpa only [u, rawRadialProfileSix, spatialDerivative, List.foldr_append,
        List.foldr_cons, List.foldr_nil] using
        (radial_position_word_l2 (m := 7) ((k :: List.ofFn l.2) ++ [a]) (by simp)
          (by simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using hl)
          hw c).1
  have h1 := (radial_memLp_mul_of_sup ((hH i).1.continuous) hDiff hD
    (hH i).2.1 (le_refl _)).1
  have h2 := (radial_memLp_mul_of_sup (partialD_smooth (m := 0) (hH i).1 k).continuous
    hU.2.1 hD ((hH i).2.2 k) (le_refl _)).1
  apply (h1.add h2).ae_eq
  exact .of_forall fun x => by
    change sqrtWeight A t i x * partialD u k x + partialD (sqrtWeight A t i) k x * u x =
      partialD (fun y => sqrtWeight A t i y * u y) k x
    rw [partialD_mul ((hH i).1.differentiable one_ne_zero x) (hU.1.differentiable one_ne_zero x)]
    ring

private theorem radial_linear_weighted_equation (t : ℝ) (w : Amp) (F : Phase)
    (R V U : RadialEnergySlotSix → RadialLinearL2) {D B m : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hm : 0 < m)
    (hw : SmoothEnergy (toEnergy units w))
    (hNorm : m * xNorm 6 (toEnergy units w) ^ 2 ≤ ∑ i, ‖U i‖ ^ 2)
    (hPrice : ∀ i, ‖R i‖ ≤ B * xNorm 6 (toEnergy units w))
    (hRaw : ∀ i, ⇑(radialLinearSlot F i) =ᵐ[volume] fun x => R i x + ∑ k, ∑ j,
      radialRawPrincipalSix A t k x i j * partialD (rawRadialProfileSix (toEnergy units w) j) k x)
    (hV : ∀ i, ⇑(V i) =ᵐ[volume] fun x => sqrtWeight A t i x * radialLinearSlot F i x +
      sqrtWeightRate A t i x * rawRadialProfileSix (toEnergy units w) i x)
    (hMargin : ∀ x c b, 0 ≤ radialPrincipalWeight A t x c b)
    (hTime : ∀ i, AEStronglyMeasurable (sqrtWeightRate A t i) volume ∧
      ∀ x, ‖sqrtWeightRate A t i x‖ ≤ D)
    (hH : ∀ i, ContDiff ℝ 1 (sqrtWeight A t i) ∧
      (∀ x, ‖sqrtWeight A t i x‖ ≤ D) ∧ ∀ k x, ‖partialD (sqrtWeight A t i) k x‖ ≤ D)
    (hP : ∀ k i j, Continuous (fun x => radialSymmetricPrincipalSix A t k x i j) ∧
      ∀ x, ‖radialSymmetricPrincipalSix A t k x i j‖ ≤ D) :
    let L := 4 * (Fintype.card RadialEnergySlotSix : ℝ) *
      (D * B + D + (Fintype.card Axis : ℝ) * (Fintype.card RadialEnergySlotSix : ℝ) * D ^ 2) ^ 2 / m
    ∃ Q : RadialEnergySlotSix → RadialLinearL2,
      (∀ i, ⇑(V i) =ᵐ[volume] fun x => Q i x + ∑ k, ∑ j,
        radialSymmetricPrincipalSix A t k x i j *
          partialD (radialSymmetrizedProfileSix A t w j) k x) ∧
      (∑ i, ‖Q i‖ ^ 2) ≤ L * ∑ i, ‖U i‖ ^ 2 := by
  intro L
  let u := rawRadialProfileSix (toEnergy units w)
  let G := xNorm 6 (toEnergy units w)
  have hu (i) := rawProfile_prices hw i
  have hR (i) : MemLp (R i : Function3) 2 volume ∧ lpNorm (R i : Function3) 2 volume ≤ B * (2 * G) := by
    refine ⟨Lp.memLp _, ?_⟩
    rw [← toReal_eLpNorm, ← Lp.norm_def]
    exact (hPrice i).trans (mul_le_mul_of_nonneg_left
      (by dsimp only [G]; linarith [xNorm_nonneg 6 (toEnergy units w)]) hB)
  obtain ⟨hQ, hBudget⟩ := radial_conjugated_remainder_budget A t u (fun i => ⇑(R i))
    (sqrtWeightRate A t) hD (fun i => (hu i).2) hR hTime hH hP
  let Q (i : RadialEnergySlotSix) (x : Space3) := sqrtWeight A t i x * R i x +
    sqrtWeightRate A t i x * u i x - ∑ k, ∑ j,
      radialSymmetricPrincipalSix A t k x i j * partialD (sqrtWeight A t j) k x * u j x
  refine ⟨fun i => (hQ i).toLp (Q i), ?_, hBudget.trans ?_⟩
  · intro i
    filter_upwards [hV i, hRaw i, (hQ i).coeFn_toLp] with x hVx hRx hQx
    change _ = Q i x at hQx
    rw [hVx, hRx, hQx, mul_add, Finset.mul_sum]
    have hS : (∑ k, ∑ j, radialSymmetricPrincipalSix A t k x i j *
        partialD (radialSymmetrizedProfileSix A t w j) k x) =
        (∑ k, ∑ j, radialSymmetricPrincipalSix A t k x i j * partialD (sqrtWeight A t j) k x * u j x) +
        (∑ k, sqrtWeight A t i x * ∑ j,
          radialRawPrincipalSix A t k x i j * partialD (u j) k x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ * partialD (fun y => sqrtWeight A t j y * u j y) k x = _
      rw [partialD_mul ((hH j).1.differentiable one_ne_zero x) ((hu j).1.differentiable one_ne_zero x)]
      rw [show sqrtWeight A t i x * (radialRawPrincipalSix A t k x i j * partialD (u j) k x) =
        (sqrtWeight A t i x * radialRawPrincipalSix A t k x i j) * partialD (u j) k x by ring,
        radial_principal_conjugation A t k x i j (hMargin x)]
      ring
    rw [hS]
    dsimp only [Q]
    ring
  · have hr : G ^ 2 ≤ (∑ i, ‖U i‖ ^ 2) / m := (le_div_iff₀ hm).2
      (by rw [mul_comm]; exact hNorm)
    rw [mul_pow]
    let N : ℝ := (Fintype.card RadialEnergySlotSix : ℝ)
    let C : ℝ := D * B + D + (Fintype.card Axis : ℝ) * N * D ^ 2
    change N * C ^ 2 * (2 ^ 2 * G ^ 2) ≤ (4 * N * C ^ 2 / m) * ∑ i, ‖U i‖ ^ 2
    have hN : 0 ≤ N := Nat.cast_nonneg _
    calc
      _ ≤ N * C ^ 2 * (2 ^ 2 * ((∑ i, ‖U i‖ ^ 2) / m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by norm_num))
          (mul_nonneg hN (sq_nonneg _))
      _ = _ := by ring

/-- The strong square-root weighted profile and its exact product-rule
rate on the signed slab. The free rate takes values in the completed
order-six phase. -/
def RadialLinearProfileTime (A : Canonical.BH.Continuation g J) (d T : ℝ)
    (w : ℝ → Amp) (F : ℝ → Phase) : Prop :=
  ∃ U V : ℝ → RadialEnergySlotSix → RadialLinearL2,
    ∀ s ∈ Icc (-T) T, ∀ i,
      HasDerivAt (fun t => U t i) (V s i) s ∧
      ⇑(U s i) =ᵐ[volume] radialSymmetrizedProfileSix A (d+s) (w s) i ∧
      ⇑(V s i) =ᵐ[volume] fun x =>
        sqrtWeight A (d+s) i x * radialLinearSlot (F s) i x +
          sqrtWeightRate A (d+s) i x * rawRadialProfileSix (toEnergy units (w s)) i x

/-- Assemble the exact equation and relative force budget in
`RadialVariationOn` from a strong profile and the four order-zero selected
rate identities. The bounds are uniform over paths on the same slab. -/
theorem radial_variation_on_of_selected_rates (A : Canonical.BH.Continuation g J)
    (d T : ℝ) {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hTime : ∀ t ∈ Icc (d-T) (d+T), ∀ i,
      AEStronglyMeasurable (sqrtWeightRate A t i) volume ∧
      ∀ x, ‖sqrtWeightRate A t i x‖ ≤ E) :
    ∃ m > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ), ∀ (w : ℝ → Amp) (F : ℝ → Phase),
      RadialLinearProfileTime A d T w F →
      (∀ s ∈ Icc (-T) T, ∃ r : SelectedScalarDirection A (Icc (d-T) (d+T)) C,
        r.t = d+s ∧ r.w = toEnergy units (w s) ∧ RadialSelectedPhaseRate r (F s)) →
      Nonempty (RadialVariationOn A d T m M L w) := by
  let K := Icc (d-T) (d+T)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨m₀, hm₀, M₀, _, hMargins⟩ := radial_principal_weight_margins_on_compact A hK
  obtain ⟨m, hm, M, hM, hNorm⟩ := radial_symmetrized_norm_comparison_on_compact A hK
  obtain ⟨B, hB, hR⟩ := radial_linear_raw_remainder (A := A) hK hC
  obtain ⟨D₀, hD₀, hJets⟩ := radial_principal_coefficient_jets_on_compact A hK
  obtain ⟨D₁, _, _, _, hPrincipal⟩ := radial_principal_coefficients_on_compact A hK
  let D := max E (max D₁ (max (Real.sqrt M₀) (D₀ / (2 * Real.sqrt m₀))))
  have hD : 0 ≤ D := hE.trans (le_max_left _ _)
  have hH (t : ℝ) (ht : t ∈ K) (i : RadialEnergySlotSix) :
      ContDiff ℝ 1 (sqrtWeight A t i) ∧ (∀ x, ‖sqrtWeight A t i x‖ ≤ D) ∧
        ∀ k x, ‖partialD (sqrtWeight A t i) k x‖ ≤ D := by
    obtain ⟨hs, h₁, h₂⟩ := radial_spatial_sqrt_weight hm₀ hD₀
      ((hJets t ht).2 i.1.2 i.2) (fun x => hMargins t ht x i.1.2 i.2)
    exact ⟨hs, fun x => (h₁ x).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))), fun k x => (h₂ k x).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  let L := 4 * (Fintype.card RadialEnergySlotSix : ℝ) *
    (D * B + D + (Fintype.card Axis : ℝ) * (Fintype.card RadialEnergySlotSix : ℝ) * D ^ 2) ^ 2 / m
  refine ⟨m, hm, M, hM, L, by positivity, fun w F hProfile hSelected => ?_⟩
  obtain ⟨U, V, hProfile⟩ := hProfile
  have hSub (s : ℝ) (hs : s ∈ Icc (-T) T) : d+s ∈ K :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hAt (s : ℝ) (hs : s ∈ Icc (-T) T) := hProfile s hs
  have hSmooth (s : ℝ) (hs : s ∈ Icc (-T) T) : SmoothEnergy (toEnergy units (w s)) := by
    obtain ⟨r, _, hr, _⟩ := hSelected s hs
    rw [← hr]; exact r.hw
  have hBound (s : ℝ) (hs : s ∈ Icc (-T) T) :=
    hNorm (d+s) (hSub s hs) (w s) (hSmooth s hs) (U s) (fun i => (hAt s hs i).2.1)
  have hEquation (s : ℝ) (hs : s ∈ Icc (-T) T) :
      ∃ Q : RadialEnergySlotSix → RadialLinearL2,
        (∀ i, ⇑(V s i) =ᵐ[volume] fun x => Q i x + ∑ k, ∑ j,
          radialSymmetricPrincipalSix A (d+s) k x i j *
            partialD (radialSymmetrizedProfileSix A (d+s) (w s) j) k x) ∧
        (∑ i, ‖Q i‖ ^ 2) ≤ L * ∑ i, ‖U s i‖ ^ 2 := by
    obtain ⟨r, ht, hw, hRate⟩ := hSelected s hs
    choose R hPrice hRaw using hR r (F s) hRate
    simp only [ht, hw, SelectedScalarDirection.weight] at hPrice hRaw
    exact radial_linear_weighted_equation (d+s) (w s) (F s) R (V s) (U s) hD hB hm
      (hSmooth s hs) (hBound s hs).1 hPrice hRaw (fun i => (hAt s hs i).2.2)
      (fun x c b => hm₀.le.trans (hMargins _ (hSub s hs) x c b).1)
      (fun i => ⟨(hTime _ (hSub s hs) i).1, fun x => ((hTime _ (hSub s hs) i).2 x).trans
        (le_max_left _ _)⟩) (hH _ (hSub s hs))
      (fun k i j => ⟨(hPrincipal _ (hSub s hs) k i j).1.continuous,
        fun x => ((hPrincipal _ (hSub s hs) k i j).2.1 x).trans
          ((le_max_left _ _).trans (le_max_right _ _))⟩)
  choose Q hEq hRemainder using fun (s : Icc (-T) T) => hEquation s s.2
  let remainder (s : ℝ) : RadialEnergySlotSix → RadialLinearL2 :=
    if hs : s ∈ Icc (-T) T then Q ⟨s,hs⟩ else 0
  exact ⟨⟨U, V, remainder, (fun s hs i => ⟨(hAt s hs i).1, (hAt s hs i).2.1⟩),
    (fun s hs => radial_linear_spatial (d+s) (w s) (hSmooth s hs) hD (hH _ (hSub s hs))),
    (fun s hs i => by simpa only [remainder, dite_eq_left hs] using hEq ⟨s,hs⟩ i),
    (fun s hs => by simpa only [remainder, dite_eq_left hs] using hRemainder ⟨s,hs⟩), hBound⟩⟩

/-- The exact prior-centred installed inverse, for both original
quadratures. The only path-specific inputs are the strong profile and
its selected order-zero readouts on the whole signed slab. -/
theorem compact_inverse_prior_orderSix_of_selected_rates
    (A : Canonical.BH.Continuation g J) (p : Prior) (n : ℕ) {K : Set ℝ}
    {T C E : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hCover : ∀ a ∈ K, |a - p.date| ≤ T)
    (hTime : ∀ t ∈ Icc (p.date-T) (p.date+T), ∀ i,
      AEStronglyMeasurable (sqrtWeightRate A t i) volume ∧
      ∀ x, ‖sqrtWeightRate A t i x‖ ≤ E)
    (hRate : ∀ j : Fin (p.count n), ∀ f ∈ ({p.e j, Complex.I • p.e j} : Set Amp),
      let w (s : ℝ) := (A.tangent (p.date+s) p.date).inverse f
      ∃ F : ℝ → Phase, RadialLinearProfileTime A p.date T w F ∧
        ∀ s ∈ Icc (-T) T,
          ∃ r : SelectedScalarDirection A (Icc (p.date-T) (p.date+T)) C,
            r.t = p.date+s ∧ r.w = toEnergy units (w s) ∧ RadialSelectedPhaseRate r (F s)) :
    ∃ B ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (p.count n),
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤ B ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤ B := by
  obtain ⟨m, hm, M, hM, L, hL, hVariation⟩ :=
    radial_variation_on_of_selected_rates A p.date T hC hE hTime
  apply compact_inverse_prior_orderSix_of_installed_radial_equation A p n hT hm hM hL hCover
  intro a ha j f hf
  obtain ⟨F, hF, hSelected⟩ := hRate j f hf
  refine ⟨hVariation _ _ hF hSelected, ?_⟩
  have hs := abs_le.mp (hCover a ha)
  obtain ⟨r, _, hr, _⟩ := hSelected (a-p.date) hs
  change r.w = toEnergy units ((A.tangent (p.date + (a-p.date)) p.date).inverse f) at hr
  rw [show p.date + (a-p.date) = a by ring] at hr
  rw [← hr]
  exact r.hw

end QG.Scalar.Geometry.Dirichlet
