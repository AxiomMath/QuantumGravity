import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularHalfDensityJets

/-! Cartesian derivatives of the normalized envelope used in the original opening. -/

noncomputable section

open Set QG.Canonical QG.Canonical.BindingRanges QG.Scalar.Binding
open QG.ScalarModel hiding amplitude
open QG.ScalarModel.BH.IdleLaw hiding amplitude
open QG.ScalarModel.BH hiding count
open scoped Classical ContDiff

namespace QG.Scalar.Microscopic.StoredAngularEnvelopeJets

open StoredPartnerColumns (count)
open StoredPartnerRegularity StoredPolygonCoordinates
open StoredAngularHalfDensityJets
open StoredAngularOpeningCutJets (labelCut cutCoefficient_eq)
open StoredAngularCartesianCutJets (stored_labelCut_cartesian_derivative_bound)
open StoredAngularUniformOpening (width)
open StoredAngularUniformCut (makeEnvelope UniformEnvelope)
open StoredAngularOpeningNormalization (openingMass original_envelope opening_invSqrt_le)
open StoredAngularScaledBands (collar)
open private labels labels_smooth from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularCartesianCutJets
open private regular_nhds from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerRegularity
open private numerator pull_smooth from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerHalfDensity
open private coreRaw_regular cut_raw_subset cutCoefficient from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformCut
open private amplitude width_le_price from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularNormalization
open private labelCut_eq referenceProfile_smooth from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpeningCutJets
open private width_pos price_scale_lower from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformOpening
open private opening_price_pos opening_constant_pos opening_width_budget openingCutData
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpeningNormalization

private theorem raw_eq_smul (c : Constants) (odd : Bool) (e : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    pull c (cutCoefficient e odd hδ) =
      fun k => labelCut e hδ (labels c k) • shapePull c (amplitude odd) k := by
  funext k
  rw [pull]
  change cutCoefficient e odd hδ (labels c k).1 (labels c k).2 (shape k) / _ = _
  rw [cutCoefficient_eq e odd hδ (labels c k)]
  simp only [amplitude, shapePull, pull, Complex.ofReal_mul, Complex.real_smul, mul_assoc, mul_div_assoc]

/-- The derivative cost of the label and shape factors together has the
actual width to order `q` and one radial half-density factor. -/
theorem raw_derivative_bound (c : Constants) (odd : Bool) (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {e δ : ℝ}, 0 < e → ∀ (hδ : 0 < δ),
      δ ≤ e/(64*count odd) → ∀ k : Shell (count odd),
      ‖iteratedFDeriv ℝ q (pull c (cutCoefficient e odd hδ)) k‖ ≤
        K * (Real.sqrt ((e/c.length)^(3*count odd-4)))⁻¹ * (δ⁻¹)^q := by
  choose L hL hlabel using stored_labelCut_cartesian_derivative_bound c odd
  choose S hS hshape using original_shape_derivative_bound c odd
  let coeff (i : ℕ) : ℝ := (q.choose i : ℝ)*L i * (S (q-i)*c.length^(q-i))
  have hcoeff (i : ℕ) : 0 ≤ coeff i :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL i))
      (mul_nonneg (hS _) (pow_nonneg (length_pos c).le _))
  let K := ∑ i ∈ Finset.range (q+1), coeff i
  refine ⟨K, Finset.sum_nonneg fun i _ => hcoeff i, ?_⟩
  intro e δ he hδ hsmall k
  let a := e/c.length
  let t := (Real.sqrt (a^(3*count odd-4)))⁻¹
  let R := δ⁻¹
  let f : Shell (count odd) → ℝ := labelCut e hδ ∘ labels c
  let g := shapePull c (amplitude odd)
  let G := {u : Shell (count odd) | Regular c u}
  have hopen : IsOpen G := isOpen_iff_mem_nhds.mpr fun _ hu => regular_nhds hu
  have hn : 0 < count odd := by cases odd <;> decide
  have hscale : a⁻¹ ≤ c.length * R := by
    rw [show a⁻¹ = c.length*e⁻¹ by simp [a, div_eq_mul_inv]]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ (width_le_price he hsmall)) (length_pos c).le
  have hR : 0 ≤ R := inv_nonneg.mpr hδ.le
  have ht : 0 ≤ t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  by_cases hk : k ∈ tsupport (numerator c (cutCoefficient e odd hδ))
  · have hreg := coreRaw_regular he hsmall (cut_raw_subset hδ hk)
    have hf : ContDiffOn ℝ ∞ f G := by
      intro u hu
      have hs : ContDiff ℝ ∞ (labelCut e hδ) := by
        rw [labelCut_eq]
        exact referenceProfile_smooth.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)
      have hl : ContDiffAt ℝ ∞ (labels c) u := (contDiff_momentum c).contDiffAt.prodMk (energy_contDiffAt hu.1)
      exact (hs.contDiffAt.comp u hl).contDiffWithinAt
    have hg : ContDiffOn ℝ ∞ g G :=
      fun _ hu => (shapePull_contDiffAt hn (amplitude_smooth odd) hu).contDiffWithinAt
    have hjet := norm_iteratedFDerivWithin_smul_le hf hg hopen.uniqueDiffOn
      (show k ∈ G from hreg) (n := q) (by simp)
    simp_rw [iteratedFDerivWithin_of_isOpen _ hopen (show k ∈ G from hreg)] at hjet
    have hg' (i : ℕ) : ‖iteratedFDeriv ℝ i g k‖ ≤ S i * t * (c.length*R)^i :=
      (hshape i he hδ hsmall k hk).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr (div_nonneg he.le (length_pos c).le)) hscale _)
        (mul_nonneg (hS i) ht))
    rw [raw_eq_smul c odd e hδ]
    calc
      _ ≤ ∑ i ∈ Finset.range (q+1), (q.choose i : ℝ) *
          (L i * R^i) * (S (q-i) * t * (c.length*R)^(q-i)) := hjet.trans
        (Finset.sum_le_sum fun i _ => mul_le_mul
          (mul_le_mul_of_nonneg_left (hlabel i he hδ hsmall k hk) (Nat.cast_nonneg _))
          (hg' _) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hL i) (pow_nonneg hR _))))
      _ = _ := by
        change _ = (∑ i ∈ Finset.range (q+1), coeff i) * t * R^q
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have hii : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : R^i * R^(q-i) = R^q := by rw [← pow_add, Nat.add_sub_of_le hii]
        simp only [mul_pow, coeff]
        calc
          _ = (q.choose i : ℝ)*L i*(S (q-i)*c.length^(q-i)) * t * (R^i*R^(q-i)) := by ring
          _ = _ := by rw [hpow]
  · have hzero : iteratedFDeriv ℝ q (pull c (cutCoefficient e odd hδ)) k = 0 := by
      by_contra hn
      apply hk
      apply tsupport_mul_subset_left (f := numerator c (cutCoefficient e odd hδ))
        (g := fun k => (↑(EmissionProfile.halfDensity c k) : ℂ)⁻¹)
      exact support_iteratedFDeriv_subset q hn
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => hcoeff i) ht) (pow_nonneg hR _)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {m τ C : ℝ}

/-- The envelope chosen in `StoredAngularUniformOpening.install`. -/
def envelope (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) (hdesign : P.d.C < C) (hm : 0 < m) (odd : Bool) :
    UniformEnvelope c s P.d.partner m τ C odd :=
  makeEnvelope (opening_price_pos P)
    (width_pos (opening_price_pos P) hm (opening_constant_pos P hports) odd)
    (min_le_left _ _) (collar P hports hdesign odd) (opening_width_budget P hports hm odd)

theorem opening_price_le_mass (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) (hdesign : P.d.C < C) (hthreshold : threshold s ≤ m) :
    P.d.partner ≤ C*m := by
  let R := r s.1
  have hR : 1 ≤ R := by unfold R r; exact one_le_pow₀ (by norm_num)
  have he : P.d.partner ≤ P.d.C * R^(2/5:ℝ) := P.d.allowed.2.2.2.2.2.2.2.2.2
  have hr : R^(2/5:ℝ) ≤ m :=
    (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (2/5:ℝ) ≤ 9/10)).trans hthreshold
  exact he.trans (mul_le_mul hdesign.le hr (Real.rpow_nonneg (zero_le_one.trans hR) _)
    (opening_constant_pos P hports).le)

 /-- The original normalized envelope has one polynomial prefactor
independent of the derivative order, in both scalar sectors. -/
theorem envelope_derivative_bound (c : Constants) (odd : Bool) (C : ℝ) (q : ℕ) :
    ∃ K ≥ (0 : ℝ),
      ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {m τ : ℝ}
        (P : QG.Canonical.BH.IdleLaw.Opening B s) (hports : 7*P.ports.C < C)
        (hdesign : P.d.C < C) (hm : 0 < m),
        threshold s ≤ m → 0 ≤ τ → τ ≤ 7/36 →
        ∀ k : Shell (count odd),
        ‖iteratedFDeriv ℝ q (envelope (τ := τ) P hports hdesign hm odd).envelope.fn k‖ ≤
          K * m^(3*count odd-2) * ((width odd P.d.partner m τ C)⁻¹)^q := by
  obtain ⟨A, hA, hraw⟩ := raw_derivative_bound c odd q
  obtain ⟨N, hN, hnorm⟩ := opening_invSqrt_le c odd C
  by_cases hC : 0 < C
  · let b := 1/(C*c.length)
    let t₀ := (Real.sqrt (b^(3*count odd-4)))⁻¹
    have hb : 0 < b := div_pos zero_lt_one (mul_pos hC (length_pos c))
    have ht₀ : 0 ≤ t₀ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    refine ⟨N*A*t₀, by positivity, ?_⟩
    intro x w f J F B s m τ P hports hdesign hm hthreshold hτ₀ hτ k
    let a := P.d.partner/c.length
    let δ := width odd P.d.partner m τ C
    have he := opening_price_pos P
    have hδ : 0 < δ := width_pos he hm hC odd
    have hsmall : δ ≤ P.d.partner/(64*count odd) := min_le_left _ _
    let R := r s.1
    have hR : 1 ≤ R := by unfold R r; exact one_le_pow₀ (by norm_num)
    have hprice : 1/C ≤ P.d.partner :=
      (div_le_div_of_nonneg_right (Real.one_le_rpow hR (by norm_num : (0:ℝ) ≤ 2/5)) hC.le).trans
        (price_scale_lower P hports)
    have hab : b ≤ a := by
      rw [show b = (1/C)/c.length by dsimp [b]; rw [div_div]]
      exact div_le_div_of_nonneg_right hprice (length_pos c).le
    have hd : (Real.sqrt (a^(3*count odd-4)))⁻¹ ≤ t₀ :=
      inv_anti₀ (Real.sqrt_pos.mpr (pow_pos hb _)) (Real.sqrt_le_sqrt (pow_le_pow_left₀ hb.le hab _))
    let l := (Real.sqrt (openingMass (τ := τ) P hports hdesign hm odd))⁻¹
    have hfn : (envelope (τ := τ) P hports hdesign hm odd).envelope.fn =
        fun k => (↑l : ℂ) • pull c (cutCoefficient P.d.partner odd hδ) k :=
      funext (original_envelope (τ := τ) P hports hdesign hm odd)
    have hsmooth : ContDiff ℝ ∞ (pull c (cutCoefficient P.d.partner odd hδ)) :=
      pull_smooth (openingCutData (τ := τ) P hports hdesign hm odd)
    change _ ≤ N*A*t₀ * m^(3*count odd-2) * (δ⁻¹)^q
    rw [hfn, iteratedFDeriv_const_smul_apply' (hsmooth.contDiffAt.of_le (by simp)),
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hraw' := (hraw he hδ hsmall k).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hA) (pow_nonneg (inv_nonneg.mpr hδ.le) _))
    calc
      _ ≤ (N*m^(3*count odd-2)) * (A*t₀ * (δ⁻¹)^q) :=
        mul_le_mul (hnorm P hports hdesign hm hthreshold hτ₀ hτ) hraw' (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · exact ⟨0, le_rfl, fun P hp => (hC (opening_constant_pos P hp)).elim⟩

end QG.Scalar.Microscopic.StoredAngularEnvelopeJets
