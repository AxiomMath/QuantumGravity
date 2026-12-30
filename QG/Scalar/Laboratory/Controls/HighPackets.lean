import QG.Canonical.InstalledSupply
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The high scalar packet sees the affine Fourier shift of its
specified position-space envelope. The forty momenta use both signs. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.InstalledSupply

private theorem cis_add_l (s t : ℝ) : cis (s + t) = cis s * cis t := by
  unfold cis
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem inner_axis_left (i : Axis) (X : Space3) : ⟪axis i, X⟫_ℝ = X i := by
  simp [axis, EuclideanSpace.inner_single_left]

private theorem integral_sub_origin (G : Space3 → ℂ) (p : Space3) :
    (∫ X, G (X - p)) = ∫ X, G X := by
  simpa only [sub_eq_add_neg] using integral_add_right_eq_self G (-p)

def packetShift (j : ℕ) (i : Fin 40) (K : Space3) : Space3 :=
  K - (physicalS j * side i * bandSlot j i) • axis 2

/-- Moving an envelope's origin contributes the phase at the same shifted
wavevector that determines its frequency support. -/
theorem positionLeg_transform (E : Envelopes) (j : ℕ) (i : Fin 40) (K : Space3) :
    envelopeTransform (positionLeg E j i) K =
      ((E.ξ ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * cis (-⟪packetShift j i K, centres i⟫_ℝ) *
        ((E.ξ ^ 3 : ℝ) • envelopeTransform (E.F i) (E.ξ • packetShift j i K)) := by
  let k := packetShift j i K
  let p := centres i
  let G : Space3 → ℂ := fun Y => cis (-⟪E.ξ • k, Y⟫_ℝ) * E.F i Y
  let A : ℂ := ((E.ξ ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * cis (-⟪k, p⟫_ℝ)
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hInner (X : Space3) :
      -⟪K, X⟫_ℝ + physicalS j * side i * bandSlot j i * X 2 = -⟪k, X⟫_ℝ := by
    dsimp [k, packetShift]
    rw [inner_sub_left, real_inner_smul_left, inner_axis_left]
    ring
  have hTranslate (X : Space3) :
      -⟪k, X⟫_ℝ = -⟪k, p⟫_ℝ + -⟪E.ξ • k, E.ξ⁻¹ • (X-p)⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ E.scale.ne', one_mul, inner_sub_right]
    ring
  calc
    _ = ∫ X, A * G (E.ξ⁻¹ • (X-p)) := by
      unfold envelopeTransform
      apply integral_congr_ae
      filter_upwards [] with X
      simp only [positionLeg, A, G, p]
      rw [show cis (-⟪K, X⟫_ℝ) * (((E.ξ ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
          E.F i (E.ξ⁻¹ • (X - centres i)) * cis (physicalS j * side i * bandSlot j i * X 2))
          = ((E.ξ ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * (cis (-⟪K, X⟫_ℝ) *
            cis (physicalS j * side i * bandSlot j i * X 2)) *
              E.F i (E.ξ⁻¹ • (X - centres i)) by ring]
      rw [← cis_add_l, hInner, hTranslate, cis_add_l]
      ring
    _ = A * (∫ X, G (E.ξ⁻¹ • X)) := by
      rw [integral_const_mul, integral_sub_origin (fun X => G (E.ξ⁻¹ • X)) p]
    _ = _ := by
      rw [Measure.integral_comp_inv_smul volume, hdim, abs_of_nonneg (pow_nonneg E.scale.le 3)]
      rfl

/-- The physical momentum support is contained in the closed preimage of
the compact Fourier envelope on its affine chart. -/
theorem packetAmp_support {c : Constants} (E : Envelopes) (j : ℕ) (i : Fin 40) :
    tsupport (packetAmp c E j i) ⊆
      {k | E.ξ • packetShift j i ((physicalS j * c.length) • k) ∈
        tsupport (envelopeTransform (E.F i))} := by
  apply closure_minimal
  · intro k hk
    by_contra hNot
    have hZero : envelopeTransform (E.F i)
        (E.ξ • packetShift j i ((physicalS j * c.length) • k)) = 0 := by
      by_contra hn
      exact hNot (subset_closure hn)
    apply hk
    funext a
    unfold packetAmp
    rw [positionLeg_transform, hZero]
    split_ifs <;> simp
  · exact isClosed_closure.preimage (by unfold packetShift; fun_prop)

private theorem packet_side_abs (i : Fin 40) : |side i| = 1 := by
  unfold side
  split_ifs <;> norm_num

private theorem packet_axis_norm : ‖axis 2‖ = 1 := by
  simp [axis]

private theorem bandSlot_pos (j : ℕ) (i : Fin 40) : 0 < bandSlot j i := by
  unfold bandSlot carrier
  positivity

/-- A uniform bound on the forty envelope supports gives the same bounds
on the radial and signed axial displacements, after converting units. -/
theorem packetAmp_displacements {c : Constants} (E : Envelopes) (j : ℕ)
    (i : Fin 40) {R : ℝ}
    (hR : ∀ u ∈ tsupport (envelopeTransform (E.F i)), ‖u‖ ≤ R)
    {k : Space3} (hk : k ∈ tsupport (packetAmp c E j i)) :
    |c.length * ‖k‖ - bandSlot j i| ≤ R / (E.ξ * physicalS j) ∧
    |c.length * k 2 - side i * bandSlot j i| ≤ R / (E.ξ * physicalS j) := by
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hNorm : ‖c.length • k - (side i * bandSlot j i) • axis 2‖ ≤
      R / (E.ξ * physicalS j) := by
    have h := hR _ (packetAmp_support E j i hk)
    unfold packetShift at h
    rw [show (physicalS j * c.length) • k -
        (physicalS j * side i * bandSlot j i) • axis 2 =
        physicalS j • (c.length • k - (side i * bandSlot j i) • axis 2) by
      rw [smul_sub, smul_smul, smul_smul, mul_assoc]] at h
    rw [norm_smul, norm_smul, Real.norm_of_nonneg E.scale.le, Real.norm_of_nonneg hS.le,
      ← mul_assoc] at h
    exact (le_div_iff₀ (mul_pos E.scale hS)).2 (by simpa only [mul_comm] using h)
  constructor
  · have hBasis : ‖(side i * bandSlot j i) • axis 2‖ = bandSlot j i := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, packet_side_abs, abs_of_pos (bandSlot_pos j i),
        packet_axis_norm, one_mul, mul_one]
    have h := abs_norm_sub_norm_le (c.length • k) ((side i * bandSlot j i) • axis 2)
    rw [hBasis, norm_smul, Real.norm_of_nonneg (show 0 ≤ c.length by unfold Constants.length; positivity)] at h
    exact h.trans hNorm
  · have h := PiLp.norm_apply_le
      (c.length • k - (side i * bandSlot j i) • axis 2) 2
    exact (by simpa [axis, Real.norm_eq_abs] using h :
      |c.length * k 2 - side i * bandSlot j i| ≤
        ‖c.length • k - (side i * bandSlot j i) • axis 2‖).trans hNorm

private theorem carrier_atTop : Tendsto carrier atTop atTop := by
  unfold carrier
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 500)).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

private theorem packet_support_radius (E : Envelopes) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, ∀ u ∈ tsupport (envelopeTransform (E.F i)), ‖u‖ ≤ R := by
  have hBound (i : Fin 40) :
      ∃ r : ℝ, ∀ u ∈ tsupport (envelopeTransform (E.F i)), ‖u‖ ≤ r := by
    obtain ⟨r, hr⟩ := (E.smooth i).2.2.2.1.isCompact.isBounded.subset_closedBall (0 : Space3)
    exact ⟨r, fun u hu => by simpa [Metric.mem_closedBall, dist_eq_norm] using hr hu⟩
  choose r hr using hBound
  obtain ⟨R, hR⟩ := (Set.finite_range r).bddAbove
  exact ⟨max 1 R, by positivity, fun i u hu =>
    (hr i u hu).trans ((hR (Set.mem_range_self i)).trans (le_max_right 1 R))⟩

private theorem packet_leading_width (E : Envelopes) (R : ℝ) :
    ∀ᶠ j : ℕ in atTop, R / (E.ξ * physicalS j) < (j : ℝ) ^ (-3 : ℤ) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2))
    |>.const_mul (R / E.ξ)
  filter_upwards [(by simpa only [mul_zero, physicalS] using ht : Tendsto
      (fun j : ℕ => R / E.ξ * ((j : ℝ) ^ 3 / physicalS j)) atTop (𝓝 0)).eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (1 : ℕ)] with j hj hj₀
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  change (R / E.ξ) * ((j : ℝ) ^ 3 / physicalS j) < 1 at hj
  rw [zpow_neg, ← one_div]
  apply (div_lt_div_iff₀ (mul_pos E.scale hS) (pow_pos hjpos 3)).2
  have heq : (R / E.ξ) * ((j : ℝ) ^ 3 / physicalS j) =
      R * (j : ℝ) ^ 3 / (E.ξ * physicalS j) := by ring
  rw [heq] at hj
  simpa using (div_lt_iff₀ (mul_pos E.scale hS)).1 hj

private theorem packetAmp_shells {c : Constants} (x : Realized c) (E : Envelopes)
    (j : ℕ) {R : ℝ} (hR : ∀ i, ∀ u ∈ tsupport (envelopeTransform (E.F i)), ‖u‖ ≤ R)
    (hW : R / (E.ξ * physicalS j) < (j : ℝ) ^ (-3 : ℤ))
    (hj : 2 ≤ j) (hCarrier : max 1 (lowEdge x + 1) ≤ carrier j) :
      (∀ i, ∀ k ∈ tsupport (packetAmp c E j i),
        lowEdge x ≤ c.length * ‖k‖ ∧
        |c.length * ‖k‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) ∧
        0 < side i * k 2) ∧
      (∀ i l, i ≠ l → Disjoint (tsupport (packetAmp c E j i))
        (tsupport (packetAmp c E j l))) := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hSmall : (j : ℝ) ^ (-3 : ℤ) ≤ 1 / 8 := by
    rw [zpow_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hj' 3 using 1 <;> norm_num
  have hCarrier₁ := (le_max_left 1 (lowEdge x + 1)).trans hCarrier
  have hCarrier₂ := (le_max_right 1 (lowEdge x + 1)).trans hCarrier
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hSlot (i : Fin 40) : carrier j ≤ bandSlot j i := by
    unfold bandSlot
    exact le_mul_of_one_le_left (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
  constructor
  · intro i k hk
    obtain ⟨hrad, hax⟩ := packetAmp_displacements E j i (hR i) hk
    refine ⟨?_, hrad.trans_lt hW, ?_⟩
    · have hb := (abs_lt.mp (hrad.trans_lt (hW.trans_le hSmall))).1
      linarith only [hb, hSlot i, hCarrier₂]
    · have hb := abs_lt.mp (hax.trans_lt (hW.trans_le hSmall))
      have hsi := hSlot i
      unfold side at hb ⊢
      split_ifs at hb ⊢
      · simp only [one_mul] at hb ⊢
        exact (mul_pos_iff_of_pos_left hLength).1 (by linarith only [hb.1, hsi, hCarrier₁])
      · simp only [neg_one_mul, neg_pos] at hb ⊢
        by_contra! h
        have hm := mul_nonneg hLength.le h
        linarith only [hb.2, hsi, hCarrier₁, hm]
  · intro i l hil
    rw [Set.disjoint_left]
    intro k hi hl
    have hi' := ((packetAmp_displacements E j i (hR i) hi).1.trans_lt hW).trans_le hSmall
    have hl' := ((packetAmp_displacements E j l (hR l) hl).1.trans_lt hW).trans_le hSmall
    have hGap {a b : Fin 40} (hab : a < b) : 1 ≤ bandSlot j b - bandSlot j a := by
      have hab' : (a.val : ℝ) + 1 ≤ b.val := by
        exact_mod_cast (show a.val + 1 ≤ b.val from hab)
      unfold bandSlot
      nlinarith only [hCarrier₁,
        mul_le_mul_of_nonneg_right hab' (zero_le_one.trans hCarrier₁)]
    rcases lt_or_gt_of_ne hil with h | h
    · linarith only [hGap h, (abs_lt.mp hi').1, (abs_lt.mp hi').2,
        (abs_lt.mp hl').1, (abs_lt.mp hl').2]
    · linarith only [hGap h, (abs_lt.mp hi').1, (abs_lt.mp hi').2,
        (abs_lt.mp hl').1, (abs_lt.mp hl').2]


/-- For a fixed physical envelope family, every packet lies in its own
certified high shell and has the required sign of axial momentum. -/
theorem eventually_packetAmp_shells {c : Constants} (x : Realized c) (E : Envelopes) :
    ∀ᶠ j : ℕ in atTop,
      (∀ i, ∀ k ∈ tsupport (packetAmp c E j i),
        lowEdge x ≤ c.length * ‖k‖ ∧
        |c.length * ‖k‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) ∧
        0 < side i * k 2) ∧
      (∀ i l, i ≠ l → Disjoint (tsupport (packetAmp c E j i))
        (tsupport (packetAmp c E j l))) := by
  obtain ⟨R, _, hR⟩ := packet_support_radius E
  filter_upwards [packet_leading_width E R, eventually_ge_atTop (2 : ℕ),
    carrier_atTop.eventually_ge_atTop (max 1 (lowEdge x + 1))] with j hW hj hCarrier
  exact packetAmp_shells x E j hR hW hj hCarrier

private theorem eventual_resolved_width (E : ℕ → Envelopes) {R : ℝ}
    (hR : 0 ≤ R) (hE : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ (E j).ξ) :
    ∀ᶠ j : ℕ in atTop, R / ((E j).ξ * physicalS j) < (j : ℝ) ^ (-3 : ℤ) := by
  have hlim : Tendsto (fun j : ℕ => R * ((j : ℝ) ^ 4 / physicalS j)) atTop (𝓝 0) := by
    simpa only [mul_zero, physicalS] using
      (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)).const_mul R
  filter_upwards [hE, hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℕ)] with j hj hsmall hpos
  have hp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  calc
    R / ((E j).ξ * physicalS j) ≤ R / ((j : ℝ)⁻¹ * physicalS j) :=
      div_le_div_of_nonneg_left hR (mul_pos (inv_pos.mpr hp) hS)
        (mul_le_mul_of_nonneg_right hj hS.le)
    _ = R * j / physicalS j := by field_simp
    _ < _ := by
      rw [zpow_neg, ← one_div]
      apply (div_lt_div_iff₀ hS (pow_pos hp 3)).2
      have h := (div_lt_iff₀ hS).1 (show R * (j : ℝ)^4 / physicalS j < 1 by
        simpa only [mul_div_assoc] using hsmall)
      calc
        R * (j : ℝ) * (j : ℝ)^3 = R * (j : ℝ)^4 := by ring
        _ < 1 * physicalS j := h

/-- The high shells remain distinct when narrowing the position-space
envelopes along a resolved mesh. The Fourier support bound is uniform in
the scale index, and the reciprocal lower width is polynomial in that index. -/
theorem eventually_packetAmp_varying_shells {c : Constants} (x : Realized c)
    (E : ℕ → Envelopes) {R : ℝ} (hR : 0 ≤ R)
    (hSupport : ∀ j i, ∀ u ∈ tsupport (envelopeTransform ((E j).F i)), ‖u‖ ≤ R)
    (hWidth : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ (E j).ξ) :
    ∀ᶠ j : ℕ in atTop,
      (∀ i, ∀ k ∈ tsupport (packetAmp c (E j) j i),
        lowEdge x ≤ c.length * ‖k‖ ∧
        |c.length * ‖k‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) ∧
        0 < side i * k 2) ∧
      (∀ i l, i ≠ l → Disjoint (tsupport (packetAmp c (E j) j i))
        (tsupport (packetAmp c (E j) j l))) := by
  filter_upwards [eventual_resolved_width E hR hWidth, eventually_ge_atTop (2 : ℕ),
    carrier_atTop.eventually_ge_atTop (max 1 (lowEdge x + 1))] with j hW hj hCarrier
  exact packetAmp_shells x (E j) j (hSupport j) hW hj hCarrier

end QG.Scalar.Laboratory
