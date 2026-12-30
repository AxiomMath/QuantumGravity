import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMenu

/-! Uniform overlap with one finite annular menu at every meeting scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false

private theorem hitScreens_meeting {a : ℝ} (ha : 0 < a) {P : ℕ → Prop}
    (h : ∀ᶠ j in atTop, P j) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, a * L ≤ r j → P j := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop (r j₀ / a)] with L hL
  intro j hMeet
  apply hj₀ j
  by_contra! hj
  have hr : r j ≤ r j₀ :=
    pow_le_pow_right₀ (by norm_num) hj.le
  exact ((div_lt_iff₀ ha).mp hL).not_ge (by linarith only [hMeet, hr])

private theorem hitScreens_dilate_support (c : Constants) (j : ℕ) {L lo hi : ℝ}
    (hL : 0 < L) {e : Amp} (hSupp : ∀ k, ‖k‖ ∉ Icc lo hi → e k = 0)
    (hLo : (r j) ^ (-(5 / 4) : ℝ) * L ≤ c.length * lo)
    (hHi : c.length * hi ≤ (r j) ^ (-(3 / 4) : ℝ) * L) :
    ∀ᵐ k ∂volume, k ∉ newtonHitBand c j → dilate L e k = 0 := by
  have hc : 0 ≤ c.length := Real.sqrt_nonneg _
  refine ae_of_all _ fun k hk => ?_
  have he : ‖L • k‖ ∉ Icc lo hi := by
    intro h
    apply hk
    change (r j) ^ (-(5 / 4) : ℝ) ≤ frequency c k ∧
      frequency c k ≤ (r j) ^ (-(3 / 4) : ℝ)
    have hScale : c.length * ‖L • k‖ = frequency c k * L := by
      rw [norm_smul, Real.norm_of_nonneg hL.le, frequency]
      ring
    exact ⟨(mul_le_mul_iff_left₀ hL).mp (hLo.trans
      ((mul_le_mul_of_nonneg_left h.1 hc).trans_eq hScale)),
      (mul_le_mul_iff_left₀ hL).mp (hScale.symm.le.trans
        ((mul_le_mul_of_nonneg_left h.2 hc).trans hHi))⟩
  funext i
  simp [dilate, hSupp _ he]

private theorem hitScreens_pair_error {u v w : Amp} (hu : Amplitude u)
    (hv : Amplitude v) (hw : Amplitude w) :
    |(pairAmp u v).re - (pairAmp u w).re| ≤
      normAmp u * dist (ampLp v) (ampLp w) := by
  rw [← ampLp_inner hu hv, ← ampLp_inner hu hw, ← Complex.sub_re, ← inner_sub_right,
    ← ampLp_norm hu, dist_eq_norm]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- A fixed mode of a countable family can be followed uniformly
over the full admissible dilation interval. Only its pairing margin
is required on the label, which may vary with the scale. -/
theorem newton_hit_screens_of_modes (c : Constants) {E : Set Amp} (hE : E.Countable)
    (hModes : ∀ e ∈ E, Annular e ∧ pairAmp e e = 1) :
    ∃ G : ℕ → Finset Amp,
      (∀ j g, g ∈ G j → Annular g ∧ pairAmp g g = 1 ∧
        ∀ᵐ k ∂volume, k ∉ newtonHitBand c j → g k = 0) ∧
      ∀ e ∈ E, ∀ m > (0:ℝ), ∀ a b D : ℝ, 0 < a → 0 < b → 0 < D →
        ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, a * L ≤ r j → r j ≤ b * L →
          ∀ f : Amp, Amplitude f → normAmp f ≤ D * L ^ (1 / 4 : ℝ) →
            m ≤ |(pairAmp (dilate L f) (dilate L e)).re| →
            ∃ g ∈ G j, m / 2 ≤ |(pairAmp (dilate L f) g).re| := by
  obtain ⟨G, hG, hCover⟩ := newton_hit_menu c hE hModes
  refine ⟨G, hG, ?_⟩
  intro e he m hm
  obtain ⟨heA, _, lo, hi, hlo, _, hSupp⟩ := (hModes e he).1
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  intro a b D ha hb hD
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hLow : ∀ᶠ j : ℕ in atTop, (r j) ^ (-(1 / 4) : ℝ) ≤ a * (c.length * lo) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hr).eventually
      (Iio_mem_nhds (mul_pos ha (mul_pos hc hlo))) |>.mono fun _ h => h.le
  have hHigh : ∀ᶠ j : ℕ in atTop, b * (c.length * hi) ≤ (r j) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hr).eventually_ge_atTop _
  have hTailErr : ∀ᶠ j : ℕ in atTop, D * (r j) ^ (-3 : ℝ) ≤ m / 2 :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp hr).const_mul D).eventually
      (Iio_mem_nhds (by simpa only [mul_zero] using half_pos hm)) |>.mono fun _ h => h.le
  have hTail := hCover e he |>.and <|
    (hr.eventually_ge_atTop a⁻¹).and <|
      (hr.eventually_ge_atTop b).and <| hLow.and <| hHigh.and hTailErr
  filter_upwards [hitScreens_meeting ha hTail] with L hMeet
  intro j hjLeft hjRight f hf hfSize hMargin
  obtain ⟨hNet, hInv, hbB, hBLo, hBHi, hErr⟩ := hMeet j hjLeft
  let B := r j
  have hBOne : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hBpos : 0 < B := zero_lt_one.trans_le hBOne
  have hLone : 1 ≤ L := by
    have hbL : b * 1 ≤ b * L := by simpa only [mul_one] using hbB.trans hjRight
    exact (mul_le_mul_iff_right₀ hb).mp hbL
  have hL : 0 < L := zero_lt_one.trans_le hLone
  have hRange : L ∈ Icc B⁻¹ (B ^ (2 : ℕ)) := by
    refine ⟨(inv_le_one_of_one_le₀ hBOne).trans hLone, ?_⟩
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      _ ≤ B := hjLeft
      _ = a * (B * a⁻¹) := by field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hInv hBpos.le) ha.le
  have hMul (x z : ℝ) (h : x + 1 = z) : B ^ x * B = B ^ z := by
    calc
      _ = B ^ x * B ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = B ^ z := by rw [← Real.rpow_add hBpos, h]
  have hLo : B ^ (-(5 / 4) : ℝ) * L ≤ c.length * lo := by
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      a * (B ^ (-(5 / 4) : ℝ) * L) = B ^ (-(5 / 4) : ℝ) * (a * L) := by ring
      _ ≤ B ^ (-(5 / 4) : ℝ) * B :=
        mul_le_mul_of_nonneg_left hjLeft (Real.rpow_nonneg hBpos.le _)
      _ = B ^ (-(1 / 4) : ℝ) := hMul _ _ (by norm_num)
      _ ≤ a * (c.length * lo) := hBLo
  have hHi : c.length * hi ≤ B ^ (-(3 / 4) : ℝ) * L := by
    apply (mul_le_mul_iff_right₀ hb).mp
    calc
      b * (c.length * hi) ≤ B ^ (1 / 4 : ℝ) := hBHi
      _ = B ^ (-(3 / 4) : ℝ) * B := (hMul _ _ (by norm_num)).symm
      _ ≤ B ^ (-(3 / 4) : ℝ) * (b * L) :=
        mul_le_mul_of_nonneg_left hjRight (Real.rpow_nonneg hBpos.le _)
      _ = b * (B ^ (-(3 / 4) : ℝ) * L) := by ring
  obtain ⟨g, hg, hDist⟩ := hNet L hRange (hitScreens_dilate_support c j hL hSupp hLo hHi)
  have hScale : L ^ (1 / 4 : ℝ) ≤ B := by
    calc
      _ ≤ (B ^ (2 : ℕ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hL.le hRange.2 (by norm_num)
      _ = B ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast_mul hBpos.le]; norm_num
      _ ≤ B := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hBOne (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hfL := dilate_valid hL hf
  have hNorm : normAmp (dilate L f) = normAmp f := by
    simp only [normAmp, dilate_pair hL]
  have hPairErr : |(pairAmp (dilate L f) (dilate L e)).re - (pairAmp (dilate L f) g).re| ≤ m / 2 := by
    calc
      _ ≤ normAmp (dilate L f) * dist (ampLp (dilate L e)) (ampLp g) :=
        hitScreens_pair_error hfL (dilate_valid hL heA) (hG j g hg).1.1
      _ ≤ (D * B) * B ^ (-4 : ℝ) := by
        rw [hNorm]
        exact mul_le_mul (hfSize.trans (mul_le_mul_of_nonneg_left hScale hD.le))
          hDist dist_nonneg (by positivity)
      _ = D * B ^ (-3 : ℝ) := by rw [mul_assoc, mul_comm B, hMul (-4) (-3) (by norm_num)]
      _ ≤ m / 2 := hErr
  have hTriangle := abs_sub_le ((pairAmp (dilate L f) (dilate L e)).re)
    ((pairAmp (dilate L f) g).re) 0
  simp only [sub_zero] at hTriangle
  refine ⟨g, hg, ?_⟩
  linarith only [hTriangle, hPairErr, hMargin]

/-- One sequence of finite annular menus tests every nonzero physical
energy amplitude. The margin and energy neighbourhood depend on the
target before the meeting-scale constants and the incident norm cap. -/
theorem newton_hit_screens (c : Constants) :
    ∃ G : ℕ → Finset Amp,
      (∀ j g, g ∈ G j → Annular g ∧ pairAmp g g = 1 ∧
        ∀ᵐ k ∂volume, k ∉ newtonHitBand c j → g k = 0) ∧
      ∀ y : Amp, Amplitude y → 0 < normAmp y →
        ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ),
          ∀ a b D : ℝ, 0 < a → 0 < b → 0 < D →
            ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, a * L ≤ r j → r j ≤ b * L →
              ∀ f : Amp, Amplitude f → Amplitude (toEnergy c f) →
                normAmp f ≤ D * L ^ (1 / 4 : ℝ) →
                normAmp (toEnergy c f - y) ≤ η →
                ∃ g ∈ G j, δ ≤ |(pairAmp (dilate L f) g).re| := by
  obtain ⟨E, hE, hModes, hTest⟩ := newton_hit_modes c
  obtain ⟨G, hG, test⟩ := newton_hit_screens_of_modes c hE hModes
  refine ⟨G, hG, ?_⟩
  intro y hy hyPos
  obtain ⟨e, he, m, hm, η, hη, hMargin⟩ := hTest y hy hyPos
  refine ⟨m / 2, half_pos hm, η, hη, ?_⟩
  intro a b D ha hb hD
  filter_upwards [test e he m hm a b D ha hb hD, eventually_gt_atTop (0:ℝ)] with L pick hL
  intro j hlo hhi f hf he' hSize hClose
  exact pick j hlo hhi f hf hSize (hMargin f hf he' hClose L hL)

end QG.Scalar.Laboratory
