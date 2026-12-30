import QG.Scalar.Laboratory.Newton.Probes.NewtonHitArc
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitScreens
import QG.Scalar.Dynamics.Einstein.Opening.OpeningHitIncident
import QG.Scalar.Dynamics.Einstein.Opening.OpeningHitScale

/-! Finite detector menus at the moving meeting band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson
open QG.Scalar.Laboratory
open private hitScreens_dilate_support hitScreens_pair_error from QG.Scalar.Laboratory.Newton.Probes.NewtonHitScreens
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- One finite detector menu per dyad works for labels whose normalized
energy is close to the given nonzero centre, uniformly over the incident ball. -/
theorem opening_hit_detectors (c : Constants) :
    ∃ G : ℕ → Set (Op completedHilbert),
      (∀ j, (G j).Finite ∧ ∀ P ∈ G j, IsStarProjection P ∧
        P * (completedSectors.fock c.hbar).number.P (Iic (r j)) = 0 ∧
        ∀ n, newtonHitQ n * P * newtonHitQ n ∈ newtonHitSpace (newtonHitBand c j) n) ∧
      ∀ y : Amp, Amplitude y → 0 < normAmp y →
        ∃ η > (0 : ℝ), ∀ q : ℕ,
          ∀ᶠ L : ℝ in atTop, ∀ {d b : ℝ}, L^(99/100 : ℝ) ≤ d → d ≤ L →
            0 < b → L^(-1/100 : ℝ) ≤ b →
          ∀ j, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
          ∀ f : Amp, Amplitude f → Amplitude (toEnergy c f) →
            normAmp f ≤ L^(1/4 : ℝ) → normAmp (toEnergy c (b⁻¹ • f) - y) ≤ η →
            ∃ P ∈ G j, ∀ v : completedHilbert.E,
              (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8 : ℝ))) v = v →
              ‖v‖ ≤ 1 →
              let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
              ‖u - P u‖ ≤ (L^q)⁻¹ := by
  classical
  obtain ⟨M, hM, hModes, hTest⟩ := newton_hit_modes c
  obtain ⟨E, hE, hCover⟩ := newton_hit_menu c hM hModes
  let mode (j : ℕ) (g : ↥(E j)) (_ : Fin 1) := g.val
  have hmValid (j : ℕ) (g : ↥(E j)) (i : Fin 1) : Amplitude (mode j g i) :=
    (hE j _ g.property).1.1
  have hmOrtho (j : ℕ) (g : ↥(E j)) (i k : Fin 1) :
      pairAmp (mode j g i) (mode j g k) = if i = k then 1 else 0 := by
    rw [ite_eq_left (Subsingleton.elim i k)]
    exact (hE j _ g.property).2.1
  let P (j : ℕ) (g : ↥(E j)) :=
    1 - newton_hit_occupation_cut completedSectors (mode j g) (hmValid j g) (hmOrtho j g) ⌊r j⌋₊
  refine ⟨fun j => range (P j), ?_, ?_⟩
  · intro j
    refine ⟨finite_range _, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact ⟨newton_hit_occupation_complement_star _ _ _ _,
      newton_hit_occupation_complement_number _ _ _ c (show 0 ≤ r j by unfold r; positivity),
      newton_hit_detector (mode j g) (hmValid j g) (hmOrtho j g)
        (fun _ => (hE j _ g.property).2.2) _⟩
  intro y hy hy₀
  obtain ⟨e, he, m, hm, η, hη, hMargin⟩ := hTest y hy hy₀
  refine ⟨η, hη, ?_⟩
  intro q
  obtain ⟨heValid, _, lo, hi, hlo, _, hSupp⟩ := (hModes e he).1
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  let K := 8/c.mass
  have hK : 0 < K := by dsimp only [K]; positivity
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hLow : ∀ᶠ j : ℕ in atTop, (8*c.mass) * (r j)^(-(23/100) : ℝ) ≤ c.length * lo :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 23/100)).comp hr).const_mul (8*c.mass))
      |>.eventually_le_const (by simpa only [mul_zero] using mul_pos hc hlo)
  have hHigh : ∀ᶠ j : ℕ in atTop, K * (c.length * hi) ≤ (r j)^(1/4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hr).eventually_ge_atTop _
  have hError : ∀ᶠ j : ℕ in atTop, (r j)^(-2 : ℝ) ≤ m/2 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hr).eventually_le_const (half_pos hm)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ((hCover e he).and (hLow.and (hHigh.and hError)))
  filter_upwards [opening_hit_scale c j₀, opening_hit_incident c hK q, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 21/400)).eventually_le_const (half_pos hm)]
    with L hScale hSuppress hLone hFinalScale
  intro d b hdLo hdHi hb hStrength j hj f hf hfEnergy hfSize hClose
  obtain ⟨hjLate, hDyadLo, hDyadHi, _, _, _, hSquare⟩ := hScale hdLo hdHi j hj
  obtain ⟨hNet, hBLo, hBHi, hBError⟩ := hj₀ j hjLate
  let B := r j
  have hBOne : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hBpos := zero_lt_one.trans_le hBOne
  have hL := zero_lt_one.trans_le hLone
  have hRange : L ∈ Icc B⁻¹ (B ^ (2 : ℕ)) :=
    ⟨(inv_le_one_of_one_le₀ hBOne).trans hLone, hSquare⟩
  have hSoftPower : L^(1/100 : ℝ) ≤ B^(1/50 : ℝ) := calc
    _ ≤ (B^2)^(1/100 : ℝ) := Real.rpow_le_rpow hL.le hSquare (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast_mul hBpos.le]; norm_num
  have hMul (x z : ℝ) (h : x + 1 = z) : B^x * B = B^z := by
    calc
      _ = B^x * B^(1 : ℝ) := by rw [Real.rpow_one]
      _ = B^z := by rw [← Real.rpow_add hBpos, h]
  have hLeft : L^(99/100 : ℝ) ≤ (8*c.mass)*B :=
    ((div_le_iff₀ (by positivity : 0 < 8*c.mass)).mp hDyadLo).trans_eq (mul_comm _ _)
  have hLo : B^(-(5/4) : ℝ) * L ≤ c.length * lo := calc
    _ = B^(-(5/4) : ℝ) * (L^(99/100 : ℝ)*L^(1/100 : ℝ)) := by
      rw [← Real.rpow_add hL, show (99/100 : ℝ) + 1/100 = 1 by norm_num, Real.rpow_one]
    _ ≤ B^(-(5/4) : ℝ) * (((8*c.mass)*B)*B^(1/50 : ℝ)) := by gcongr
    _ = (8*c.mass) * ((B^(-(5/4) : ℝ) * B) * B^(1/50 : ℝ)) := by ring
    _ = (8*c.mass) * B^(-(23/100) : ℝ) := by
      rw [hMul _ (-(1/4)) (by norm_num), ← Real.rpow_add hBpos]
      norm_num
    _ ≤ _ := hBLo
  have hHi : c.length * hi ≤ B^(-(3/4) : ℝ) * L := by
    apply (mul_le_mul_iff_right₀ hK).mp
    calc
      K * (c.length * hi) ≤ B^(1/4 : ℝ) := hBHi
      _ = B^(-(3/4) : ℝ) * B := (hMul _ _ (by norm_num)).symm
      _ ≤ B^(-(3/4) : ℝ) * (K * L) :=
        mul_le_mul_of_nonneg_left hDyadHi (Real.rpow_nonneg hBpos.le _)
      _ = K * (B^(-(3/4) : ℝ) * L) := by ring
  obtain ⟨g, hg, hDist⟩ := hNet L hRange (hitScreens_dilate_support c j hL hSupp hLo hHi)
  let f₀ : Amp := b⁻¹ • f
  have hf₀ : Amplitude f₀ := amplitude_smul ((b⁻¹ : ℝ) : ℂ) hf
  have hf₀Energy : Amplitude (toEnergy c f₀) := by
    have hEnergy : toEnergy c f₀ = b⁻¹ • toEnergy c f := by
      funext k
      change Real.sqrt (c.hbar * ‖k‖) • (b⁻¹ • f k) =
        b⁻¹ • (Real.sqrt (c.hbar * ‖k‖) • f k)
      exact smul_comm _ _ _
    rw [hEnergy]
    exact amplitude_smul ((b⁻¹ : ℝ) : ℂ) hfEnergy
  have hDilate : dilate L f = (b : ℂ) • dilate L f₀ := calc
    _ = dilate L ((b : ℂ) • f₀) := congrArg (dilate L) (smul_inv_smul₀ hb.ne' f).symm
    _ = _ := dilate_smul_amp L (b : ℂ) f₀
  have hModeMargin : m * L^(-1/100 : ℝ) ≤ |(pairAmp (dilate L f) (dilate L e)).re| := by
    rw [mul_comm m, hDilate, pair_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_pos hb]
    exact mul_le_mul hStrength (hMargin f₀ hf₀ hf₀Energy hClose L hL) hm.le hb.le
  have hNorm : normAmp (dilate L f) = normAmp f := by
    simp only [normAmp, dilate_pair hL]
  have hScaleNorm : L^(1/4 : ℝ) ≤ B := calc
    _ ≤ (B^2)^(1/4 : ℝ) := Real.rpow_le_rpow hL.le hSquare (by norm_num)
    _ = B^(1/2 : ℝ) := by rw [← Real.rpow_natCast_mul hBpos.le]; norm_num
    _ ≤ B := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hBOne (show (1/2 : ℝ) ≤ 1 by norm_num)
  have hSoftBound : L^(1/100 : ℝ) ≤ B := hSoftPower.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hBOne (show (1/50 : ℝ) ≤ 1 by norm_num))
  have hPairBudget : B^(-3 : ℝ) ≤ (m/2)*L^(-1/100 : ℝ) := by
    rw [show (-1/100 : ℝ) = -(1/100) by ring, Real.rpow_neg hL.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
    calc
      _ ≤ B^(-3 : ℝ) * B := mul_le_mul_of_nonneg_left hSoftBound (Real.rpow_nonneg hBpos.le _)
      _ = B^(-2 : ℝ) := hMul _ _ (by norm_num)
      _ ≤ _ := hBError
  have hPairErr : |(pairAmp (dilate L f) (dilate L e)).re - (pairAmp (dilate L f) g).re| ≤
      (m/2)*L^(-1/100 : ℝ) := calc
    _ ≤ normAmp (dilate L f) * dist (ampLp (dilate L e)) (ampLp g) :=
      hitScreens_pair_error (dilate_valid hL hf) (dilate_valid hL heValid) (hE j g hg).1.1
    _ ≤ B * B^(-4 : ℝ) := by
      rw [hNorm]
      exact mul_le_mul (hfSize.trans hScaleNorm) hDist dist_nonneg hBpos.le
    _ = B^(-3 : ℝ) := by rw [mul_comm B, hMul _ _ (by norm_num : (-4 : ℝ) + 1 = -3)]
    _ ≤ _ := hPairBudget
  have hOverlap : L^(-1/16 : ℝ) ≤ |(pairAmp (dilate L f) g).re| := by
    have hFloor : L^(-1/16 : ℝ) ≤ (m/2)*L^(-1/100 : ℝ) := calc
      _ = L^(-(21/400) : ℝ) * L^(-1/100 : ℝ) := by rw [← Real.rpow_add hL]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hFinalScale (Real.rpow_nonneg hL.le _)
    have hTriangle := abs_sub_le ((pairAmp (dilate L f) (dilate L e)).re)
      ((pairAmp (dilate L f) g).re) 0
    simp only [sub_zero] at hTriangle
    linarith only [hTriangle, hPairErr, hModeMargin, hFloor]
  let x : ↥(E j) := ⟨g, hg⟩
  refine ⟨P j x, mem_range_self _, ?_⟩
  intro v hv hvNorm u
  have hSuppressed := hSuppress hBpos.le hDyadHi (mode j x) (hmValid j x) (hmOrtho j x) 0
    hf hOverlap v hv hvNorm
  change ‖u - (u - newton_hit_occupation_cut completedSectors
    (mode j x) (hmValid j x) (hmOrtho j x) ⌊r j⌋₊ u)‖ ≤ _
  rw [sub_sub_cancel]
  exact hSuppressed

end QG.Scalar.Dynamics.Einstein
