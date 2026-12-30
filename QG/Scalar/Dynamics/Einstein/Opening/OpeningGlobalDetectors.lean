import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalDetector
import QG.Scalar.Dynamics.Einstein.Opening.OpeningHitIncident
import QG.Scalar.Dynamics.Einstein.Opening.OpeningHitScale

/-! Finite global detector menus on the moving meeting band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newton_hit_modes newton_hit_occupation_cut NewtonHitSelected)
open private global_detector_menu global_detector_dilate_support from
  QG.Scalar.Fields.Newton.Profiles.NewtonGlobalDetector
open private hitScreens_pair_error from QG.Scalar.Laboratory.Newton.Probes.NewtonHitScreens
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem opening_detector_stage (W : Windows) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop, C * (W.stage (r j) : ℝ)^(23/32:ℝ) ≤ j := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hJ : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually W.slow, eventually_ge_atTop (1:ℕ),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/32)).comp hJ).eventually_ge_atTop
      (C*(4:ℝ)^(23/32:ℝ))] with j hSlow hj hLarge
  have hj₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₀ := zero_lt_one.trans_le hj₁
  have hr₁ : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hLog := Real.log_le_log (show 0 < 1 + r j by linarith)
    (show 1 + r j ≤ 2*r j by linarith)
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hr₁).ne', r, Real.log_pow] at hLog
  change Real.log (1 + r j) ≤ Real.log 2 + (j:ℝ)*Real.log 2 at hLog
  have hLog₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hStage : (W.stage (r j):ℝ) ≤ 4*(j:ℝ) := by
    change (W.stage (r j):ℝ) ≤ 1 + Real.log (1 + r j) at hSlow
    have hjLog := mul_le_mul_of_nonneg_left hLog₂ hj₀.le
    linarith only [hSlow, hLog, hLog₂, hjLog, hj₁]
  calc
    _ ≤ C*(4*(j:ℝ))^(23/32:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hStage (by norm_num)) hC.le
    _ = (C*(4:ℝ)^(23/32:ℝ))*(j:ℝ)^(23/32:ℝ) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hj₀.le, mul_assoc]
    _ ≤ (j:ℝ)^(9/32:ℝ)*(j:ℝ)^(23/32:ℝ) :=
      mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hj₀.le _)
    _ = _ := by rw [← Real.rpow_add hj₀, show (9/32:ℝ) + 23/32 = 1 by norm_num, Real.rpow_one]

private theorem opening_detector_index (c : Constants) (W : Windows) {L b lo : ℝ}
    (hL : 0 < L) (hlo : 0 < lo) {j : ℕ}
    (hMeet : (L*b^2)/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*(L*b^2))
    (hLoad : 1 ≤ (W.stage ((L*b^2)/(8*c.mass)) : ℝ)^(23/32:ℝ)*b^2)
    (hStage : (8*c.mass/(c.length*lo))*(W.stage (r j):ℝ)^(23/32:ℝ) ≤ j)
    (hUpper : r j ≤ (8/c.mass)*L) :
    let m := ⌈L/(r j*(c.length*lo))⌉₊
    1 ≤ m ∧ m ≤ j ∧ (m:ℝ)*r j ≤ ((c.length*lo)⁻¹+8/c.mass)*L ∧
      (m:ℝ)⁻¹ ≤ (r j/L)*(c.length*lo) := by
  intro m
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hr : 0 < r j := pow_pos (by norm_num) _
  let P := c.length*lo
  have hP : 0 < P := mul_pos hc hlo
  have hArg : (L*b^2)/(8*c.mass) ≤ r j :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hMeet.1])
  have hPower : (W.stage ((L*b^2)/(8*c.mass)) : ℝ)^(23/32:ℝ) ≤
      (W.stage (r j):ℝ)^(23/32:ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast W.increasing hArg) (by norm_num)
  have hRatio : L ≤ (W.stage (r j):ℝ)^(23/32:ℝ)*((8*c.mass)*r j) := calc
    _ ≤ ((W.stage (r j):ℝ)^(23/32:ℝ)*b^2)*L := le_mul_of_one_le_left hL.le
      (hLoad.trans (mul_le_mul_of_nonneg_right hPower (sq_nonneg _)))
    _ = (W.stage (r j):ℝ)^(23/32:ℝ)*(L*b^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hMeet.1]) (by positivity)
  have hCeilArg : L/(r j*P) ≤ (8*c.mass/P)*(W.stage (r j):ℝ)^(23/32:ℝ) := by
    apply (div_le_iff₀ (mul_pos hr hP)).mpr
    refine hRatio.trans_eq ?_
    field_simp
  have hX : 0 < L/(r j*P) := div_pos hL (mul_pos hr hP)
  have hm₁ : 1 ≤ m := Nat.ceil_pos.mpr hX
  have hmj : m ≤ j := Nat.ceil_le.mpr (hCeilArg.trans hStage)
  have hmBudget : (m:ℝ)*r j ≤ (P⁻¹+8/c.mass)*L := calc
    _ ≤ (L/(r j*P)+1)*r j :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hX.le).le hr.le
    _ = P⁻¹ * L + r j := by field_simp
    _ ≤ P⁻¹ * L + (8/c.mass)*L := add_le_add le_rfl hUpper
    _ = _ := (add_mul _ _ _).symm
  have hmFrequency : (m:ℝ)⁻¹ ≤ (r j/L)*P :=
    (inv_anti₀ hX (Nat.le_ceil _)).trans_eq (by rw [inv_div, div_mul_eq_mul_div])
  exact ⟨hm₁, hmj, hmBudget, hmFrequency⟩

private theorem opening_global_screens (c : Constants) :
    ∃ G : ℕ → ℕ → Finset Amp,
      (∀ m j g, g ∈ G m j → Annular g ∧ pairAmp g g = 1 ∧
        ∀ᵐ k ∂volume, k ∉ newtonGlobalBand c m j → g k = 0) ∧
      ∀ y : Amp, Amplitude y → 0 < normAmp y →
        ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ W : Windows,
          ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, 0 < b → L^(-1/100:ℝ) ≤ b →
            let d := L*b^2
            L^(99/100:ℝ) ≤ d → d ≤ L →
            1 ≤ (W.stage (d/(8*c.mass)) : ℝ)^(23/32:ℝ)*b^2 →
            ∀ j, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
            ∀ f : Amp, Amplitude f → Amplitude (toEnergy c f) →
              normAmp f ≤ L^(1/4:ℝ) → normAmp (toEnergy c (b⁻¹ • f) - y) ≤ η →
            ∃ m : ℕ, 1 ≤ m ∧ m ≤ j ∧ (m:ℝ)*r j ≤ K*L ∧
              ∃ g ∈ G m j, L^(-1/16:ℝ) ≤ |(pairAmp (dilate L f) g).re| := by
  obtain ⟨E, hE, hModes, hTest⟩ := newton_hit_modes c
  obtain ⟨G, hG, hCover⟩ := global_detector_menu c hE hModes
  refine ⟨G, hG, ?_⟩
  intro y hy hy₀
  obtain ⟨e, he, δ, hδ, η, hη, hMargin⟩ := hTest y hy hy₀
  obtain ⟨heA, _, lo, hi, hlo, _, hSupp⟩ := (hModes e he).1
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let P := c.length*lo
  have hP : 0 < P := mul_pos hc hlo
  refine ⟨η, hη, P⁻¹+8/c.mass, by positivity, ?_⟩
  intro W
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hHigh : ∀ᶠ j : ℕ in atTop, (8/c.mass)*(c.length*hi) ≤ Real.sqrt (r j) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_apply] using
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hr).eventually_ge_atTop
        ((8/c.mass)*(c.length*hi))
  have hTailErr : ∀ᶠ j : ℕ in atTop, (r j)^(-3:ℝ) ≤ δ/2 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3)).comp hr).eventually_le_const (half_pos hδ)
  obtain ⟨j₀, hTail⟩ := eventually_atTop.mp ((hCover e he).and
    (hHigh.and (hTailErr.and (opening_detector_stage W (C := 8*c.mass/P) (by positivity)))))
  filter_upwards [opening_hit_scale c j₀, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 21/400)).eventually_ge_atTop (δ/2)⁻¹]
    with L hScale hL₁ hRate
  intro b hb hbLo d hdLo hdHi hLoad j hMeet f hf hfEnergy hfSize hfClose
  obtain ⟨hj, _, hUpper, _, _, _, hSquare⟩ := hScale hdLo hdHi j hMeet
  obtain ⟨hNet, hHi, hErr, hStage⟩ := hTail j hj
  let B := r j
  have hBOne : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hB := zero_lt_one.trans_le hBOne
  have hL := zero_lt_one.trans_le hL₁
  let m := ⌈L/(B*P)⌉₊
  obtain ⟨hm₁, hmj, hmBudget, hLow⟩ := opening_detector_index c W hL hlo hMeet hLoad hStage hUpper
  have hmB : (m:ℝ) ≤ B := (Nat.cast_le.mpr hmj).trans (by
    dsimp only [B, r]
    exact_mod_cast j.lt_two_pow_self.le)
  have hRange : L ∈ Icc B⁻¹ (B ^ (2:ℕ)) :=
    ⟨(inv_le_one_of_one_le₀ hBOne).trans hL₁, hSquare⟩
  obtain ⟨g, hg, hDist⟩ := hNet m L hRange
    (global_detector_dilate_support c hL (div_pos hB hL) hm₁ hmB
      (div_mul_cancel₀ B hL.ne').le hUpper hLow hHi hSupp)
  let f₀ : Amp := b⁻¹ • f
  have hf₀ : Amplitude f₀ := line_valid hf _
  have hfEnergy₀ : Amplitude (toEnergy c f₀) := by
    have heq : toEnergy c f₀ = b⁻¹ • toEnergy c f := by
      funext p
      exact smul_comm (Real.sqrt (c.hbar * ‖p‖)) b⁻¹ (f p)
    rw [heq]
    exact line_valid hfEnergy _
  have hNorm : normAmp (dilate L f₀) = normAmp f₀ := by simp only [normAmp, dilate_pair hL]
  have hInvb : b⁻¹ ≤ L^(1/100:ℝ) := by
    refine (inv_anti₀ (Real.rpow_pos_of_pos hL _) hbLo).trans_eq ?_
    rw [neg_div, Real.rpow_neg hL.le, inv_inv]
  have hSize₀ : normAmp f₀ ≤ B := calc
    _ = b⁻¹ * normAmp f := by
      dsimp only [f₀]
      rw [normAmp_real_smul _ hf, abs_of_pos (inv_pos.mpr hb)]
    _ ≤ L^(1/100:ℝ)*L^(1/4:ℝ) :=
      mul_le_mul hInvb hfSize (Real.sqrt_nonneg _) (Real.rpow_nonneg hL.le _)
    _ ≤ L^(1/2:ℝ) := by
      rw [← Real.rpow_add hL]
      exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    _ ≤ _ := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hSquare).trans_eq (Real.sqrt_sq hB.le)
  have hPairErr : |(pairAmp (dilate L f₀) (dilate L e)).re - (pairAmp (dilate L f₀) g).re| ≤ δ/2 :=
    calc
      _ ≤ normAmp (dilate L f₀) * dist (ampLp (dilate L e)) (ampLp g) :=
        hitScreens_pair_error (dilate_valid hL hf₀) (dilate_valid hL heA) (hG m j g hg).1.1
      _ ≤ B*B^(-4:ℝ) := by
        rw [hNorm]
        exact mul_le_mul hSize₀ hDist dist_nonneg hB.le
      _ = B^(-3:ℝ) := by
        nth_rw 1 [← Real.rpow_one B]
        rw [← Real.rpow_add hB]
        congr 1
        norm_num
      _ ≤ δ/2 := hErr
  have hNormalized : δ/2 ≤ |(pairAmp (dilate L f₀) g).re| := by
    have hTriangle := abs_sub_le ((pairAmp (dilate L f₀) (dilate L e)).re)
      ((pairAmp (dilate L f₀) g).re) 0
    simp only [sub_zero] at hTriangle
    linarith only [hTriangle, hPairErr, hMargin f₀ hf₀ hfEnergy₀ hfClose L hL]
  have hRescale : f = b • f₀ := by
    dsimp only [f₀]
    rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have hDilate : dilate L f = (b:ℂ) • dilate L f₀ :=
    (congrArg (dilate L) hRescale).trans (dilate_smul_amp L (b:ℂ) f₀)
  have hPairScale : |(pairAmp (dilate L f) g).re| = b * |(pairAmp (dilate L f₀) g).re| := by
    rw [hDilate, pair_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_pos hb]
  have hAbsorb : L^(-21/400:ℝ) ≤ δ/2 := by
    rw [neg_div, Real.rpow_neg hL.le]
    exact (inv_anti₀ (inv_pos.mpr (half_pos hδ)) hRate).trans_eq (inv_inv _)
  refine ⟨m, hm₁, hmj, hmBudget, g, hg, ?_⟩
  calc
    _ = L^(-21/400:ℝ)*L^(-1/100:ℝ) := by rw [← Real.rpow_add hL]; congr 1; norm_num
    _ ≤ (δ/2)*b := mul_le_mul hAbsorb hbLo (Real.rpow_nonneg hL.le _) (half_pos hδ).le
    _ ≤ _ := by
      rw [hPairScale, mul_comm (δ/2)]
      exact mul_le_mul_of_nonneg_left hNormalized hb.le

/-- The finite menu selects a detector before the fluctuation input,
with index at most the meeting dyad and product `m*r j` at most `K*L`. -/
theorem opening_global_detectors (c : Constants) :
    ∃ G : ℕ → ℕ → Set (Op completedHilbert),
      (∀ m j, (G m j).Finite ∧ ∀ R ∈ G m j, NewtonHitSelected (newtonGlobalBand c m j) 15 R) ∧
      ∀ y : Amp, Amplitude y → 0 < normAmp y →
        ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ (W : Windows) (q : ℕ),
          ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, 0 < b → L^(-1/100:ℝ) ≤ b →
            let d := L*b^2
            L^(99/100:ℝ) ≤ d → d ≤ L →
            1 ≤ (W.stage (d/(8*c.mass)) : ℝ)^(23/32:ℝ)*b^2 →
            ∀ j, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
            ∀ f : Amp, Amplitude f → Amplitude (toEnergy c f) →
              normAmp f ≤ L^(1/4:ℝ) → normAmp (toEnergy c (b⁻¹ • f) - y) ≤ η →
            ∃ m : ℕ, 1 ≤ m ∧ m ≤ j ∧ (m:ℝ)*r j ≤ K*L ∧
              ∃ R ∈ G m j, ∀ v : completedHilbert.E,
                (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
                ‖v‖ ≤ 1 →
                let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
                ‖u - R u‖ ≤ (L^q)⁻¹ := by
  obtain ⟨E, hE, hScreen⟩ := opening_global_screens c
  let e (m j : ℕ) (g : ↥(E m j)) (_ : Fin 1) := g.val
  have he (m j : ℕ) (g : ↥(E m j)) (i : Fin 1) : Amplitude (e m j g i) :=
    (hE m j _ g.property).1.1
  have ho (m j : ℕ) (g : ↥(E m j)) (i k : Fin 1) :
      pairAmp (e m j g i) (e m j g k) = if i = k then 1 else 0 := by
    rw [ite_eq_left (Subsingleton.elim i k)]
    exact (hE m j _ g.property).2.1
  let R (m j : ℕ) (g : ↥(E m j)) :=
    1 - newton_hit_occupation_cut completedSectors (e m j g) (he m j g) (ho m j g) 15
  refine ⟨fun m j => range (R m j), ?_, ?_⟩
  · intro m j
    refine ⟨finite_range _, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact ⟨1, e m j g, he m j g, ho m j g, fun _ => (hE m j _ g.property).2.2, rfl⟩
  · intro y hy hy₀
    obtain ⟨η, hη, K, hK, hPick⟩ := hScreen y hy hy₀
    refine ⟨η, hη, K, hK, fun W q => ?_⟩
    filter_upwards [hPick W, opening_hit_incident c (K := 1) zero_lt_one q,
      eventually_ge_atTop (15:ℝ)] with L pick suppress hL
    intro b hb hbLo d hdLo hdHi hLoad j hMeet f hf hfEnergy hfSize hfClose
    obtain ⟨m, hm₁, hmj, hmBudget, g, hg, hOverlap⟩ :=
      pick hb hbLo hdLo hdHi hLoad j hMeet f hf hfEnergy hfSize hfClose
    let x : ↥(E m j) := ⟨g, hg⟩
    refine ⟨m, hm₁, hmj, hmBudget, R m j x, mem_range_self _, ?_⟩
    intro v hv hv' u
    have hs := suppress (B := (15:ℝ)) (by norm_num) (by simpa only [one_mul] using hL)
      (e m j x) (he m j x) (ho m j x) 0 hf hOverlap v hv hv'
    change ‖u - (u - newton_hit_occupation_cut completedSectors
      (e m j x) (he m j x) (ho m j x) 15 u)‖ ≤ _
    rw [sub_sub_cancel]
    simpa only [show ⌊(15:ℝ)⌋₊ = 15 by norm_num] using hs

end QG.Scalar.Dynamics.Einstein
