import QG.Scalar.Laboratory.Newton.Probes.NewtonHitScreens
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFinite
import QG.Scalar.Integration.LocalTests.RegisteredBandTests

/-! Finite detector menus with a fixed inverse-radius lower frequency edge. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (nearBand)
open QG.Scalar.Laboratory (newton_hit_modes newton_hit_incident newton_hit_occupation_cut NewtonHitSelected)
open private hitMenu_exhaustion hitMenu_dilate_annular hitMenu_finite_net
  from QG.Scalar.Laboratory.Newton.Probes.NewtonHitMenu
open private hitScreens_meeting hitScreens_pair_error from QG.Scalar.Laboratory.Newton.Probes.NewtonHitScreens

set_option autoImplicit false
set_option maxRecDepth 4096

/-- The nearby band with an additional lower edge proportional to the
inverse dyadic radius. -/
def newtonGlobalBand (c : Constants) (m j : ℕ) : Set Space3 :=
  nearBand c j ∩ {p | ((m : ℝ) * r j)⁻¹ ≤ frequency c p}

private theorem global_detector_net (V : Set Space3) (j : ℕ) {e : Amp} (he : Annular e)
    (hUnit : pairAmp e e = 1) :
    ∃ N : Finset Amp, (∀ g ∈ N, Annular g ∧ pairAmp g g = 1 ∧
      ∀ᵐ k ∂volume, k ∉ V → g k = 0) ∧
      ∀ L ∈ Icc (r j)⁻¹ (r j ^ (2 : ℕ)),
        (∀ᵐ k ∂volume, k ∉ V → dilate L e k = 0) →
        ∃ g ∈ N, dist (ampLp (dilate L e)) (ampLp g) ≤ (r j) ^ (-4 : ℝ) := by
  let I := Icc (r j)⁻¹ (r j ^ (2 : ℕ))
  have hB : 0 < r j := pow_pos (by norm_num) _
  let toPositive (L : I) : Ioi (0 : ℝ) := ⟨L, (inv_pos.mpr hB).trans_le L.property.1⟩
  let W := (fun L : Ioi (0 : ℝ) => ampLp (dilate (L : ℝ) e)) ∘ toPositive
  have hPositive : Continuous toPositive := continuous_subtype_val.subtype_mk _
  have hW := (Geometry.ampLp_dilate_continuous he.1).comp hPositive
  let S : Set I := {L | ∀ᵐ k ∂volume, k ∉ V → dilate (L : ℝ) e k = 0}
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let ε : ℝ≥0 := ⟨(r j) ^ (-4 : ℝ), Real.rpow_nonneg hB.le _⟩
  have hε : ε ≠ 0 := fun h =>
    (Real.rpow_pos_of_pos hB (-4)).ne' (congrArg (fun x : ℝ≥0 => (x : ℝ)) h)
  obtain ⟨T, hTS, hCover⟩ := hitMenu_finite_net (W := W) hW S ε hε
  let N : Finset Amp := T.image (fun t : I => dilate (t : ℝ) e)
  refine ⟨N, ?_, ?_⟩
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    have hPos := (toPositive t).property
    exact ⟨hitMenu_dilate_annular hPos he, (dilate_pair hPos e e).trans hUnit, hTS t ht⟩
  · intro L hL hSupp
    obtain ⟨t, ht, hDist⟩ := hCover ⟨L, hL⟩ hSupp
    exact ⟨dilate (t : ℝ) e, Finset.mem_image_of_mem _ ht, hDist⟩

private theorem global_detector_menu (c : Constants) {E : Set Amp} (hE : E.Countable)
    (hModes : ∀ e ∈ E, Annular e ∧ pairAmp e e = 1) :
    ∃ G : ℕ → ℕ → Finset Amp,
      (∀ m j g, g ∈ G m j → Annular g ∧ pairAmp g g = 1 ∧
        ∀ᵐ k ∂volume, k ∉ newtonGlobalBand c m j → g k = 0) ∧
      ∀ e ∈ E, ∀ᶠ j in atTop, ∀ m : ℕ, ∀ L ∈ Icc (r j)⁻¹ (r j ^ (2 : ℕ)),
        (∀ᵐ k ∂volume, k ∉ newtonGlobalBand c m j → dilate L e k = 0) →
        ∃ g ∈ G m j, dist (ampLp (dilate L e)) (ampLp g) ≤ (r j) ^ (-4 : ℝ) := by
  obtain ⟨F, _, hFE, hTail⟩ := hitMenu_exhaustion hE
  have hNet (m j : ℕ) (e : {e // e ∈ F j}) :=
    global_detector_net (newtonGlobalBand c m j) j
      (hModes e.val (hFE j e.property)).1 (hModes e.val (hFE j e.property)).2
  choose N hModesN hCover using hNet
  let G (m j : ℕ) := (F j).attach.biUnion (N m j)
  refine ⟨G, ?_, ?_⟩
  · intro m j g hg
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hg
    exact hModesN m j e g he
  · intro e he
    filter_upwards [hTail e he] with j hej
    intro m L hL hSupp
    let u : {e // e ∈ F j} := ⟨e, hej⟩
    obtain ⟨g, hg, hDist⟩ := hCover m j u L hL hSupp
    exact ⟨g, Finset.mem_biUnion.mpr ⟨u, Finset.mem_attach _ _, hg⟩, hDist⟩

private theorem global_detector_dilate_support (c : Constants) {m j : ℕ}
    {L a b lo hi : ℝ} (hL : 0 < L) (ha : 0 < a) (hm : 1 ≤ m) (hmB : (m : ℝ) ≤ r j)
    (hLeft : a * L ≤ r j) (hRight : r j ≤ b * L)
    (hLow : (m : ℝ)⁻¹ ≤ a * (c.length * lo))
    (hHigh : b * (c.length * hi) ≤ Real.sqrt (r j)) {e : Amp}
    (hSupp : ∀ k, ‖k‖ ∉ Icc lo hi → e k = 0) :
    ∀ᵐ k ∂volume, k ∉ newtonGlobalBand c m j → dilate L e k = 0 := by
  let B := r j
  have hBOne : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hB : 0 < B := zero_lt_one.trans_le hBOne
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm)
  have hc : 0 ≤ c.length := Real.sqrt_nonneg _
  have hNear : (B^3)⁻¹ ≤ ((m : ℝ)*B)⁻¹ := by
    apply inv_anti₀ (mul_pos hm₀ hB)
    calc
      _ ≤ B*B := mul_le_mul_of_nonneg_right hmB hB.le
      _ = B^2 := (pow_two B).symm
      _ ≤ B^3 := pow_le_pow_right₀ hBOne (by decide)
  refine ae_of_all _ fun k hk => ?_
  have he : ‖L • k‖ ∉ Icc lo hi := by
    intro h
    apply hk
    have hFreq : 0 ≤ frequency c k := mul_nonneg hc (norm_nonneg _)
    have hScale : c.length * ‖L • k‖ = frequency c k * L := by
      rw [norm_smul, Real.norm_of_nonneg hL.le, frequency]
      ring
    have hLo : c.length * lo ≤ frequency c k * L :=
      (mul_le_mul_of_nonneg_left h.1 hc).trans_eq hScale
    have hHi : frequency c k * L ≤ c.length * hi :=
      hScale.symm.le.trans (mul_le_mul_of_nonneg_left h.2 hc)
    have hLower : ((m : ℝ)*B)⁻¹ ≤ frequency c k := by
      rw [← one_div]
      apply (div_le_iff₀ (mul_pos hm₀ hB)).2
      calc
        1 = (m : ℝ)⁻¹ * (m : ℝ) := (inv_mul_cancel₀ hm₀.ne').symm
        _ ≤ (a * (c.length * lo)) * (m : ℝ) := mul_le_mul_of_nonneg_right hLow hm₀.le
        _ ≤ (a * (frequency c k * L)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLo ha.le) hm₀.le
        _ = frequency c k * ((m : ℝ) * (a * L)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLeft hm₀.le) hFreq
    have hb : 0 ≤ b := by
      have : 0 < b * L := hB.trans_le hRight
      exact ((mul_pos_iff_of_pos_right hL).mp this).le
    have hUpper : frequency c k ≤ (Real.sqrt B)⁻¹ := by
      rw [← Real.sqrt_div_self]
      apply (le_div_iff₀ hB).2
      calc
        _ ≤ frequency c k * (b * L) := mul_le_mul_of_nonneg_left hRight hFreq
        _ = b * (frequency c k * L) := by ring
        _ ≤ b * (c.length * hi) := mul_le_mul_of_nonneg_left hHi hb
        _ ≤ Real.sqrt B := hHigh
    exact ⟨⟨hNear.trans hLower, hUpper⟩, hLower⟩
  funext i
  simp [dilate, hSupp _ he]

private theorem global_detector_screens (c : Constants) :
    ∃ G : ℕ → ℕ → Finset Amp,
      (∀ m j g, g ∈ G m j → Annular g ∧ pairAmp g g = 1 ∧
        ∀ᵐ k ∂volume, k ∉ newtonGlobalBand c m j → g k = 0) ∧
      ∀ y : Amp, Amplitude y → 0 < normAmp y →
        ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ),
          ∀ a b D : ℝ, 0 < a → 0 < b → 0 < D → ∃ m : ℕ, 1 ≤ m ∧
            ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, a * L ≤ r j → r j ≤ b * L →
              ∀ f : Amp, Amplitude f → Amplitude (toEnergy c f) →
                normAmp f ≤ D * L ^ (1 / 4 : ℝ) →
                normAmp (toEnergy c f - y) ≤ η →
                ∃ g ∈ G m j, δ ≤ |(pairAmp (dilate L f) g).re| := by
  obtain ⟨E, hE, hModes, hTest⟩ := newton_hit_modes c
  obtain ⟨G, hG, hCover⟩ := global_detector_menu c hE hModes
  refine ⟨G, hG, ?_⟩
  intro y hy hyPos
  obtain ⟨e, he, δ, hδ, η, hη, hMargin⟩ := hTest y hy hyPos
  obtain ⟨heA, _, lo, hi, hlo, _, hSupp⟩ := (hModes e he).1
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  refine ⟨δ / 2, half_pos hδ, η, hη, ?_⟩
  intro a b D ha hb hD
  have hLo : 0 < a * (c.length * lo) := mul_pos ha (mul_pos hc hlo)
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (a * (c.length * lo))⁻¹)
  have hm₁ : 1 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hLow : (m : ℝ)⁻¹ ≤ a * (c.length * lo) :=
    (inv_anti₀ (inv_pos.mpr hLo) ((le_max_right _ _).trans hm)).trans_eq (inv_inv _)
  refine ⟨m, hm₁, ?_⟩
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hHigh : ∀ᶠ j : ℕ in atTop, b * (c.length * hi) ≤ Real.sqrt (r j) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_apply] using
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hr).eventually_ge_atTop
        (b * (c.length * hi))
  have hTailErr : ∀ᶠ j : ℕ in atTop, D * (r j) ^ (-3 : ℝ) ≤ δ / 2 :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp hr).const_mul D).eventually
      (Iio_mem_nhds (by simpa only [mul_zero] using half_pos hδ)) |>.mono fun _ h => h.le
  have hTail := (hCover e he).and <| (hr.eventually_ge_atTop a⁻¹).and <|
    (hr.eventually_ge_atTop (m : ℝ)).and <| hHigh.and hTailErr
  filter_upwards [hitScreens_meeting ha hTail, eventually_ge_atTop (1 : ℝ)] with L hMeet hL₁
  intro j hLeft hRight f hf hfEnergy hfSize hfClose
  obtain ⟨hNet, hInv, hmB, hHi, hErr⟩ := hMeet j hLeft
  let B := r j
  have hBOne : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hB : 0 < B := zero_lt_one.trans_le hBOne
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hRange : L ∈ Icc B⁻¹ (B ^ (2 : ℕ)) := by
    refine ⟨(inv_le_one_of_one_le₀ hBOne).trans hL₁, ?_⟩
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      _ ≤ B := hLeft
      _ = a * (B * a⁻¹) := by field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hInv hB.le) ha.le
  obtain ⟨g, hg, hDist⟩ := hNet m L hRange
    (global_detector_dilate_support c hL ha hm₁ hmB hLeft hRight hLow hHi hSupp)
  have hScale : L ^ (1 / 4 : ℝ) ≤ B := calc
    _ ≤ (B ^ (2 : ℕ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hL.le hRange.2 (by norm_num)
    _ = B ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast_mul hB.le]; norm_num
    _ ≤ B := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hBOne (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hNorm : normAmp (dilate L f) = normAmp f := by simp only [normAmp, dilate_pair hL]
  have hPower : B ^ (-4 : ℝ) * B = B ^ (-3 : ℝ) := calc
    _ = B ^ (-4 : ℝ) * B ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hB]; norm_num
  have hPairErr : |(pairAmp (dilate L f) (dilate L e)).re - (pairAmp (dilate L f) g).re| ≤ δ / 2 :=
    calc
      _ ≤ normAmp (dilate L f) * dist (ampLp (dilate L e)) (ampLp g) :=
        hitScreens_pair_error (dilate_valid hL hf) (dilate_valid hL heA) (hG m j g hg).1.1
      _ ≤ (D * B) * B ^ (-4 : ℝ) := by
        rw [hNorm]
        exact mul_le_mul (hfSize.trans (mul_le_mul_of_nonneg_left hScale hD.le))
          hDist dist_nonneg (mul_nonneg hD.le hB.le)
      _ = D * B ^ (-3 : ℝ) := by rw [mul_assoc, mul_comm B, hPower]
      _ ≤ δ / 2 := hErr
  have hTriangle := abs_sub_le ((pairAmp (dilate L f) (dilate L e)).re)
    ((pairAmp (dilate L f) g).re) 0
  simp only [sub_zero] at hTriangle
  refine ⟨g, hg, ?_⟩
  linarith only [hTriangle, hPairErr, hMargin f hf hfEnergy hfClose L hL]

/-- A finite menu at each dyad and lower edge detects the displaced input
uniformly over the joint incident band. The target neighbourhood precedes
the meeting constants and the lower edge precedes the scale and decay order. -/
theorem newton_global_detectors (c : Constants) :
    ∃ G : ℕ → ℕ → Set (Op completedHilbert),
      (∀ m j, (G m j).Finite ∧ ∀ R ∈ G m j, NewtonHitSelected (newtonGlobalBand c m j) 15 R) ∧
      ∀ y : Amp, Amplitude y → 0 < normAmp y →
        ∃ η > (0 : ℝ), ∀ a b D : ℝ, 0 < a → 0 < b → 0 < D →
          ∃ m : ℕ, 1 ≤ m ∧ ∀ q : ℕ,
            ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, a * L ≤ r j → r j ≤ b * L →
              ∀ f : Amp, Amplitude f → Amplitude (toEnergy c f) →
                normAmp f ≤ D * L ^ (1 / 4 : ℝ) → normAmp (toEnergy c f - y) ≤ η →
                ∃ R ∈ G m j, ∀ v : completedHilbert.E,
                  (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
                  ‖v‖ ≤ 1 →
                  let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
                  ‖u - R u‖ ≤ (L^q)⁻¹ := by
  obtain ⟨E, hE, hScreen⟩ := global_detector_screens c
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
    obtain ⟨δ, hδ, η, hη, hPick⟩ := hScreen y hy hy₀
    refine ⟨η, hη, ?_⟩
    intro a b D ha hb hD
    obtain ⟨m, hm, hPick⟩ := hPick a b D ha hb hD
    refine ⟨m, hm, fun q => ?_⟩
    filter_upwards [hPick, newton_hit_incident c hδ (K := 1) zero_lt_one q,
      eventually_ge_atTop (15 : ℝ)] with L pick suppress hL
    intro j hLeft hRight f hf hfEnergy hfSize hfClose
    obtain ⟨g, hg, hOverlap⟩ := pick j hLeft hRight f hf hfEnergy hfSize hfClose
    let x : ↥(E m j) := ⟨g, hg⟩
    refine ⟨R m j x, mem_range_self _, ?_⟩
    intro v hv hv' u
    have hs := suppress (B := (15 : ℝ)) (by norm_num) (by simpa only [one_mul] using hL)
      (e m j x) (he m j x) (ho m j x) 0 hf hOverlap v hv hv'
    change ‖u - (u - newton_hit_occupation_cut completedSectors
      (e m j x) (he m j x) (ho m j x) 15 u)‖ ≤ _
    rw [sub_sub_cancel]
    simpa only [show ⌊(15 : ℝ)⌋₊ = 15 by norm_num] using hs

end QG.Scalar.Fields
