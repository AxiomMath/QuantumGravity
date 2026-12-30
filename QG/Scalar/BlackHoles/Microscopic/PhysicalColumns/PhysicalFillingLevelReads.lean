import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingLevelWindow
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingInterior

/-! Original momentum reads of the literal normalized masked filling, with the
priced rounded occupation and the copy-true flat three-leg marker. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFillingLevelReads

open BodyPlacement (Supported nearestScale markerBand)
open BandFockProduct (InRegion join join_support)
open PhysicalFillingGeometry (Bands scale markerWindow markerWindow_subset)
open PhysicalLocalizedFillingPrice (FillingShell momentumBudget windowWidth)
open PhysicalFillingCentreCut (cut cut_wave)
open PhysicalMaskedFillingInterior (markerRegion markerRegion_measurable)
open PhysicalMaskedFillingMarker (marker_energy)
open PhysicalCopyTrueMarker (referenceRadius referenceScale)
open FlatMarkerPhysical (coefficient coefficient_support)
open PhysicalFillingLevelGram (mainMarker Reads restore_inner_eq_zero)
open QG.Scalar.Binding.GlobalRowSpans (energyWindow)
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget price_kappa_pos priceChart_ratio_limits)
open QG.Canonical.BH.IdleLaw (Live)
open QG.Scalar.Laboratory (oneDateMarkerRadius_strict_eventually)
open private eventual_reference from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior
open private nearestScale_div_tendsto from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower
open private spacing_le_level_gap from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingOpening
open private eventually_spacing from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingLevelWindow

variable {c : Constants} {x : Realized c} {b : Radius} (p : Body.Calibration b)

structure Input (x : Realized c) (p : Body.Calibration b) (m τ rate count ext : ℝ)
    (bound : ℕ → ℝ) where
  shell : FillingShell x p m τ rate count ext bound
  q : ℕ
  bands : Bands q
  scale_eq : scale q = nearestScale m
  marker : x.H.E
  marker_wave : x.F.wave 3 marker =ᵐ[volume] coefficient c bands.pos τ
  marker_off : ∀ n, n ≠ 3 → x.F.wave n marker =ᵐ[volume] 0
  marker_in : InRegion x (markerRegion (c := c) m) marker

variable {p} {m τ rate count ext : ℝ} {bound : ℕ → ℝ}

private theorem Input.filling_outside (A : Input x p m τ rate count ext bound)
    (u : A.shell.coefficients) : InRegion x (markerRegion (c := c) m)ᶜ (A.shell.install u) := by
  intro n
  refine (A.shell.support u n).mono fun k hk σ hn i hm => ?_
  have hm' : frequency c (k i) ∈ markerBand (scale A.q) := by
    rw [A.scale_eq]
    exact hm
  have hf := (hk σ hn).2.1 i
  rw [← A.scale_eq] at hf
  exact (not_lt_of_ge hf.1) (A.bands.separates _ hm')

/-- The literal filling join followed by the common total-momentum cut and scalar eight. -/
def Input.column (A : Input x p m τ rate count ext bound) (u : A.shell.coefficients) : x.H.E :=
  (8 : ℂ) • cut x (momentumBudget A.q τ)
    (join (markerRegion_measurable m) (A.filling_outside u) A.marker_in)

private theorem flat_support {q : ℕ} (bands : Bands q) {v : x.H.E}
    (hτ : τ ≤ 1/8) (hW : x.F.wave 3 v =ᵐ[volume] coefficient c bands.pos τ)
    (hz : ∀ n, n ≠ 3 → x.F.wave n v =ᵐ[volume] 0)
    (hGuard : referenceRadius q τ ≤ (20*referenceScale q^(3/4:ℝ))⁻¹) :
    Supported x v (fun n k _ => n = 3 ∧
      (∀ i, frequency c (k i) ∈ markerWindow q) ∧ Body.energy c k ≤ 3*(scale q)^(-2/5:ℝ)) := by
  intro n
  by_cases hn : n = 3
  · subst n
    filter_upwards [hW, marker_energy x bands hτ hW hz hGuard 3] with k hk hE σ hne
    exact ⟨rfl, (coefficient_support c bands.pos hτ (le_refl (1:ℝ)) hGuard
      (by rwa [← hk])).2.2, (hE σ hne).2⟩
  · filter_upwards [hz n hn] with k hk σ hne
    exact (hne (congrFun hk σ)).elim

/-- The supplied flat marker read determines band membership without a placement assumption. -/
theorem marker_in {q : ℕ} (bands : Bands q) {v : x.H.E}
    (hq : scale q = nearestScale m) (hτ : τ ≤ 1/8)
    (hW : x.F.wave 3 v =ᵐ[volume] coefficient c bands.pos τ)
    (hz : ∀ n, n ≠ 3 → x.F.wave n v =ᵐ[volume] 0)
    (hGuard : referenceRadius q τ ≤ (20*referenceScale q^(3/4:ℝ))⁻¹) :
    InRegion x (markerRegion (c := c) m) v := by
  intro n
  refine (flat_support bands hτ hW hz hGuard n).mono fun k hk σ hn i => ?_
  rw [markerRegion, mem_preimage, ← hq]
  exact markerWindow_subset q ((hk σ hn).2.1 i)

/-- The join and cut preserve the actual rounded degree, main marker and exact
pure-shell energy. The whole-energy increment is bounded by the three marker legs. -/
theorem Input.raw_reads (A : Input x p m τ rate count ext bound)
    (u : A.shell.coefficients) (hτ : τ ≤ 1/8)
    (hGuard : referenceRadius A.q τ ≤ (20*referenceScale A.q^(3/4:ℝ))⁻¹) :
    Supported x (A.column u) (fun n k _ =>
      n = A.shell.degree+3 ∧
      (∀ i, frequency c (k i) ∈ Body.filling (scale A.q) ∪ markerBand (scale A.q)) ∧
      (∃ i, frequency c (k i) ∈ mainMarker A.q) ∧
      |Body.bandSum c k (Body.filling (scale A.q)) - priceTarget p true m| < windowWidth m τ ∧
      0 ≤ Body.energy c k - Body.bandSum c k (Body.filling (scale A.q)) ∧
      Body.energy c k - Body.bandSum c k (Body.filling (scale A.q)) ≤ 3*(scale A.q)^(-2/5:ℝ)) := by
  let v := join (markerRegion_measurable m) (A.filling_outside u) A.marker_in
  let z := cut x (momentumBudget A.q τ) v
  have hSplit := join_support (markerRegion_measurable m) (A.filling_outside u) A.marker_in
    (A.shell.support u) (flat_support A.bands hτ A.marker_wave A.marker_off hGuard)
  intro n
  filter_upwards [hSplit n, cut_wave x (momentumBudget A.q τ) n v,
    (visitSectors x).wave_smul n (8 : ℂ) z] with k hk hcut hsmul σ hnz
  change x.F.wave n ((8 : ℂ) • z) k σ ≠ 0 at hnz
  rw [show x.F.wave n ((8 : ℂ) • z) k σ = (8 : ℂ) * x.F.wave n z k σ from congrFun hsmul σ,
    show x.F.wave n z k σ = PhysicalFillingCentreCut.unitMask
      ((momentumBudget A.q τ)⁻¹ • Body.momentum c k) * x.F.wave n v k σ from congrFun hcut σ] at hnz
  obtain ⟨a, d, e, ⟨ha, hF, hPrice, _⟩, ⟨hd, hM, hEnergy⟩⟩ :=
    hk σ (right_ne_zero_of_mul (right_ne_zero_of_mul hnz))
  have hF' (i : Fin a) : frequency c (k (e (.inl i))) ∈ Body.filling (scale A.q) := by
    rw [A.scale_eq]
    exact hF i
  have hM' (i : Fin d) : frequency c (k (e (.inr i))) ∈ markerBand (scale A.q) :=
    markerWindow_subset _ (hM i)
  have hOut (i : Fin d) : frequency c (k (e (.inr i))) ∉ Body.filling (scale A.q) :=
    fun hi => (not_lt_of_ge hi.1) (A.bands.separates _ (hM' i))
  have hCard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin, ha, hd] at hCard
  have hBand : Body.bandSum c k (Body.filling (scale A.q)) = Body.energy c (k ∘ e ∘ Sum.inl) := by
    unfold Body.bandSum Body.energy
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [hF', hOut, ite_true, ite_false, Finset.sum_const_zero, add_zero, Function.comp_apply]
  have hTotal : Body.energy c k - Body.bandSum c k (Body.filling (scale A.q)) =
      Body.energy c (k ∘ e ∘ Sum.inr) := by
    rw [hBand]
    unfold Body.energy
    nth_rw 1 [← e.sum_comp]
    rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply, add_sub_cancel_left]
  refine ⟨hCard.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨i, rfl⟩ := e.surjective i
    rcases i with i | i
    · exact Or.inl (hF' i)
    · exact Or.inr (hM' i)
  · let j : Fin d := ⟨0, by omega⟩
    exact ⟨e (.inr j), true, hM j⟩
  · rw [hBand]
    exact hPrice
  · rw [hTotal]
    unfold Body.energy frequency
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (PhysicalMaskedFillingCutGraph.length_pos x).le (norm_nonneg _)
  · rwa [hTotal]

/-- Fixed calibration sets the scale of the ordinary shell energy window. -/
def energyScale (p : Body.Calibration b) : ℝ := (Body.kappa p true)^(-8/3:ℝ)

theorem energyScale_pos (p : Body.Calibration b) : 0 < energyScale p :=
  Real.rpow_pos_of_pos (price_kappa_pos p true) _

private theorem target_eq_rescaled {m : ℝ} (hm : 0 ≤ m) (ha : 0 < nearestScale m) :
    priceTarget p true m = energyScale p * (nearestScale m)^(5/3:ℝ) *
      (m / nearestScale m)^(8/3:ℝ) := by
  let a := nearestScale m
  have hκ := price_kappa_pos p true
  have he : m / Body.kappa p true = (m/a)*(a/Body.kappa p true) := by field_simp [show a ≠ 0 from ha.ne', hκ.ne']
  have hp : a^(8/3:ℝ)/a = a^(5/3:ℝ) := by
    calc
      _ = a^(8/3:ℝ)/a^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub (show 0 < a from ha), show (8/3:ℝ)-1 = 5/3 by norm_num]
  calc
    _ = (m/a)^(8/3:ℝ)*(a^(8/3:ℝ)*energyScale p)/a := by
      rw [priceTarget, he, Real.mul_rpow (div_nonneg hm ha.le) (div_nonneg ha.le hκ.le),
        Real.div_rpow ha.le hκ.le, energyScale, show (-8/3:ℝ) = -(8/3) by ring,
        Real.rpow_neg hκ.le, div_eq_mul_inv (a^(8/3:ℝ))]
    _ = _ := by change _ = energyScale p * a^(5/3:ℝ) * _; rw [← hp]; ring

/-- The literal full Fock energy, including the flat marker, fits the existing
ordinary-energy enclosure for distant fourth-root indices. -/
theorem eventually_ordinary_window (p : Body.Calibration b) {τ : ℝ} (hτ : τ ≤ 1/8) :
    ∀ᶠ m : ℝ in atTop, ∀ q : ℕ, scale q = nearestScale m → ∀ E D : ℝ,
      |E - priceTarget p true m| ≤ windowWidth m τ → 0 ≤ D-E →
      D-E ≤ 3*(scale q)^(-2/5:ℝ) → D ∈ energyWindow (energyScale p) q := by
  have hScale := (priceChart_ratio_limits p true).1
  have hEnergy : Tendsto (fun m => energyScale p * (nearestScale m)^(5/3:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/3)).comp hScale).const_mul_atTop (energyScale_pos p)
  have hRatio : Tendsto (fun m => m / nearestScale m) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using nearestScale_div_tendsto.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hPower : Tendsto (fun m => (m / nearestScale m)^(8/3:ℝ)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hRatio.rpow_const (p := (8/3:ℝ)) (Or.inr (by norm_num))
  filter_upwards [hScale.eventually_ge_atTop 1, hEnergy.eventually_ge_atTop 16,
    hPower.eventually_const_lt (by norm_num : (1/2:ℝ) < 1),
    hPower.eventually_lt_const (by norm_num : (1:ℝ) < 3/2), eventually_ge_atTop (1:ℝ)]
    with m hA hEn hLo hHi hm q hq E D hE hDE hUpper
  let L := energyScale p * (nearestScale m)^(5/3:ℝ)
  have hL : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 16).trans hEn
  have hE₁ := mul_le_mul_of_nonneg_left hLo.le hL
  have hE₂ := mul_le_mul_of_nonneg_left hHi.le hL
  rw [← target_eq_rescaled (zero_le_one.trans hm) (zero_lt_one.trans_le hA)] at hE₁ hE₂
  have hWidth : windowWidth m τ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith [hτ])
  have hMark : (scale q)^(-2/5:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simpa only [hq] using hA) (by norm_num)
  obtain ⟨hEL, hEU⟩ := abs_le.mp (hE.trans hWidth)
  change energyScale p * (scale q)^(5/3:ℝ) / 4 ≤ D ∧ D ≤ 2 * energyScale p * (scale q)^(5/3:ℝ)
  rw [hq, mul_assoc (2:ℝ)]
  change L/4 ≤ D ∧ D ≤ 2*L
  exact ⟨by linarith, by linarith⟩

private theorem eventually_marker_index (p : Body.Calibration b) :
    ∀ᶠ m : ℝ in atTop, ∀ q : ℕ, scale q = nearestScale m → 1024 ≤ q := by
  filter_upwards [(priceChart_ratio_limits p true).1.eventually_ge_atTop (scale 1024)] with m hm q hq
  by_contra! hq'
  have h : (q : ℝ) < 1024 := by exact_mod_cast hq'
  have hFloor : scale 1024 ≤ scale q := hq.symm ▸ hm
  exact (not_lt_of_ge hFloor) (pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by decide : 4 ≠ 0))

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- All three momentum reads on each actual normalized column, uniformly at
every upper live level with the original spacing and original nearest fourth power. -/
theorem eventually_reads_of_massRange (p : Body.Calibration b) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/2048) :
    ∀ᶠ j : ℕ in atTop, ∀ l : IdleLaw.Setting, l.1 = j →
      l.2.1 ∈ QG.Canonical.Aperture.massRange j → 0 < spacing l ∧
      ∀ i : ℕ, threshold l < mass l i →
        ∀ {rate count ext : ℝ} {bound : ℕ → ℝ}
          (A : Input x p (mass l i) τ rate count ext bound), 1024 ≤ A.q ∧
          ∀ u : A.shell.coefficients, Supported x (A.column u)
            (fun n k _ => n = A.shell.degree+3 ∧
              Reads (c := c) p k A.q (mass l i) (spacing l) (energyScale p)) := by
  have hτ₈ := hτ'.trans (by norm_num : (1/2048:ℝ) ≤ 1/8)
  have hFloor := (eventually_marker_index p).and ((eventually_ordinary_window p hτ₈).and
    (eventual_reference (oneDateMarkerRadius_strict_eventually hτ₈)))
  obtain ⟨m₀, h₀⟩ := eventually_atTop.mp hFloor
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp hr
  filter_upwards [PhysicalFillingLevelWindow.eventually_levelCut_of_massRange p (C := 1) (by norm_num) hτ',
    PhysicalFillingLevelWindow.eventually_spacing_of_massRange, ht.eventually_ge_atTop m₀]
    with j hCut hSp hLarge l hl hRange
  have hR : 0 < r j := by unfold r; positivity
  have hSpace : 0 < spacing l :=
    (mul_pos (show 0 < 2 * Real.pi / 3 by positivity)
      (Real.rpow_pos_of_pos hR (-6/5:ℝ))).trans_le (hSp l hl hRange)
  refine ⟨hSpace, ?_⟩
  intro i hi rate count ext bound A
  have hTh : threshold l = r j^(9/10:ℝ) := by rw [threshold, hl]
  have hMass : r j^(9/10:ℝ) ≤ mass l i := by rw [← hTh]; exact hi.le
  have hm₀ : m₀ ≤ mass l i := hLarge.trans hMass
  obtain ⟨hIndex, hEnergy, hRef⟩ := h₀ (mass l i) hm₀
  obtain ⟨_, _, hGuard⟩ := hRef A.q A.scale_eq
  refine ⟨hIndex A.q A.scale_eq, fun u n => (A.raw_reads u hτ₈ hGuard.le n).mono ?_⟩
  intro k hk σ hnz
  obtain ⟨hn, hLegs, hMark, hPrice, hLow, hHigh⟩ := hk σ hnz
  have hm : 1 ≤ mass l i := by
    have hR₁ : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
    exact (Real.one_le_rpow hR₁ (by norm_num : (0:ℝ) ≤ 9/10)).trans hMass
  have hPrice' : |Body.bandSum c k (Body.filling (scale A.q)) - priceTarget p true (mass l i)| ≤
      1 * (mass l i)^(-1+2*τ) := by
    rw [one_mul]
    exact hPrice.le.trans (Real.rpow_le_rpow_of_exponent_le hm (by linarith [hτ]))
  have hPriceNonneg : 0 ≤ Body.bandSum c k (Body.filling (scale A.q)) := by
    unfold Body.bandSum
    exact Finset.sum_nonneg fun i _ => by split <;> first
      | exact mul_nonneg (PhysicalMaskedFillingCutGraph.length_pos x).le (norm_nonneg _)
      | norm_num
  exact ⟨hn, ⟨hLegs, hMark, hCut l hl hRange hi.le hPriceNonneg A.scale_eq hPrice',
    hEnergy A.q A.scale_eq _ _ hPrice.le hLow hHigh⟩⟩

theorem eventually_reads (p : Body.Calibration b) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/2048) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j → 0 < spacing l.val ∧
      ∀ i : ℕ, threshold l.val < mass l.val i →
        ∀ {rate count ext : ℝ} {bound : ℕ → ℝ}
          (A : Input x p (mass l.val i) τ rate count ext bound), 1024 ≤ A.q ∧
          ∀ u : A.shell.coefficients, Supported x (A.column u)
            (fun n k _ => n = A.shell.degree+3 ∧
              Reads (c := c) p k A.q (mass l.val i) (spacing l.val) (energyScale p)) :=
  (eventually_reads_of_massRange p hτ hτ').mono fun _ h l hl =>
    h l.val hl (hl ▸ l.property.2.1)

/-- Distinct original high levels of the same live setting have exact zero
Gram for the literal normalized cut, after arbitrary independent translations. -/
theorem eventually_cross_level_of_massRange (p : Body.Calibration b) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/2048) :
    ∀ᶠ j : ℕ in atTop, ∀ l : IdleLaw.Setting, l.1 = j →
      l.2.1 ∈ QG.Canonical.Aperture.massRange j →
      ∀ i i' : ℕ, i ≠ i' → threshold l < mass l i → threshold l < mass l i' →
        ∀ {rate count ext rate' count' ext' : ℝ} {bound bound' : ℕ → ℝ}
          (A : Input x p (mass l i) τ rate count ext bound)
          (A' : Input x p (mass l i') τ rate' count' ext' bound'),
        ∀ (u : A.shell.coefficients) (u' : A'.shell.coefficients) (X Y : Space3),
          ⟪restore x 0 X (A.column u), restore x 0 Y (A'.column u')⟫_ℂ = 0 := by
  filter_upwards [eventually_reads_of_massRange p hτ hτ'] with j hj l hl hRange i i' hne hi hi'
  intro rate count ext rate' count' ext' bound bound' A A' u u' X Y
  obtain ⟨hSp, hRead⟩ := hj l hl hRange
  obtain ⟨hq, hv⟩ := hRead i hi A
  obtain ⟨hq', hv'⟩ := hRead i' hi' A'
  exact restore_inner_eq_zero p hq hq' hSp (spacing_le_level_gap hSp.le hne) (energyScale_pos p)
    (fun n => (hv u n).mono fun _ hk σ hnz => (hk σ hnz).2)
    (fun n => (hv' u' n).mono fun _ hk σ hnz => (hk σ hnz).2) X Y

theorem eventually_cross_level (p : Body.Calibration b) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/2048) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      ∀ i i' : ℕ, i ≠ i' → threshold l.val < mass l.val i → threshold l.val < mass l.val i' →
        ∀ {rate count ext rate' count' ext' : ℝ} {bound bound' : ℕ → ℝ}
          (A : Input x p (mass l.val i) τ rate count ext bound)
          (A' : Input x p (mass l.val i') τ rate' count' ext' bound'),
        ∀ (u : A.shell.coefficients) (u' : A'.shell.coefficients) (X Y : Space3),
          ⟪restore x 0 X (A.column u), restore x 0 Y (A'.column u')⟫_ℂ = 0 :=
  (eventually_cross_level_of_massRange p hτ hτ').mono fun _ h l hl =>
    h l.val hl (hl ▸ l.property.2.1)

end QG.Scalar.Microscopic.PhysicalFillingLevelReads
