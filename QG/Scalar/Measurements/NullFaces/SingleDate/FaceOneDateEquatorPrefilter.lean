import QG.Canonical.BlackHoles.BodyPlacement
import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFillingBins
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateKineticRank

/-! The paired physical modes and the balanced occupation count before neutral filtering.
The binding construction supplies the paired one-particle section. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped BigOperators Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.Canonical.BodyPlacement (Supported)
open QG.Scalar.Binding (groupedFillingOccupations roundedBinPopulation)
open private boseScale_fourth ballVolume from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateKineticRank

variable {C : ℝ} {z g : ℝ → ℝ} {lower upper entropy : ℝ}

/-- The one-sign mode density after the fixed phase-volume loss. -/
def oneDatePrefilterDensity (D : OneDateFillingBinDesign C z g lower upper entropy)
    (ξ : ℝ) (i : Fin D.size) : ℝ :=
  (1 - ξ) * oneDateBinDensity C (D.lo i) (D.hi i)

/-- There are exactly this many retained modes in each sign of a bin. -/
def oneDatePrefilterModeCount (D : OneDateFillingBinDesign C z g lower upper entropy)
    (ξ K : ℝ) (i : Fin D.size) : ℕ :=
  ⌊oneDatePrefilterDensity D ξ i * K ^ 3⌋₊

abbrev OneDatePrefilterMode (D : OneDateFillingBinDesign C z g lower upper entropy)
    (ξ K : ℝ) (j : Fin D.size × Fin 2) :=
  Fin (oneDatePrefilterModeCount D ξ K j.1)

abbrev OneDatePrefilterLabel (D : OneDateFillingBinDesign C z g lower upper entropy)
    (ξ K : ℝ) :=
  Σ j, OneDatePrefilterMode D ξ K j

/-- Both signs in each bin use the same rounded population. -/
def oneDatePrefilterPopulation (D : OneDateFillingBinDesign C z g lower upper entropy)
    (ξ K : ℝ) (i : Fin D.size) : ℕ :=
  roundedBinPopulation (Mode := OneDatePrefilterMode D ξ K) (fun j => z (D.tag j.1)) (i, 0)

/-- The literal occupation assignments on the paired, rounded mode lists. -/
def oneDatePrefilterOccupations (D : OneDateFillingBinDesign C z g lower upper entropy)
    (ξ K : ℝ) : Finset (OneDatePrefilterLabel D ξ K → ℕ) :=
  groupedFillingOccupations (Mode := OneDatePrefilterMode D ξ K)
    (fun j => oneDatePrefilterPopulation D ξ K j.1)

/-- The exact rounded alphabet contains an occupation assignment even if
a small-scale bin has no modes, since its rounded population is then zero. -/
theorem oneDate_prefilter_occupations_card_pos
    (D : OneDateFillingBinDesign C z g lower upper entropy) (ξ K : ℝ) :
    0 < (oneDatePrefilterOccupations D ξ K).card := by
  rw [oneDatePrefilterOccupations, QG.Scalar.Binding.groupedFilling_card]
  apply Finset.prod_pos
  intro j _
  simp only [Fintype.card_fin]
  by_cases h : oneDatePrefilterModeCount D ξ K j.1 = 0
  · have hp : oneDatePrefilterPopulation D ξ K j.1 = 0 := by
      simp [oneDatePrefilterPopulation, roundedBinPopulation, h]
    simp [h, hp]
  · exact Nat.choose_pos (by omega)

private theorem rounded_population_eq (D : OneDateFillingBinDesign C z g lower upper entropy)
    (ξ K : ℝ) (i : Fin D.size) (s : Fin 2) :
    roundedBinPopulation (Mode := OneDatePrefilterMode D ξ K) (fun j => z (D.tag j.1)) (i, s) =
      oneDatePrefilterPopulation D ξ K i := rfl

private theorem prefilterDensity_pos (D : OneDateFillingBinDesign C z g lower upper entropy)
    (hC : 0 < C) {ξ : ℝ} (hξ : ξ < 1) (i : Fin D.size) :
    0 < oneDatePrefilterDensity D ξ i := by
  have hi := (D.tag_inside i).1.trans (D.tag_inside i).2
  unfold oneDatePrefilterDensity oneDateBinDensity
  exact mul_pos (sub_pos.mpr hξ) (div_pos
    (mul_pos hC (sub_pos.mpr (pow_lt_pow_left₀ hi (D.lo_pos i).le (by decide)))) (by norm_num))

private theorem entropy_scaling {r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z) :
    oneDateBinEntropy r (r * z) = r * oneDateBinEntropy 1 z := by
  by_cases hz₀ : z = 0
  · simp [hz₀, oneDateBinEntropy]
  unfold oneDateBinEntropy
  rw [show r + r * z = r * (1 + z) by ring, Real.log_mul hr.ne' (by positivity),
    Real.log_mul hr.ne' hz₀, Real.log_one]
  ring

/-- A strictly positive loss can be fixed before taking the large-scale limit.
Both energy margins and the entropy margin hold for the densities after loss. -/
theorem oneDate_prefilter_choose_slack
    (D : OneDateFillingBinDesign C z (oneDateBinEntropy 1) lower upper entropy)
    (hC : 0 < C) (hz : ∀ i, 0 ≤ z (D.tag i)) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1,
      lower < ∑ i, 2 * D.lo i * (oneDatePrefilterDensity D ξ i * z (D.tag i)) ∧
      (∑ i, 2 * D.hi i * (oneDatePrefilterDensity D ξ i * z (D.tag i))) < upper ∧
      entropy < ∑ i, 2 * oneDateBinEntropy (oneDatePrefilterDensity D ξ i)
        (oneDatePrefilterDensity D ξ i * z (D.tag i)) := by
  let linearEnergy (e : Fin D.size → ℝ) (ξ : ℝ) :=
    ∑ i, 2 * e i * (oneDatePrefilterDensity D ξ i * z (D.tag i))
  let linearEntropy (ξ : ℝ) :=
    ∑ i, 2 * oneDatePrefilterDensity D ξ i * oneDateBinEntropy 1 (z (D.tag i))
  have hE (e : Fin D.size → ℝ) : Continuous (linearEnergy e) := by
    unfold linearEnergy oneDatePrefilterDensity
    fun_prop
  have hH : Continuous linearEntropy := by
    unfold linearEntropy oneDatePrefilterDensity
    fun_prop
  have hE0 (e : Fin D.size → ℝ) : linearEnergy e 0 =
      ∑ i, 2 * oneDateBinDensity C (D.lo i) (D.hi i) * e i * z (D.tag i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [oneDatePrefilterDensity, sub_zero, one_mul]
    ring
  have hH0 : linearEntropy 0 =
      ∑ i, 2 * oneDateBinDensity C (D.lo i) (D.hi i) * oneDateBinEntropy 1 (z (D.tag i)) := by
    simp only [linearEntropy, oneDatePrefilterDensity, sub_zero, one_mul]
  have hLo : lower < linearEnergy D.lo 0 := hE0 D.lo ▸ D.lower_energy
  have hHi : linearEnergy D.hi 0 < upper := hE0 D.hi ▸ D.upper_energy
  have hEn : entropy < linearEntropy 0 := hH0 ▸ D.lower_entropy
  have hNear :=
    ((hE D.lo).continuousAt.tendsto.eventually_const_lt hLo).and
      (((hE D.hi).continuousAt.tendsto.eventually_lt_const hHi).and
        (hH.continuousAt.tendsto.eventually_const_lt hEn))
  let f := 𝓝[>] (0 : ℝ)
  let : NeBot f := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
  have hPos : ∀ᶠ ξ in f, ξ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨ξ, hξ, hξ₁, hlo, hhi, hEntropy⟩ :=
    (hPos.and (((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).and hNear).filter_mono
      nhdsWithin_le_nhds)).exists
  refine ⟨ξ, ⟨hξ, hξ₁⟩, hlo, hhi, hEntropy.trans_eq ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [entropy_scaling (prefilterDensity_pos D hC hξ₁ i) (hz i), mul_assoc]

/-- The count and both endpoint population bounds use the same floors,
uniformly for all sufficiently large real filling scales. -/
theorem oneDate_prefilter_count_and_endpoints
    (D : OneDateFillingBinDesign C z g lower upper entropy)
    (hC : 0 < C) {ξ : ℝ} (hξ : ξ < 1) (hz : ∀ i, 0 ≤ z (D.tag i))
    (hlo : lower < ∑ i, 2 * D.lo i * (oneDatePrefilterDensity D ξ i * z (D.tag i)))
    (hhi : (∑ i, 2 * D.hi i * (oneDatePrefilterDensity D ξ i * z (D.tag i))) < upper)
    (hEntropy : entropy < ∑ i, 2 * oneDateBinEntropy (oneDatePrefilterDensity D ξ i)
      (oneDatePrefilterDensity D ξ i * z (D.tag i))) :
    ∀ᶠ K : ℝ in atTop,
      entropy * K ^ 3 ≤ Real.log ((oneDatePrefilterOccupations D ξ K).card : ℝ) ∧
      lower * K ^ 3 ≤ ∑ i, 2 * D.lo i * (oneDatePrefilterPopulation D ξ K i : ℝ) ∧
      (∑ i, 2 * D.hi i * (oneDatePrefilterPopulation D ξ K i : ℝ)) ≤ upper * K ^ 3 := by
  refine (Filter.eventually_iff_seq_eventually).2 ?_
  intro K hK
  let S (n : ℕ) := K n ^ 3
  have hS : Tendsto S atTop atTop := (tendsto_pow_atTop (n := 3) (by decide)).comp hK
  have hDensity := prefilterDensity_pos D hC hξ
  have hr (i : Fin D.size) :
      Tendsto (fun n => (oneDatePrefilterModeCount D ξ (K n) i : ℝ) / S n)
        atTop (𝓝 (oneDatePrefilterDensity D ξ i)) :=
    oneDate_floorScaledDensity_tendsto hS (hDensity i).le
  have hm (i : Fin D.size) :
      Tendsto (fun n => (oneDatePrefilterPopulation D ξ (K n) i : ℝ) / S n)
        atTop (𝓝 (oneDatePrefilterDensity D ξ i * z (D.tag i))) := by
    simpa only [oneDatePrefilterPopulation, roundedBinPopulation, Fintype.card_fin] using
      oneDate_roundedPopulation_tendsto hS (hr i) (hz i)
  have hCard := oneDate_signedFilling_log_card_tendsto
    (Mode := fun n => OneDatePrefilterMode D ξ (K n)) (z := fun i => z (D.tag i))
    hS (fun _ _ _ => rfl)
    (fun i => by simpa only [Fintype.card_fin] using hr i) hDensity hz
  have hLog := oneDate_log_card_margin hS hCard
    (loss := fun _ => 0) (by simp) hEntropy
  have hEnergy := oneDate_signedBin_price_margins hS hm hlo hhi
  filter_upwards [hLog, hEnergy] with n hn hEn
  refine ⟨?_, hEn⟩
  have heq :
      roundedBinPopulation (Mode := OneDatePrefilterMode D ξ (K n)) (fun j => z (D.tag j.1)) =
        fun j => oneDatePrefilterPopulation D ξ (K n) j.1 :=
    funext fun j => rounded_population_eq D ξ (K n) j.1 j.2
  simpa only [add_zero, oneDatePrefilterOccupations, heq, S] using hn

/-- The B-owned exact paired section needed for the prefilter count. Each
bin supplies an orthonormal pair of equally sized banks, related by the
original physical mate, with both banks in the same canonical band. -/
def OneDatePairedBinSupplier {c : Constants} (x : Realized c)
    (D : OneDateFillingBinDesign C z g lower upper entropy) (ξ : ℝ) : Prop :=
  ∀ᶠ K : ℝ in atTop, ∀ a > 0, ∀ i : Fin D.size,
    ∃ r : ℕ, oneDatePrefilterDensity D ξ i * K ^ 3 ≤ (r : ℝ) ∧
      ∃ mode : Fin 2 × Fin r → x.H.E,
        Orthonormal ℂ mode ∧
        (∀ j, x.θ.boundary.symmetry.mate (mode (0, j)) = mode (1, j)) ∧
        ∀ j, Supported x (mode j) (fun n k _ =>
          n = 1 ∧ ∀ l, frequency c (k l) ∈ Ioo (D.lo i * K / a) (D.hi i * K / a))

/-- The literal modes left after truncating both conjugate banks to the
same rounded dimension in each bin. -/
structure OneDatePrefilterModes {c : Constants} (x : Realized c)
    (D : OneDateFillingBinDesign C z g lower upper entropy) (ξ K a : ℝ) where
  mode : OneDatePrefilterLabel D ξ K → x.H.E
  orthonormal : Orthonormal ℂ mode
  mate : ∀ i (j : Fin (oneDatePrefilterModeCount D ξ K i)),
    x.θ.boundary.symmetry.mate (mode ⟨(i, 0), j⟩) = mode ⟨(i, 1), j⟩
  band : ∀ j, Supported x (mode j) (fun n k _ =>
    n = 1 ∧ ∀ l, frequency c (k l) ∈ Ioo (D.lo j.1.1 * K / a) (D.hi j.1.1 * K / a))

/-- Truncate both banks by a common index inclusion while preserving the
installed form of every retained column. -/
theorem oneDate_prefilter_modes_at {c : Constants} {x : Realized c}
    {D : OneDateFillingBinDesign C z g lower upper entropy} {ξ K a : ℝ}
    (hKpos : 0 < K) (ha : 0 < a) (r : Fin D.size → ℕ)
    (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ r i)
    (u : ∀ i, Fin 2 × Fin (r i) → x.H.E) (hU : ∀ i, Orthonormal ℂ (u i))
    (hMate : ∀ i j, x.θ.boundary.symmetry.mate (u i (0, j)) = u i (1, j))
    (hBand : ∀ i j, Supported x (u i j) (fun n k _ =>
      n = 1 ∧ ∀ l, frequency c (k l) ∈ Ioo (D.lo i * K / a) (D.hi i * K / a))) :
    ∃ M : OneDatePrefilterModes x D ξ K a,
      ∀ i s (j : Fin (oneDatePrefilterModeCount D ξ K i)),
        M.mode ⟨(i,s),j⟩ = u i (s,Fin.castLE (hFloor i) j) := by
  let mode (j : OneDatePrefilterLabel D ξ K) : x.H.E :=
    u j.1.1 (j.1.2, Fin.castLE (hFloor j.1.1) j.2)
  have hBand' (j : OneDatePrefilterLabel D ξ K) :
      Supported x (mode j) (fun n k _ =>
        n = 1 ∧ ∀ l, frequency c (k l) ∈ Ioo (D.lo j.1.1 * K / a) (D.hi j.1.1 * K / a)) :=
    hBand j.1.1 _
  refine ⟨⟨mode, ⟨fun j => (hU j.1.1).1 _, ?_⟩, fun i j => hMate i _, hBand'⟩, fun _ _ _ => rfl⟩
  rintro ⟨⟨i, s⟩, j⟩ ⟨⟨i', s'⟩, j'⟩ hne
  by_cases hi : i = i'
  · subst i'
    apply (hU i).2
    intro he
    have hs : s = s' := congrArg Prod.fst he
    subst s'
    have hj : j = j' := Fin.castLE_injective (hFloor i) (congrArg Prod.snd he)
    subst j'
    exact hne rfl
  · apply QG.Scalar.Fields.inner_eq_zero_of_wave_disjoint
    intro n
    filter_upwards [hBand' ⟨(i, s), j⟩ n, hBand' ⟨(i', s'), j'⟩ n] with k hk hk'
    intro σ hσ
    by_contra hσ'
    have h := hk σ hσ
    let leg : Fin n := ⟨0, by rw [h.1]; decide⟩
    have hf := h.2 leg
    have hf' := (hk' σ hσ').2 leg
    have hOrder {i₁ i₂ : Fin D.size} (hij : i₁ < i₂) :
        D.hi i₁ * K / a ≤ D.lo i₂ * K / a :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (D.ordered i₁ i₂ hij) hKpos.le) ha.le
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact (hf.2.trans_le (hOrder hlt)).not_ge hf'.1.le
    · exact (hf'.2.trans_le (hOrder hgt)).not_ge hf.1.le

/-- The same truncation is available eventually from the paired supplier. -/
theorem oneDate_prefilter_modes_of_paired {c : Constants} {x : Realized c}
    {D : OneDateFillingBinDesign C z g lower upper entropy} {ξ : ℝ}
    (hSupply : OneDatePairedBinSupplier x D ξ) :
    ∀ᶠ K : ℝ in atTop, ∀ a > 0, Nonempty (OneDatePrefilterModes x D ξ K a) := by
  filter_upwards [hSupply, eventually_gt_atTop (0 : ℝ)] with K hK hKpos
  intro a ha
  choose r hr u hU hMate hBand using hK a ha
  obtain ⟨M, _⟩ := oneDate_prefilter_modes_at hKpos ha r (fun i => Nat.floor_le_of_le (hr i))
    u hU hMate hBand
  exact ⟨M⟩

/-- The unmarked scale for the ordinary prefilling energy at price `a`. -/
def oneDatePrefilterScale {radius : Radius} (p : Body.Calibration radius) (a : ℝ) : ℝ :=
  (a / p.κ) ^ (2 / 3 : ℝ)

theorem oneDate_prefilterScale_atTop {radius : Radius} (p : Body.Calibration radius) :
    Tendsto (oneDatePrefilterScale p) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
    (tendsto_id.atTop_div_const p.price.1)

/-- Cubic phase volume gives the quadratic count scale, while quartic
kinetic energy gives the original soft charge. -/
theorem oneDate_prefilterScale_normalization {radius : Radius} (p : Body.Calibration radius)
    {a : ℝ} (ha : 0 < a) :
    (oneDatePrefilterScale p a) ^ 3 = (a / p.κ) ^ 2 ∧
    (oneDatePrefilterScale p a) ^ 4 = (a / p.κ) ^ (8 / 3 : ℝ) ∧
    Body.charge p false ((oneDatePrefilterScale p a) ^ 4) = a := by
  have hbase : 0 ≤ a / p.κ := div_nonneg ha.le p.price.1.le
  have h3 : (oneDatePrefilterScale p a) ^ 3 = (a / p.κ) ^ 2 := by
    rw [oneDatePrefilterScale, ← Real.rpow_mul_natCast hbase,
      show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have h4 : (oneDatePrefilterScale p a) ^ 4 = (a / p.κ) ^ (8 / 3 : ℝ) := by
    rw [oneDatePrefilterScale, ← Real.rpow_mul_natCast hbase]
    norm_num
  refine ⟨h3, h4, ?_⟩
  simp only [Body.charge, Body.kappa, Bool.false_eq_true, ↓reduceIte, mul_one, h4]
  rw [← Real.rpow_mul hbase, show (8 / 3 : ℝ) * (3 / 8 : ℝ) = 1 by norm_num, Real.rpow_one]
  field_simp [p.price.1.ne']

theorem oneDate_prefilter_bose_normalization {b : ℝ} (hb : 0 < b) :
    2 * (b ^ 3 / Real.pi) * ((Body.boseScale b)⁻¹ ^ 4 * (Real.pi ^ 4 / 15)) = 1 := by
  have hβ : 0 < Body.boseScale b := by unfold Body.boseScale; positivity
  have he : Body.boseScale b ^ 4 = 2 * (b ^ 3 / Real.pi) * (Real.pi ^ 4 / 15) := by
    rw [boseScale_fourth hb.le]
    unfold ballVolume
    field_simp [Real.pi_ne_zero]
    ring
  calc
    _ = (2 * (b ^ 3 / Real.pi) * (Real.pi ^ 4 / 15)) * (Body.boseScale b ^ 4)⁻¹ := by
      rw [inv_pow]
      ring
    _ = 1 := by rw [← he, mul_inv_cancel₀ (pow_ne_zero 4 hβ.ne')]

/-- Fixed positive scaled bins eventually lie in the canonical filling
band, since the one-particle scale `K / a` has exponent `-1/3`. -/
theorem oneDate_prefilter_bands_in_filling {radius : Radius} (p : Body.Calibration radius)
    (D : OneDateFillingBinDesign C z g lower upper entropy) :
    ∀ᶠ a : ℝ in atTop, ∀ i, Ioo (D.lo i * oneDatePrefilterScale p a / a)
      (D.hi i * oneDatePrefilterScale p a / a) ⊆ Body.filling a := by
  let s := p.κ ^ (2 / 3 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos p.price.1 _
  have hHi (i : Fin D.size) : 0 < D.hi i :=
    ((D.lo_pos i).trans (D.tag_inside i).1).trans (D.tag_inside i).2
  have hL (i : Fin D.size) : ∀ᶠ a : ℝ in atTop, a ^ (-(1 / 15) : ℝ) < D.lo i / s :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 15)).eventually_lt_const
      (div_pos (D.lo_pos i) hs)
  have hU (i : Fin D.size) : ∀ᶠ a : ℝ in atTop, a ^ (-(1 / 12) : ℝ) < s / D.hi i :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually_lt_const (div_pos hs (hHi i))
  filter_upwards [eventually_all.mpr hL, eventually_all.mpr hU,
    eventually_gt_atTop (0 : ℝ)] with a hla hua ha
  have hScale : oneDatePrefilterScale p a / a = a ^ (-(1 / 3) : ℝ) / s := by
    calc
      _ = (a ^ (2 / 3 : ℝ) / s) / a := by
        rw [oneDatePrefilterScale, Real.div_rpow ha.le p.price.1.le]
      _ = (a ^ (2 / 3 : ℝ) * a ^ (-1 : ℝ)) / s := by
        rw [Real.rpow_neg_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add ha]
        norm_num
  have hLo : a ^ (-(2 / 5) : ℝ) = a ^ (-(1 / 15) : ℝ) * a ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  have hUp : a ^ (-(1 / 3) : ℝ) = a ^ (-(1 / 12) : ℝ) * a ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  intro i f hf
  have hLo' : a ^ (-(2 / 5) : ℝ) ≤ D.lo i * oneDatePrefilterScale p a / a := by
    calc
      _ = a ^ (-(1 / 15) : ℝ) * a ^ (-(1 / 3) : ℝ) := hLo
      _ ≤ (D.lo i / s) * a ^ (-(1 / 3) : ℝ) := mul_le_mul_of_nonneg_right (hla i).le (by positivity)
      _ = _ := by rw [mul_div_assoc, hScale]; ring
  have hUp' : D.hi i * oneDatePrefilterScale p a / a ≤ a ^ (-(1 / 4) : ℝ) := by
    have hRatio : D.hi i * a ^ (-(1 / 12) : ℝ) / s ≤ 1 := by
      rw [div_le_iff₀ hs, one_mul, mul_comm]
      exact ((lt_div_iff₀ (hHi i)).mp (hua i)).le
    calc
      _ = (D.hi i * a ^ (-(1 / 12) : ℝ) / s) * a ^ (-(1 / 4) : ℝ) := by
        rw [mul_div_assoc, hScale, hUp]
        ring
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hRatio (Real.rpow_nonneg ha.le (-(1 / 4) : ℝ))
  simpa only [Body.filling, mem_Icc, neg_div] using
    And.intro (hLo'.trans hf.1.le) (hf.2.le.trans hUp')

/-- The rounded paired modes, count, and kinetic endpoint guards at the
canonical filling scale. The guards refer to every accumulated shell
with the prescribed per-sign populations. -/
structure OneDatePrefilterData {c : Constants} (x : Realized c)
    {radius : Radius} (p : Body.Calibration radius)
    (D : OneDateFillingBinDesign C z g lower 1 entropy) (ξ a : ℝ) where
  large : 1 < a
  modes : OneDatePrefilterModes x D ξ (oneDatePrefilterScale p a) a
  count_pos : 0 < (oneDatePrefilterOccupations D ξ (oneDatePrefilterScale p a)).card
  count : (entropy / p.κ ^ 2) * a ^ 2 ≤
    Real.log ((oneDatePrefilterOccupations D ξ (oneDatePrefilterScale p a)).card : ℝ)
  lower_endpoint : lower * (oneDatePrefilterScale p a) ^ 3 ≤
    ∑ i, 2 * D.lo i * (oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p a) i : ℝ)
  upper_endpoint : (∑ i, 2 * D.hi i *
    (oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p a) i : ℝ)) ≤
      (oneDatePrefilterScale p a) ^ 3
  filling_band : ∀ i, Ioo (D.lo i * oneDatePrefilterScale p a / a)
    (D.hi i * oneDatePrefilterScale p a / a) ⊆ Body.filling a

private theorem sum_prefilter_bin_weights
    {D : OneDateFillingBinDesign C z g lower upper entropy} {ξ K a : ℝ} {n : ℕ}
    (bin : Fin n → Fin D.size × Fin 2)
    (hNumber : ∀ j, (Finset.univ.filter (fun l => bin l = j)).card =
      oneDatePrefilterPopulation D ξ K j.1) (e : Fin D.size → ℝ) :
    (∑ l, e (bin l).1 * K / a) =
      (K / a) * ∑ i, 2 * e i * (oneDatePrefilterPopulation D ξ K i : ℝ) := by
  have hOne (j : Fin D.size × Fin 2) :
      ∑ l ∈ Finset.univ with bin l = j, e (bin l).1 =
        e j.1 * (oneDatePrefilterPopulation D ξ K j.1 : ℝ) := by
    calc
      _ = ∑ _l ∈ Finset.univ with bin _l = j, e j.1 := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [(Finset.mem_filter.mp hl).2]
      _ = _ := by rw [Finset.sum_const, hNumber, nsmul_eq_mul, mul_comm]
  calc
    _ = ∑ l, (K / a) * e (bin l).1 := by
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = (K / a) * (∑ l, e (bin l).1) := by rw [Finset.mul_sum]
    _ = (K / a) * ∑ j, ∑ l ∈ Finset.univ with bin l = j, e (bin l).1 := by
      rw [Finset.sum_fiberwise]
    _ = _ := by
      simp only [hOne, Fintype.sum_prod_type, Fin.sum_univ_two]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The kinetic energy of any shell with the prescribed positive and
negative populations lies between the two calibrated endpoints. -/
theorem OneDatePrefilterData.shell_energy {c : Constants} {x : Realized c} {radius : Radius}
    {p : Body.Calibration radius} {D : OneDateFillingBinDesign C z g lower 1 entropy} {ξ a : ℝ}
    (F : OneDatePrefilterData x p D ξ a) {n : ℕ} (k : Shell n)
    (bin : Fin n → Fin D.size × Fin 2)
    (hNumber : ∀ j, (Finset.univ.filter (fun l => bin l = j)).card =
      oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p a) j.1)
    (hBand : ∀ l, frequency c (k l) ∈ Ioo (D.lo (bin l).1 * oneDatePrefilterScale p a / a)
      (D.hi (bin l).1 * oneDatePrefilterScale p a / a)) :
    Body.energy c k ∈ Icc (lower * (oneDatePrefilterScale p a) ^ 4 / a)
      ((oneDatePrefilterScale p a) ^ 4 / a) := by
  let K := oneDatePrefilterScale p a
  have ha : 0 < a := zero_lt_one.trans F.large
  have hK : 0 ≤ K := Real.rpow_nonneg (div_nonneg ha.le p.price.1.le) _
  have hL := mul_le_mul_of_nonneg_left F.lower_endpoint (div_nonneg hK ha.le)
  have hU := mul_le_mul_of_nonneg_left F.upper_endpoint (div_nonneg hK ha.le)
  refine ⟨?_, ?_⟩
  · calc
      lower * K ^ 4 / a = K / a * (lower * K ^ 3) := by ring
      _ ≤ _ := hL
      _ = ∑ l, D.lo (bin l).1 * K / a := (sum_prefilter_bin_weights bin hNumber D.lo).symm
      _ ≤ Body.energy c k := Finset.sum_le_sum fun l _ => (hBand l).1.le
  · calc
      Body.energy c k ≤ ∑ l, D.hi (bin l).1 * K / a := Finset.sum_le_sum fun l _ => (hBand l).2.le
      _ = _ := sum_prefilter_bin_weights bin hNumber D.hi
      _ ≤ K / a * K ^ 3 := hU
      _ = K ^ 4 / a := by ring

/-- On such a shell the original soft price uses only the filling band
and has the calibrated price interval. -/
theorem OneDatePrefilterData.shell_price {c : Constants} {x : Realized c} {radius : Radius}
    {p : Body.Calibration radius} {D : OneDateFillingBinDesign C z g lower 1 entropy} {ξ a : ℝ}
    (F : OneDatePrefilterData x p D ξ a) (hLower : 0 ≤ lower)
    {n : ℕ} (k : Shell n) (bin : Fin n → Fin D.size × Fin 2)
    (hNumber : ∀ j, (Finset.univ.filter (fun l => bin l = j)).card =
      oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p a) j.1)
    (hBand : ∀ l, frequency c (k l) ∈ Ioo (D.lo (bin l).1 * oneDatePrefilterScale p a / a)
      (D.hi (bin l).1 * oneDatePrefilterScale p a / a)) :
    Body.price p c a false k ∈ Icc (lower ^ (3 / 8 : ℝ) * a) a := by
  let K := oneDatePrefilterScale p a
  have ha : 0 < a := zero_lt_one.trans F.large
  have hFill (l : Fin n) : frequency c (k l) ∈ Body.filling a := F.filling_band (bin l).1 (hBand l)
  have hNoLow (l : Fin n) : frequency c (k l) ∉ Body.low a := by
    intro hlo
    have hSep : a ^ (-3 / 4 : ℝ) < a ^ (-2 / 5 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt F.large (by norm_num)
    exact hSep.not_ge (hlo.2.trans' (hFill l).1)
  have hp : Body.price p c a false k = Body.charge p false (a * Body.energy c k) := by
    simp only [Body.price, Bool.false_eq_true, ↓reduceIte, Body.bandSum, ite_eq_right (hNoLow _),
      Finset.sum_const_zero, zero_add, ite_eq_left (hFill _), Body.energy]
  have hEnergy := F.shell_energy k bin hNumber hBand
  have hL : lower * K ^ 4 ≤ a * Body.energy c k := by
    simpa only [mul_comm (Body.energy c k) a] using (div_le_iff₀ ha).mp hEnergy.1
  have hU : a * Body.energy c k ≤ K ^ 4 := by
    simpa only [mul_comm (Body.energy c k) a] using (le_div_iff₀ ha).mp hEnergy.2
  have hCharge := (oneDate_prefilterScale_normalization p ha).2.2
  have hMono : MonotoneOn (Body.charge p false) (Ici (0 : ℝ)) := by
    intro u hu v _ huv
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv (by norm_num)) (by
      simpa only [Body.kappa, Bool.false_eq_true, ↓reduceIte, mul_one] using p.price.1.le)
  have hL0 : 0 ≤ lower * K ^ 4 := mul_nonneg hLower (by positivity)
  have hU0 : 0 ≤ K ^ 4 := by positivity
  rw [hp]
  constructor
  · calc
      lower ^ (3 / 8 : ℝ) * a = Body.charge p false (lower * K ^ 4) := by
        rw [← hCharge]
        unfold Body.charge
        rw [Real.mul_rpow hLower hU0]
        ring
      _ ≤ _ := hMono hL0 (hL0.trans hL) hL
  · exact (hMono (hL0.trans hL) hU0 hU).trans_eq hCharge

/-- Use the canonical Bose temperature to obtain one fixed cold design
and one fixed positive phase-volume loss. At the soft price scale the
actual grouped cardinality meets the quadratic prefilling estimate. -/
theorem oneDate_equator_prefilter_count {c : Constants} (x : Realized c) {radius : Radius}
    (p : Body.Calibration radius) {b lower η ε : ℝ} (hb : 0 < b)
    (hlo : lower < 1) (hη : 0 < η) (hε : 0 < ε)
    (hSupply : ∀ β, Body.boseScale b < β → β < Body.boseScale b + ε →
      ∀ (D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - η * p.κ ^ 2)), ∀ ξ ∈ Ioo (0 : ℝ) 1,
        OneDatePairedBinSupplier x D ξ) :
    ∃ β, Body.boseScale b < β ∧ β < Body.boseScale b + ε ∧
      ∃ D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - η * p.κ ^ 2),
        ∃ ξ ∈ Ioo (0 : ℝ) 1, ∀ᶠ a : ℝ in atTop, Nonempty (OneDatePrefilterData x p D ξ a) := by
  have hC : 0 < b ^ 3 / Real.pi := by positivity
  have hβ₀ : 0 < Body.boseScale b := by unfold Body.boseScale; positivity
  have hEnt : 4 * Body.boseScale b / 3 - η * p.κ ^ 2 < 4 * Body.boseScale b / 3 :=
    sub_lt_self _ (mul_pos hη (sq_pos_of_pos p.price.1))
  obtain ⟨β, hCold, hNear, ⟨D⟩⟩ := oneDate_fillingBins_colder hC hβ₀ hε
    (oneDate_prefilter_bose_normalization hb) hlo hEnt
  have hz (i : Fin D.size) : 0 ≤ oneDateBosePopulation β (D.tag i) := by
    have hExp := Real.one_lt_exp_iff.mpr
      (mul_pos (hβ₀.trans hCold) ((D.lo_pos i).trans (D.tag_inside i).1))
    exact div_nonneg zero_le_one (sub_nonneg.mpr hExp.le)
  obtain ⟨ξ, hξ, hL, hU, hE⟩ := oneDate_prefilter_choose_slack D hC hz
  refine ⟨β, hCold, hNear, D, ξ, hξ, ?_⟩
  have hCount := (oneDate_prefilterScale_atTop p).eventually
    (oneDate_prefilter_count_and_endpoints D hC hξ.2 hz hL hU hE)
  have hModes := (oneDate_prefilterScale_atTop p).eventually
    (oneDate_prefilter_modes_of_paired (hSupply β hCold hNear D ξ hξ))
  filter_upwards [hCount, hModes, eventually_gt_atTop (1 : ℝ),
    oneDate_prefilter_bands_in_filling p D] with a hc hm ha hband
  have hapos : 0 < a := zero_lt_one.trans ha
  obtain ⟨modes⟩ := hm a hapos
  refine ⟨⟨ha, modes, oneDate_prefilter_occupations_card_pos D ξ _, ?_,
    hc.2.1, by simpa only [one_mul] using hc.2.2, hband⟩⟩
  calc
    _ = (4 * Body.boseScale b / 3 - η * p.κ ^ 2) * (oneDatePrefilterScale p a) ^ 3 := by
      rw [(oneDate_prefilterScale_normalization p hapos).1, div_pow]
      ring
    _ ≤ _ := hc.1

/-- The prefilling coefficient in the quadratic normalization used by the
native one-date lower bound. -/
theorem OneDatePrefilterData.calibrated_count {c : Constants} {x : Realized c} {radius : Radius}
    {p : Body.Calibration radius} {b lower η ξ a : ℝ} {z g : ℝ → ℝ}
    {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower 1
      (4 * Body.boseScale b / 3 - η * p.κ ^ 2)}
    (F : OneDatePrefilterData x p D ξ a) :
    (4 * Body.boseScale b / (3 * p.κ ^ 2) - η) * a ^ 2 ≤
      Real.log ((oneDatePrefilterOccupations D ξ (oneDatePrefilterScale p a)).card : ℝ) := by
  convert F.count using 1
  field_simp [p.price.1.ne']

end QG.Scalar.Laboratory
