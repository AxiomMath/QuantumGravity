import QG.Canonical.BlackHoles.BindingRanges

/-! Pointwise separation of the canonical section waves at comparable
fourth-power scales, using the marker slot of a nonzero permutation term. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale rowSpan)

namespace QG.Scalar.Binding.MarkerRows

private theorem scale_rpow (m : ℕ) (s : ℝ) :
    (scale m) ^ s = (m : ℝ) ^ (4 * s) := by
  rw [scale, ← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg m)]
  norm_num

/-- The actual bump support in the frequency coordinate multiplied by the
cube of the integer fourth root. -/
theorem marker_nonzero_iff {m : ℕ} (hm : 0 < m) (copy : Bool) (h : ℝ) :
    Body.marker (scale m) copy h ≠ 0 ↔
      |(m : ℝ) ^ 3 * h - m - (if copy then 1 / 2 else 0)| < 1 / 20 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos : (scale m) ^ (3 / 4 : ℝ) = (m : ℝ) ^ 3 := by
    rw [scale_rpow, show 4 * (3 / 4 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hhalf : (scale m) ^ (-1 / 2 : ℝ) = ((m : ℝ) ^ 2)⁻¹ := by
    rw [scale_rpow, show 4 * (-1 / 2 : ℝ) = -(↑(2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hm'.le, Real.rpow_natCast]
  have hshift : (scale m) ^ (-3 / 4 : ℝ) = ((m : ℝ) ^ 3)⁻¹ := by
    rw [scale_rpow, show 4 * (-3 / 4 : ℝ) = -(↑(3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hm'.le, Real.rpow_natCast]
  have harg : 20 * (scale m) ^ (3 / 4 : ℝ) *
      (h - (scale m) ^ (-1 / 2 : ℝ) - if copy then (scale m) ^ (-3 / 4 : ℝ) / 2 else 0) =
      20 * ((m : ℝ) ^ 3 * h - m - if copy then 1 / 2 else 0) := by
    rw [hpos, hhalf, hshift]
    cases copy <;> simp <;> field_simp [hm'.ne']
  rw [Body.marker, baseBump, harg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  by_cases hband : 20 * |(m : ℝ) ^ 3 * h - m - (if copy then 1 / 2 else 0)| < 1
  · rw [ite_eq_left hband]
    exact ⟨fun _ => by linarith, fun _ => Real.exp_ne_zero _⟩
  · rw [ite_eq_right hband]
    exact ⟨fun hn => (hn rfl).elim, fun hp => (hband (by linarith)).elim⟩

private theorem marker_bounds {m : ℕ} (hm : 0 < m) {copy : Bool} {h : ℝ}
    (hmarker : Body.marker (scale m) copy h ≠ 0) :
    (m : ℝ) - 1 / 20 < (m : ℝ) ^ 3 * h ∧ (m : ℝ) ^ 3 * h < (m : ℝ) + 11 / 20 := by
  have hb := abs_lt.mp ((marker_nonzero_iff hm copy h).mp hmarker)
  cases copy <;> simp at hb <;> constructor <;> linarith [hb.1, hb.2]

private theorem ordered_markers_apart {m k : ℕ} (hm : 0 < m) (hmk : m < k) (hk : k ≤ 2 * m)
    {b₁ b₂ : Bool} {h : ℝ} (h₁ : Body.marker (scale m) b₁ h ≠ 0)
    (h₂ : Body.marker (scale k) b₂ h ≠ 0) : False := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (hm.trans hmk)
  have hstep : (m : ℝ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hmk)
  have hratio : (k : ℝ) ≤ 2 * m := by exact_mod_cast hk
  have hcube : (k : ℝ) ^ 3 ≤ (2 * m : ℝ) ^ 3 := pow_le_pow_left₀ hk'.le hratio _
  have hgap : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) * k * (k - m) * (k + m) := by
    calc
      2 * (m : ℝ) ^ 3 = (m : ℝ) * m * 1 * (m + m) := by ring
      _ ≤ _ := by
        have hsub : (1 : ℝ) ≤ k - m := by linarith
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) ≤ k) hm'.le)
          hsub zero_le_one (mul_nonneg hm'.le hk'.le)
        exact mul_le_mul hmul (by linarith) (by positivity)
          (mul_nonneg (mul_nonneg hm'.le hk'.le) (zero_le_one.trans hsub))
  have hlow := mul_lt_mul_of_pos_right (marker_bounds hm h₁).1 (pow_pos hk' 3)
  have hhigh := mul_lt_mul_of_pos_right (marker_bounds (hm.trans hmk) h₂).2 (pow_pos hm' 3)
  nlinarith only [hcube, hgap, hlow, hhigh, pow_pos hm' 3]

/-- Distinct copy and scale labels give disjoint marker windows at comparable roots. -/
theorem marker_apart {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hmk : m ≤ 2 * k) (hkm : k ≤ 2 * m)
    {b₁ b₂ : Bool} (hdiff : (m, b₁) ≠ (k, b₂)) {h : ℝ}
    (h₁ : Body.marker (scale m) b₁ h ≠ 0) (h₂ : Body.marker (scale k) b₂ h ≠ 0) : False := by
  rcases lt_trichotomy m k with hlt | rfl | hgt
  · exact ordered_markers_apart hm hlt hkm h₁ h₂
  · have hr₁ := abs_lt.mp ((marker_nonzero_iff hm b₁ h).mp h₁)
    have hr₂ := abs_lt.mp ((marker_nonzero_iff hm b₂ h).mp h₂)
    cases b₁ <;> cases b₂ <;> simp_all <;> linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
  · exact ordered_markers_apart hk hgt hmk h₂ h₁

/-- A window containing every allowed residual frequency in either copy. -/
def residualFrequencies (a : ℝ) : Set ℝ :=
  Body.low a ∪ (Body.filling a ∪ (Body.hardBand a ∪ {h | Body.secondMarker a h}))

private theorem marker_rescaled_bounds {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hmk : m ≤ 2 * k) (hkm : k ≤ 2 * m) {b : Bool} {h : ℝ}
    (hmarker : Body.marker (scale m) b h ≠ 0) :
    1 / 8 < (k : ℝ) ^ 2 * h ∧ (k : ℝ) ^ 2 * h < 8 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmpos : (0 : ℝ) < m := zero_lt_one.trans_le hm'
  have hmk' : (m : ℝ) ≤ 2 * k := by exact_mod_cast hmk
  have hkm' : (k : ℝ) ≤ 2 * m := by exact_mod_cast hkm
  have hm₁ : 1 / 2 < (m : ℝ) ^ 2 * h := by
    apply (mul_lt_mul_iff_of_pos_left hmpos).mp
    nlinarith only [(marker_bounds (zero_lt_one.trans_le hm) hmarker).1, hm']
  have hm₂ : (m : ℝ) ^ 2 * h < 2 := by
    apply (mul_lt_mul_iff_of_pos_left hmpos).mp
    nlinarith only [(marker_bounds (zero_lt_one.trans_le hm) hmarker).2, hm']
  have hp : 0 < h := pos_of_mul_pos_right (by linarith only [hm₁]) (sq_nonneg (m : ℝ))
  have hsq₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmpos.le hmk' 2) hp.le
  have hsq₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hk') hkm' 2) hp.le
  exact ⟨by nlinarith only [hm₁, hsq₁], by nlinarith only [hm₂, hsq₂]⟩

private theorem rescale_window_power {k : ℕ} (hk : (0 : ℝ) < k) (s : ℝ) :
    (k : ℝ) ^ 2 * (scale k) ^ s = (k : ℝ) ^ (2 + 4 * s) := by
  rw [scale_rpow, ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add hk]
  norm_num

private theorem filling_power_lower {k : ℕ} (hk : 1024 ≤ k) : 16 ≤ (k : ℝ) ^ (2 / 5 : ℝ) := by
  calc
    (16 : ℝ) = ((2 : ℝ) ^ (10 : ℕ)) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num),
        show (↑(10 : ℕ) : ℝ) * (2 / 5 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) (by norm_num)

/-- At large comparable roots, the marker frequency is outside all four
canonical residual windows of the other row. -/
theorem marker_not_residual {m k : ℕ} (hm : 1024 ≤ m) (hk : 1024 ≤ k)
    (hmk : m ≤ 2 * k) (hkm : k ≤ 2 * m) {b : Bool} {h : ℝ}
    (hmarker : Body.marker (scale m) b h ≠ 0) : h ∉ residualFrequencies (scale k) := by
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hsquare : 0 < (k : ℝ) ^ 2 := pow_pos hkpos 2
  obtain ⟨hlo, hhi⟩ := marker_rescaled_bounds (by omega) (by omega) hmk hkm hmarker
  have hpow := filling_power_lower hk
  intro hres
  rcases hres with hl | hf | hh | hs
  · have hl' := mul_le_mul_of_nonneg_left hl.2 hsquare.le
    rw [rescale_window_power hkpos, show (2 + 4 * (-3 / 4) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, ← one_div] at hl'
    have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16)
      (by linarith : (16 : ℝ) ≤ k)
    linarith only [hl', hlo, hinv]
  · have hf' := mul_le_mul_of_nonneg_left hf.1 hsquare.le
    rw [rescale_window_power hkpos, show (2 + 4 * (-2 / 5) : ℝ) = 2 / 5 by norm_num] at hf'
    linarith only [hf', hhi, hpow]
  · have hh' := mul_lt_mul_of_pos_left hh.1 hsquare
    have hk6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) (by linarith : (16 : ℝ) ≤ k) 6
    change (k : ℝ) ^ 2 * ((k : ℝ) ^ 4 / 25) < (k : ℝ) ^ 2 * h at hh'
    nlinarith only [hh', hhi, hk6]
  · have hu : h ≤ (31 / 30) * (scale k) ^ (-3 / 5 : ℝ) := by
      change Body.secondMarker (scale k) h at hs
      have hb := (abs_le.mp hs).2
      linarith only [hb]
    have hs' : (k : ℝ) ^ 2 * h ≤ (31 / 30) * ((k : ℝ) ^ 2 * (scale k) ^ (-3 / 5 : ℝ)) :=
      (mul_le_mul_of_nonneg_left hu hsquare.le).trans_eq (by ring)
    rw [rescale_window_power hkpos, show (2 + 4 * (-3 / 5) : ℝ) = -(2 / 5) by norm_num,
      Real.rpow_neg hkpos.le, ← one_div] at hs'
    have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hpow
    linarith only [hs', hlo, hinv]

section SectionWave

variable {c : Constants} {x : Realized c} {radius : Radius} (p : Body.Calibration radius)

/-- A nonzero section amplitude has a nonzero permutation term with the
actual marker slots, residual row, and price set. -/
theorem sectionWave_witness {n : ℕ} {a : ℝ} {copy hard : Bool} {U : Set ℝ}
    {g : Space3 → Sector n} {w : Shell (n + 3)} {σ : Spins (n + 3)}
    (h : Body.sectionWave p x a copy hard U g w σ ≠ 0) :
    ∃ τ : Equiv.Perm (Fin (n + 3)),
      let y (i : Fin 3) := τ (Fin.natAdd n i)
      let z (i : Fin n) := τ (Fin.castAdd 3 i)
      let q := c.length • ∑ i, w (y i)
      (∀ i, σ (y i) = sc ∧ Body.marker a copy (frequency c (w (y i))) ≠ 0) ∧
        Body.row p c a copy hard q (w ∘ z) (σ ∘ z) ∧ Body.price p c a hard (w ∘ z) ∈ U := by
  unfold Body.sectionWave at h
  obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  let y (i : Fin 3) := τ (Fin.natAdd n i)
  let z (i : Fin n) := τ (Fin.castAdd 3 i)
  let q := c.length • ∑ i, w (y i)
  let allowed := (∀ i, σ (y i) = sc) ∧ Body.row p c a copy hard q (w ∘ z) (σ ∘ z) ∧
    Body.price p c a hard (w ∘ z) ∈ U
  change (if allowed then (∏ i, Body.marker a copy (frequency c (w (y i)))) *
    g q (w ∘ z) (σ ∘ z) else (0 : ℂ)) ≠ 0 at hτ
  have ha : allowed := by
    by_contra hn
    exact hτ (ite_eq_right hn)
  rw [ite_eq_left ha] at hτ
  have hmarker (i : Fin 3) : Body.marker a copy (frequency c (w (y i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hτ)) i
      (Finset.mem_univ i)
  exact ⟨τ, fun i => ⟨ha.1 i, hmarker i⟩, ha.2.1, ha.2.2⟩

/-- A nonzero section has a marker leg, and every leg of its witnessed
permutation term belongs to the marker or a canonical residual window. -/
theorem sectionWave_support {n : ℕ} {a : ℝ} {copy hard : Bool} {U : Set ℝ}
    {g : Space3 → Sector n} {w : Shell (n + 3)} {σ : Spins (n + 3)}
    (h : Body.sectionWave p x a copy hard U g w σ ≠ 0) :
    (∃ i, Body.marker a copy (frequency c (w i)) ≠ 0) ∧
      ∀ i, Body.marker a copy (frequency c (w i)) ≠ 0 ∨ frequency c (w i) ∈ residualFrequencies a := by
  obtain ⟨τ, hmarker, hrow, _⟩ := sectionWave_witness p h
  have hresidual := hrow.2.2.2.2.1
  refine ⟨⟨τ (Fin.natAdd n 0), (hmarker 0).2⟩, fun i => ?_⟩
  have hall : ∀ j : Fin (n + 3), Body.marker a copy (frequency c (w (τ j))) ≠ 0 ∨
      frequency c (w (τ j)) ∈ residualFrequencies a := by
    refine Fin.addCases (fun j => Or.inr ?_) (fun j => Or.inl (hmarker j).2)
    rcases hresidual j with hl | hf | ⟨_, hh | ⟨_, hs⟩⟩
    · exact Or.inl hl
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr (Or.inl hh))
    · exact Or.inr (Or.inr (Or.inr hs))
  simpa only [Equiv.apply_symm_apply] using hall (τ.symm i)

/-- The two actual section amplitudes cannot both be nonzero at one
momentum and spin label. The floor and comparability are in fourth roots. -/
theorem sectionWave_apart {m k : ℕ} (hm : 1024 ≤ m) (hk : 1024 ≤ k)
    (hmk : m ≤ 2 * k) (hkm : k ≤ 2 * m) {b₁ b₂ : Bool} (hdiff : (m, b₁) ≠ (k, b₂))
    {n : ℕ} {hard₁ hard₂ : Bool} {U₁ U₂ : Set ℝ}
    {g₁ g₂ : Space3 → Sector n} {w : Shell (n + 3)} {σ : Spins (n + 3)}
    (h₁ : Body.sectionWave p x (scale m) b₁ hard₁ U₁ g₁ w σ ≠ 0)
    (h₂ : Body.sectionWave p x (scale k) b₂ hard₂ U₂ g₂ w σ ≠ 0) : False := by
  obtain ⟨⟨i, hi⟩, _⟩ := sectionWave_support p h₁
  rcases (sectionWave_support p h₂).2 i with hmarker | hresidual
  · exact marker_apart (by omega) (by omega) hmk hkm hdiff hi hmarker
  · exact marker_not_residual hm hk hmk hkm hi hresidual

private def rowGenerators (x : Realized c) (m : ℕ) (copy : Bool) (U : Set ℝ) :
    Set x.H.E :=
  {v | ∃ (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
    (∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
    x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) copy hard U g}

/-- Pointwise separation of all sections of two scale and copy labels. -/
def SectionWavesApart (x : Realized c) (m k : ℕ) (b₁ b₂ : Bool) : Prop :=
  ∀ {n : ℕ} {hard₁ hard₂ : Bool} {U₁ U₂ : Set ℝ}
    {g₁ g₂ : Space3 → Sector n} {w : Shell (n + 3)} {σ : Spins (n + 3)},
    Body.sectionWave p x (scale m) b₁ hard₁ U₁ g₁ w σ ≠ 0 →
    Body.sectionWave p x (scale k) b₂ hard₂ U₂ g₂ w σ ≠ 0 → False

private theorem generators_orthogonal {m k : ℕ} {b₁ b₂ : Bool}
    (apart : SectionWavesApart p x m k b₁ b₂)
    {U₁ U₂ : Set ℝ} {u v : x.H.E} (hu : u ∈ rowGenerators p x m b₁ U₁)
    (hv : v ∈ rowGenerators p x k b₂ U₂) : ⟪u, v⟫_ℂ = 0 := by
  rcases hu with ⟨n, g₁, hard₁, hzero₁, hsection₁⟩
  rcases hv with ⟨l, g₂, hard₂, hzero₂, hsection₂⟩
  have hzero (s : ℕ) : sectorInner (x.F.wave s u) (x.F.wave s v) = 0 := by
    unfold sectorInner
    apply integral_eq_zero_of_ae
    by_cases hs : s = n + 3
    · by_cases ht : s = l + 3
      · have hnl : l = n := by omega
        subst l
        subst s
        filter_upwards [hsection₁, hsection₂] with w hw₁ hw₂
        change _ = (0 : ℂ)
        rw [hw₁, hw₂]
        apply Finset.sum_eq_zero
        intro σ _
        by_cases h₁ : Body.sectionWave p x (scale m) b₁ hard₁ U₁ g₁ w σ = 0
        · simp [h₁]
        · have h₂ : Body.sectionWave p x (scale k) b₂ hard₂ U₂ g₂ w σ = 0 :=
            not_not.mp (fun h₂ => apart h₁ h₂)
          rw [h₂, mul_zero]
      · filter_upwards [hzero₂ s ht] with w hw
        simp [hw]
    · filter_upwards [hzero₁ s hs] with w hw
      simp [hw]
  have hsum := x.F.inner u v
  simp only [hzero] at hsum
  exact hsum.unique hasSum_zero

private theorem closure_span_inner_left {H : Hilbert} {S : Set H.E} {u v : H.E}
    (hu : u ∈ closure (Submodule.span ℂ S : Set H.E))
    (h : ∀ w ∈ S, ⟪w, v⟫_ℂ = 0) : ⟪u, v⟫_ℂ = 0 := by
  have hspan : Submodule.span ℂ S ≤ (Submodule.span ℂ {v})ᗮ :=
    Submodule.span_le.mpr fun w hw =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h w hw)
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (closure_minimal hspan (Submodule.isClosed_orthogonal _) hu)

/-- Pointwise separation of the generating sections gives orthogonality of
the closed canonical row spans, for arbitrary price sets. -/
theorem rowSpan_orthogonal_of_sectionWave_apart {m k : ℕ} {b₁ b₂ : Bool}
    (apart : SectionWavesApart p x m k b₁ b₂)
    {U₁ U₂ : Set ℝ} {u v : x.H.E} (hu : u ∈ rowSpan x p m b₁ U₁)
    (hv : v ∈ rowSpan x p k b₂ U₂) : ⟪u, v⟫_ℂ = 0 := by
  change u ∈ closure (Submodule.span ℂ (rowGenerators p x m b₁ U₁) : Set x.H.E) at hu
  change v ∈ closure (Submodule.span ℂ (rowGenerators p x k b₂ U₂) : Set x.H.E) at hv
  apply closure_span_inner_left hu
  intro w hw
  apply inner_eq_zero_symm.mp
  apply closure_span_inner_left hv
  intro z hz
  exact inner_eq_zero_symm.mp (generators_orthogonal p apart hw hz)

/-- The closed canonical row spans are orthogonal for distinct comparable
scale and copy labels. -/
theorem rowSpan_orthogonal {m k : ℕ} (hm : 1024 ≤ m) (hk : 1024 ≤ k)
    (hmk : m ≤ 2 * k) (hkm : k ≤ 2 * m) {b₁ b₂ : Bool} (hdiff : (m, b₁) ≠ (k, b₂))
    {U₁ U₂ : Set ℝ} {u v : x.H.E} (hu : u ∈ rowSpan x p m b₁ U₁)
    (hv : v ∈ rowSpan x p k b₂ U₂) : ⟪u, v⟫_ℂ = 0 :=
  rowSpan_orthogonal_of_sectionWave_apart p (sectionWave_apart p hm hk hmk hkm hdiff) hu hv

end SectionWave

end QG.Scalar.Binding.MarkerRows
