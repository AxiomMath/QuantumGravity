import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFillingFamilies

/-! The exact primary marker is a multiplicative amplitude in the shifted row. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.MovingMarkerFilling

open MovingFilling
open private marker_bounds marker_measurable frequency_continuous
  from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
open private Index index Positioned Ordered positioned_masks positioned_reads primaryMomentum
  secondaryMomentum fillingMomentum fillingEnergy momentum_split primary
  bandSum_perm bandMomentum_perm momentum_perm from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private vacancyScalarSector_pairing from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea

/-- The marker multiplier acts on every primary marker leg and equals
one on legs outside the primary marker. -/
def weight (c : Constants) (a : Cell) {n : ℕ} (k : Shell n) : ℝ :=
  ∏ j, let m := Body.marker a.scale true (frequency c (k j))
       if m = 0 then 1 else m

theorem weight_pos (c : Constants) (a : Cell) {n : ℕ} (k : Shell n) :
    0 < weight c a k := by
  apply Finset.prod_pos
  intro j _
  dsimp only
  split
  · norm_num
  · rename_i h
    exact lt_of_le_of_ne (marker_bounds a.scale true _).1 (Ne.symm h)

theorem weight_le_one (c : Constants) (a : Cell) {n : ℕ} (k : Shell n) :
    weight c a k ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro j _
    dsimp only
    split
    · norm_num
    · exact (marker_bounds a.scale true _).1
  · intro j _
    dsimp only
    split
    · exact le_rfl
    · exact (marker_bounds a.scale true _).2

theorem weight_measurable (c : Constants) (a : Cell) {n : ℕ} :
    Measurable (weight c a (n := n)) := by
  unfold weight
  refine Finset.measurable_prod _ fun j _ => ?_
  have hm : Measurable (fun k : Shell n => Body.marker a.scale true (frequency c (k j))) :=
    (marker_measurable a.scale true).comp ((frequency_continuous c).measurable.comp (measurable_pi_apply j))
  exact measurable_const.ite (measurableSet_eq_fun hm measurable_const) hm

theorem weight_perm (c : Constants) (a : Cell) {n : ℕ} (k : Shell n)
    (π : Equiv.Perm (Fin n)) : weight c a (k ∘ π) = weight c a k := by
  exact Equiv.prod_comp π (fun j => let m := Body.marker a.scale true (frequency c (k j))
    if m = 0 then 1 else m)

theorem weight_orthogonal (c : Constants) (a : Cell) {n : ℕ} (k : Shell n)
    (g : Space3 ≃ₗᵢ[ℝ] Space3) : weight c a (g ∘ k) = weight c a k := by
  simp only [weight, Function.comp_apply, frequency, g.norm_map]
  rfl

variable (c : Constants) (a : Cell) (C τ : ℝ) (V : Set ℝ)

private def raw : Shell (size a) → ℝ := (event c a C τ V).indicator (weight c a)

private theorem raw_nonneg (k : Shell (size a)) : 0 ≤ raw c a C τ V k :=
  Set.indicator_nonneg (fun k _ => (weight_pos c a k).le) k

private theorem raw_memLp (hV : IsOpen V) (hfin : volume (event c a C τ V) < ⊤) :
    MemLp (raw c a C τ V) 2 volume := by
  have hS := (event_open c a C τ hV).measurableSet
  have hm : MemLp ((event c a C τ V).indicator fun _ => (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr hfin.ne)
  apply hm.mono' ((weight_measurable c a).indicator hS).aestronglyMeasurable
  exact Eventually.of_forall fun k => by
    by_cases hk : k ∈ event c a C τ V
    · simpa only [raw, Set.indicator_of_mem hk,
        Real.norm_of_nonneg (weight_pos c a k).le] using weight_le_one c a k
    · simp [hk]

private def mass : ℝ := ∫ k, raw c a C τ V k ^ 2

private theorem mass_pos (hV : IsOpen V) (hpos : 0 < volume (event c a C τ V))
    (hfin : volume (event c a C τ V) < ⊤) : 0 < mass c a C τ V := by
  have hInt : Integrable (fun k => raw c a C τ V k ^ 2) volume := by
    have hL : MemLp (raw c a C τ V) (↑(2 : ℕ)) volume := raw_memLp c a C τ V hV hfin
    have hN (k : Shell (size a)) : ‖raw c a C τ V k‖ = raw c a C τ V k :=
      Real.norm_of_nonneg (raw_nonneg c a C τ V k)
    simpa only [hN] using hL.integrable_norm_pow (p := 2) (by decide)
  apply (integral_pos_iff_support_of_nonneg (fun k => sq_nonneg (raw c a C τ V k)) hInt).2
  convert hpos using 1
  congr 1
  ext k
  by_cases hk : k ∈ event c a C τ V
  · simp [raw, hk, (weight_pos c a k).ne']
  · simp [raw, hk]

private def normalized (k : Shell (size a)) : ℝ :=
  (Real.sqrt (mass c a C τ V))⁻¹ * raw c a C τ V k

/-- Real scalar filling whose coefficient contains the canonical primary
marker amplitude. The normalization integrates over all filling momenta. -/
def wave : Sector (size a) := vacancyScalarSector fun k => (normalized c a C τ V k : ℂ)

theorem wave_measurable (hV : IsOpen V) (σ : Spins (size a)) :
    Measurable (fun k => wave c a C τ V k σ) := by
  by_cases hσ : σ = vacancyScalarSpin (size a)
  · simp only [wave, vacancyScalarSector, hσ, ite_true]
    exact Complex.continuous_ofReal.measurable.comp (measurable_const.mul
      ((weight_measurable c a).indicator (event_open c a C τ hV).measurableSet))
  · simp only [wave, vacancyScalarSector, ite_eq_right hσ]
    exact measurable_const

variable {c a C τ V}

theorem valid (hV : IsOpen V) (hfin : volume (event c a C τ V) < ⊤) :
    SymmetricSector (wave c a C τ V) := by
  apply vacancyScalarSector_valid
  · have hm := (raw_memLp c a C τ V hV hfin).const_mul ((Real.sqrt (mass c a C τ V))⁻¹)
    exact Complex.ofRealCLM.comp_memLp' hm
  · intro π k
    simp only [normalized, raw, Set.indicator_apply, event_perm, weight_perm]

theorem unit (hV : IsOpen V) (hpos : 0 < volume (event c a C τ V))
    (hfin : volume (event c a C τ V) < ⊤) :
    sectorInner (wave c a C τ V) (wave c a C τ V) = 1 := by
  have hp := mass_pos c a C τ V hV hpos hfin
  rw [wave, vacancyScalarSector_pairing]
  simp only [Complex.star_def, Complex.conj_ofReal, ← pow_two]
  norm_cast
  change (∫ k, ((Real.sqrt (mass c a C τ V))⁻¹ * raw c a C τ V k)^2) = 1
  simp_rw [mul_pow]
  rw [integral_const_mul, ← mass, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem support (hV : IsOpen V) (hpos : 0 < volume (event c a C τ V))
    (hfin : volume (event c a C τ V) < ⊤) (k : Shell (size a)) (σ : Spins (size a)) :
    wave c a C τ V k σ ≠ 0 ↔ k ∈ event c a C τ V ∧ σ = vacancyScalarSpin (size a) := by
  have hs := (Real.sqrt_pos.2 (mass_pos c a C τ V hV hpos hfin)).ne'
  by_cases hk : k ∈ event c a C τ V <;> by_cases hσ : σ = vacancyScalarSpin (size a) <;>
    simp [wave, vacancyScalarSector, normalized, raw, hk, hσ, hs, (weight_pos c a k).ne']

theorem orthogonal (g : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell (size a)) (σ : Spins (size a)) :
    wave c a C τ V (g ∘ k) σ = wave c a C τ V k σ := by
  simp only [wave, vacancyScalarSector, normalized, raw, Set.indicator_apply, weight_orthogonal,
    show g ∘ k ∈ event c a C τ V ↔ k ∈ event c a C τ V from event_orthogonal c a C τ V k g]

theorem conjugate (k : Shell (size a)) (σ : Spins (size a)) :
    conj (wave c a C τ V k σ) = wave c a C τ V k σ := by
  by_cases hσ : σ = vacancyScalarSpin (size a) <;>
    simp [wave, vacancyScalarSector, hσ]

/-- The full primary-marker amplitude factors out on the ordered chart. -/
theorem weight_ordered {b : Radius} {p : Body.Calibration b} (h : Bands p a)
    {k : Shell (size a)} (hk : Positioned c a k) :
    weight c a k = ∏ j : Fin 3, Body.marker a.scale true (frequency c (k (index a (.inr (.inl j))))) := by
  have hm := positioned_masks p c h hk
  have hf (j : Fin (a.scaleIndex ^ 8) × Fin 2) :
      Body.marker a.scale true (frequency c (k (index a (.inl j)))) = 0 := by
    by_contra hn
    exact (hm (.inl j)).2.1.mp hn
  have hp (j : Fin 3) :
      Body.marker a.scale true (frequency c (k (index a (.inr (.inl j))))) ≠ 0 :=
    (hm (.inr (.inl j))).2.1.mpr trivial
  have hs (j : Fin 3) :
      Body.marker a.scale true (frequency c (k (index a (.inr (.inr j))))) = 0 := by
    by_contra hn
    exact (hm (.inr (.inr j))).2.1.mp hn
  have reindex (f : Fin (size a) → ℝ) := (index a).prod_comp f
  simp only [weight, ← reindex, Fintype.prod_sum_type, hf, hp, hs,
    ↓reduceIte, Finset.prod_const_one, one_mul, mul_one]

private theorem event_iff_ordered {b : Radius} {p : Body.Calibration b} (h : Bands p a)
    {k : Shell (size a)} (hk : Positioned c a k) :
    k ∈ event c a C τ V ↔ k ∈ Ordered c a C τ V := by
  constructor
  · rintro ⟨π, H⟩
    obtain ⟨Hk, Henergy, Hfill, Hprime, Hsecond, Htotal⟩ := H
    obtain ⟨e, f, p', s, _⟩ := positioned_reads p c h hk
    obtain ⟨eπ, fπ, pπ, sπ, _⟩ := positioned_reads p c h Hk
    rw [bandSum_perm] at eπ
    rw [bandMomentum_perm] at fπ pπ sπ
    rw [momentum_perm] at Htotal
    exact ⟨hk, e ▸ eπ ▸ Henergy, f ▸ fπ ▸ Hfill, p' ▸ pπ ▸ Hprime,
      s ▸ sπ ▸ Hsecond, Htotal⟩
  · intro H
    exact ⟨Equiv.refl _, H⟩

/-- With frequency labels fixed, the scalar part remaining after the
canonical marker amplitude depends on the primary legs only through
their total momentum. -/
def residualWeight (c : Constants) (a : Cell) (C τ : ℝ) (V : Set ℝ)
    (q : Space3) (u : Fin (a.scaleIndex ^ 8) × Fin 2 → Space3) (v : Fin 3 → Space3) : ℝ :=
  let uP := c.length • ∑ j, u j
  let vP := c.length • ∑ j, v j
  if (∑ j, frequency c (u j)) ∈ V ∧
      ‖uP‖ < a.scale ^ (-1 + 2 * τ : ℝ) ∧
      ‖q‖ < a.scale ^ (-1 + τ : ℝ) ∧
      ‖vP‖ < a.scale ^ (-1 + τ : ℝ) ∧
      ‖uP + (q + vP)‖ < C * a.scale ^ (-1 + 2 * τ : ℝ)
  then (Real.sqrt (mass c a C τ V))⁻¹ else 0

theorem factor_ordered {b : Radius} {p : Body.Calibration b} (h : Bands p a)
    {k : Shell (size a)} (hk : Positioned c a k) :
    wave c a C τ V k (vacancyScalarSpin (size a)) =
      Complex.ofReal (∏ j : Fin 3, Body.marker a.scale true (frequency c (k (index a (.inr (.inl j)))))) *
      (residualWeight c a C τ V (primaryMomentum c a k)
        (fun j => k (index a (.inl j))) (fun j => k (index a (.inr (.inr j))))) := by
  have hE := event_iff_ordered (C := C) (τ := τ) (V := V) h hk
  have hcond : (fillingEnergy c a k ∈ V ∧
      ‖fillingMomentum c a k‖ < a.scale ^ (-1 + 2 * τ : ℝ) ∧
      ‖primaryMomentum c a k‖ < a.scale ^ (-1 + τ : ℝ) ∧
      ‖secondaryMomentum c a k‖ < a.scale ^ (-1 + τ : ℝ) ∧
      ‖fillingMomentum c a k + (primaryMomentum c a k + secondaryMomentum c a k)‖ <
        C * a.scale ^ (-1 + 2 * τ : ℝ)) ↔ k ∈ event c a C τ V := by
    rw [← momentum_split c a k]
    exact ⟨fun hp => hE.mpr ⟨hk, hp⟩, fun hp => (hE.mp hp).2⟩
  have hres : residualWeight c a C τ V (primaryMomentum c a k)
      (fun j => k (index a (.inl j))) (fun j => k (index a (.inr (.inr j)))) =
      if k ∈ event c a C τ V then (Real.sqrt (mass c a C τ V))⁻¹ else 0 := by
    simp only [fillingEnergy, fillingMomentum, secondaryMomentum] at hcond
    simp only [residualWeight]
    simp only [hcond]
  rw [hres]
  by_cases H : k ∈ event c a C τ V
  · simp [wave, vacancyScalarSector, normalized, raw, H, weight_ordered h hk, mul_comm]
  · simp [wave, vacancyScalarSector, normalized, raw, H]

section Families

open MovingFillingFamilies

variable {b : Radius} {p : Body.Calibration b} {m : ℕ} {N : RowCell m → ℕ}
  (F : Family p C τ m N) (c : Constants)

/-- Diagonal physical marker reweighting on the same prescribed filling bins. -/
def fill (a : ActiveCell m) (l i : ℕ) : Sector l :=
  if hl : l = size a.val then
    if hi : i < N (rowCell a) then hl.symm ▸ wave c a.val C τ (F.bin a ⟨i,hi⟩) else 0
  else 0

@[simp] theorem fill_mate (a : ActiveCell m) (l i : ℕ) :
    fill F c (mate a) l i = fill F c a l i := rfl

@[simp] theorem fill_at_size (a : ActiveCell m) (i : Fin (N (rowCell a))) :
    fill F c a (size a.val) i = wave c a.val C τ (F.bin a i) := by
  simp [fill, i.isLt]

theorem fill_measurable (a : ActiveCell m) (l i : ℕ) (σ : Spins l) :
    Measurable (fun k => fill F c a l i k σ) := by
  by_cases hl : l = size a.val
  · subst l
    by_cases hi : i < N (rowCell a)
    · rw [show i = (⟨i, hi⟩ : Fin (N (rowCell a))).val from rfl, fill_at_size]
      exact wave_measurable c a.val C τ (F.bin a ⟨i, hi⟩) (F.bin_spec a ⟨i, hi⟩).1 σ
    · simp only [fill, dite_true, dite_eq_right hi, Pi.zero_apply]
      exact measurable_const
  · simp only [fill, dite_eq_right hl, Pi.zero_apply]
    exact measurable_const

theorem fill_nonzero_iff (a : ActiveCell m) (l i : ℕ) (k : Shell l) (σ : Spins l) :
    fill F c a l i k σ ≠ 0 ↔ F.fill c a l i k σ ≠ 0 := by
  by_cases hl : l = size a.val
  · subst l
    by_cases hi : i < N (rowCell a)
    · let j : Fin (N (rowCell a)) := ⟨i,hi⟩
      change fill F c a (size a.val) j k σ ≠ 0 ↔ F.fill c a (size a.val) j k σ ≠ 0
      rw [fill_at_size F c, F.fill_at_size c]
      obtain ⟨ho, hn, hs⟩ := F.bin_spec a j
      have H := event_volume p c (F.bands (rowCell a)) F.constant_pos ho hn hs
      exact (support ho H.1 H.2 k σ).trans
        ((wave_support p c (F.bands (rowCell a)) F.constant_pos ho hn hs k σ).symm)
    · simp [fill, Family.fill, MovingFilling.fill, hi]
  · simp [fill, Family.fill, MovingFilling.fill, hl]

theorem family_valid (a : ActiveCell m) (i : Fin (N (rowCell a))) :
    SymmetricSector (fill F c a (size a.val) i) := by
  rw [fill_at_size F c]
  obtain ⟨ho, hn, hs⟩ := F.bin_spec a i
  exact valid ho (event_volume p c (F.bands (rowCell a)) F.constant_pos ho hn hs).2

theorem family_unit (a : ActiveCell m) (i : Fin (N (rowCell a))) :
    sectorInner (fill F c a (size a.val) i) (fill F c a (size a.val) i) = 1 := by
  rw [fill_at_size F c]
  obtain ⟨ho, hn, hs⟩ := F.bin_spec a i
  have h := event_volume p c (F.bands (rowCell a)) F.constant_pos ho hn hs
  exact unit ho h.1 h.2

theorem family_apart {a z : ActiveCell m} {i j : ℕ}
    (h : rowCell a ≠ rowCell z ∨ i ≠ j) (l : ℕ) (k : Shell l) (σ ρ : Spins l) :
    fill F c a l i k σ = 0 ∨ fill F c z l j k ρ = 0 := by
  by_contra! H
  exact (F.fill_apart c h l k σ ρ).elim
    ((fill_nonzero_iff F c a l i k σ).mp H.1)
    ((fill_nonzero_iff F c z l j k ρ).mp H.2)

theorem family_pairing_zero {a z : ActiveCell m} {i j : ℕ}
    (h : rowCell a ≠ rowCell z ∨ i ≠ j) (l : ℕ) :
    sectorInner (fill F c a l i) (fill F c z l j) = 0 := by
  unfold sectorInner
  have hz (k : Shell l) (σ : Spins l) :
      conj (fill F c a l i k σ) * fill F c z l j k σ = 0 := by
    rcases family_apart F c h l k σ σ with h₁ | h₂
    · simp [h₁]
    · simp [h₂]
  simp only [hz, Finset.sum_const_zero, integral_zero]

end Families

end QG.Scalar.Binding.MovingMarkerFilling
