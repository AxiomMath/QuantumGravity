import QG.Scalar.BlackHoles.Evaporation.Observations.SortedHistoryBands
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountDates

/-! Centered physical frequency on the installed smooth port modes. See the frequency step
in `sp:V:lastgroup`. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Bin Mesh port spacing)
open QG.Canonical QG.Canonical.BH.IdleLaw QG.Boson

namespace QG.Scalar.Evaporation.SortedCenteredFrequency

open private physical_mode_pair center_of_port_support from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private occupationSector occupationVector occupationVector_wave occupationVector_other
  bandMode bandList bandList_coe bandList_positive bandMode_valid frequencyRow
  expandedFrequencyRow physicalRow_eq from QG.Scalar.BlackHoles.Evaporation.Observations.SortedHistoryBands
open private other_word_ordinary terminal_word_lines terminal_size
  from QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountDates
open SortedHistoryBands (gridWave_band)

variable {s : IdleLaw.Setting} (d : Mesh s)

private def centeredPort (l : ℕ) (a : ℤ) : Wave :=
  fun h => ((h - IdleLaw.mass s l : ℝ) : ℂ) * port d l a h

private theorem centeredPort_positiveBand (hs : 0 < spacing s) {l : ℕ}
    (hl : 0 < l) (a : ℤ) : positiveBand (centeredPort d l a) := by
  obtain ⟨hcont, hcompact, hpositive⟩ := QG.Scalar.Microscopic.visitPort_positiveBand d hs hl a
  refine ⟨fun n => ?_, ?_, tsupport_mul_subset_right.trans hpositive⟩
  · have hc : ContDiff ℝ n (fun h : ℝ => ((h - IdleLaw.mass s l : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)
    exact hc.mul (hcont n)
  · exact hcompact.mul_left

/-- The odd first moment of the centered profile uses the even density
of the same smooth port, before any angular or Fock identification. -/
theorem centeredPort_gram_zero (hs : 0 < spacing s) {l : ℕ} (hl : 0 < l) (a : ℤ) :
    waveGram (port d l a) (centeredPort d l a) = 0 := by
  let F (h : ℝ) := (h - IdleLaw.mass s l) * ‖port d l a h‖ ^ 2
  have hp := (QG.Scalar.Microscopic.visitPort_positiveBand d hs hl a).2.2
  have he (h : ℝ) : conj (port d l a h) * centeredPort d l a h = (F h : ℂ) := by
    rw [centeredPort, ← mul_left_comm, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast [F]
    ring
  unfold waveGram
  simp_rw [he]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun h hh => ?_), integral_complex_ofReal]
  · have ht := integral_add_right_eq_self (μ := (volume : Measure ℝ)) F (IdleLaw.mass s l)
    change (∫ t, F (t + IdleLaw.mass s l)) = _ at ht
    rw [← ht]
    have hform : (fun t => F (t + IdleLaw.mass s l)) =
        fun t => t * ‖port d l a (IdleLaw.mass s l + t)‖ ^ 2 := by
      funext t
      simp only [F, add_comm t, add_sub_cancel_left]
    rw [hform, PartnerHistory.centeredPortMoment, Complex.ofReal_zero]
  · have hz := image_eq_zero_of_notMem_tsupport (fun hm => hh (hp hm))
    simp [F, hz]

/-- The literal frequency minus its installed grid centre. -/
def centeredWeight (c : Constants) (s : IdleLaw.Setting) (k : Space3) : ℝ :=
  frequency c k - IdleLaw.center s (frequency c k)

private theorem centeredGridWave_eq (c : Constants) (H : Harmonics)
    (hs : 0 < spacing s) (i : Bin) (a : ℤ) :
    weightedAmp (IdleLaw.wave c H d i a) (centeredWeight c s) =
      dilate c.length (mode H i.1 (centeredPort d i.2 a)) := by
  have hL : 0 ≤ c.length := (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).le
  have hn (k : Space3) : ‖c.length • k‖ = frequency c k := by
    rw [norm_smul, Real.norm_of_nonneg hL, frequency]
  funext k σ
  simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, centeredWeight, IdleLaw.wave, dilate,
    mode, hn, centeredPort]
  by_cases h : port d i.2 a (frequency c k) = 0
  · simp [h]
  · rw [center_of_port_support d hs (subset_tsupport _ h)]
    ring

/-- Multiplication by the centered frequency keeps each physical grid
mode in the screened one-particle space. -/
theorem centeredGridWave_valid (c : Constants) (H : Harmonics)
    (hs : 0 < spacing s) (i : Bin) (hi : 0 < i.2) (a : ℤ) :
    Amplitude (weightedAmp (IdleLaw.wave c H d i a) (centeredWeight c s)) := by
  rw [centeredGridWave_eq d c H hs]
  exact dilate_valid (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
    (positiveBand_mode_valid H _ (centeredPort_positiveBand d hs hi a))

/-- Distinct radial bins have zero centered matrix entry at any dates.
Within the same date the entry vanishes also for the same radial bin,
including pairs of different angular axes. -/
theorem centeredGridPair_zero (c : Constants) (H : Harmonics) (hs : 0 < spacing s)
    (i j : Bin) (hi : 0 < i.2) (hj : 0 < j.2) (a b : ℤ) (hab : i.2 ≠ j.2 ∨ a = b) :
    pairAmp (IdleLaw.wave c H d i a)
      (weightedAmp (IdleLaw.wave c H d j b) (centeredWeight c s)) = 0 := by
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  rw [centeredGridWave_eq d c H hs, IdleLaw.wave,
    dilate_pair hL,
    physical_mode_pair H _ _ (QG.Scalar.Microscopic.visitPort_positiveBand d hs hi a)
      (centeredPort_positiveBand d hs hj b)]
  suffices h : waveGram (port d i.2 a) (centeredPort d j.2 b) = 0 by rw [h, zero_mul]
  by_cases hbin : i.2 = j.2
  · rw [hbin, hab.resolve_left (not_not_intro hbin)]
    exact centeredPort_gram_zero d hs hj b
  · apply integral_eq_zero_of_ae
    refine .of_forall fun h => ?_
    by_cases hleft : port d i.2 a h = 0
    · simp [hleft]
    · have hright : port d j.2 b h = 0 := by
        by_contra hright
        exact Set.disjoint_left.mp (QG.Scalar.Microscopic.visitPort_disjoint d hs hbin a b)
          (subset_tsupport _ hleft) (subset_tsupport _ hright)
      simp [centeredPort, hright]

/-- A centered measurement on a specified union of full installed
frequency bands. The selection uses the original physical momenta. -/
def lineWeight (c : Constants) (lines : Finset ℕ) (k : Space3) : ℝ :=
  if frequency c k ∈ ExitBands.bands d lines then centeredWeight c s k else 0

private theorem lineGridWave_eq (c : Constants) (H : Harmonics) (hs : 0 < spacing s)
    (lines : Finset ℕ) (i : Bin) (a : ℤ) :
    weightedAmp (IdleLaw.wave c H d i a) (lineWeight d c lines) =
      if i.2 ∈ lines then weightedAmp (IdleLaw.wave c H d i a) (centeredWeight c s) else 0 := by
  funext k σ
  by_cases h : IdleLaw.wave c H d i a k σ = 0
  · split <;> simp [weightedAmp, h]
  · have hb := gridWave_band d H i a h
    have hm : frequency c k ∈ ExitBands.bands d lines ↔ i.2 ∈ lines := by
      simp only [ExitBands.bands, mem_iUnion]
      constructor
      · rintro ⟨j, hj, hh⟩
        by_cases he : i.2 = j
        · rwa [he]
        · exact (Set.disjoint_left.mp (idlePortBand_disjoint d hs he) hb hh).elim
      · exact fun hi => ⟨i.2, hi, hb⟩
    by_cases hi : i.2 ∈ lines <;> simp [weightedAmp, lineWeight, hm, hi]

/-- The literal sum of the selected one-particle centered multipliers. -/
def lineSector (c : Constants) (lines : Finset ℕ) {n : ℕ} (v : Sector n) : Sector n :=
  fun k σ => (∑ j, (lineWeight d c lines (k j) : ℂ)) * v k σ

private theorem lineSector_product (c : Constants) (lines : Finset ℕ) {n : ℕ}
    (g : Fin n → Amp) :
    lineSector d c lines (productSector g) =
      ∑ i, productSector (Function.update g i (weightedAmp (g i) (lineWeight d c lines))) := by
  funext k σ
  simp only [lineSector, Finset.sum_mul, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [productSector]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  have he : (∏ j ∈ Finset.univ.erase i,
      Function.update g i (weightedAmp (g i) (lineWeight d c lines)) j (k j) (σ j)) =
      ∏ j ∈ Finset.univ.erase i, g j (k j) (σ j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he]
  simp only [weightedAmp, Pi.smul_apply, Complex.real_smul]
  ring

private theorem sectorInner_finset_sum_right {n : ℕ} {I : Type*}
    (J : Finset I) (v : Sector n) (w : I → Sector n)
    (hv : ∀ i, MemLp (fun k => v k i) 2 volume)
    (hw : ∀ j ∈ J, ∀ i, MemLp (fun k => w j k i) 2 volume) :
    sectorInner v (∑ j ∈ J, w j) = ∑ j ∈ J, sectorInner v (w j) := by
  unfold sectorInner
  simp only [Finset.sum_apply, Finset.mul_sum]
  refine (integral_congr_ae (Eventually.of_forall (fun _ => ?_))).trans
    (integral_finsetSum _ fun j hj => sector_integrable hv (hw j hj))
  exact Finset.sum_comm

private theorem sectorInner_finset_sum_left {n : ℕ} {I : Type*}
    (J : Finset I) (v : I → Sector n) (w : Sector n)
    (hv : ∀ j ∈ J, ∀ i, MemLp (fun k => v j k i) 2 volume)
    (hw : ∀ i, MemLp (fun k => w k i) 2 volume) :
    sectorInner (∑ j ∈ J, v j) w = ∑ j ∈ J, sectorInner (v j) w := by
  unfold sectorInner
  simp only [Finset.sum_apply, map_sum, Finset.sum_mul]
  refine (integral_congr_ae (Eventually.of_forall (fun _ => ?_))).trans
    (integral_finsetSum _ fun j hj => sector_integrable (hv j hj) hw)
  exact Finset.sum_comm

private theorem selectedGridWave_valid (c : Constants) (H : Harmonics) (hs : 0 < spacing s)
    (lines : Finset ℕ) (i : Bin) (hi : 0 < i.2) (a : ℤ) :
    Amplitude (weightedAmp (IdleLaw.wave c H d i a) (lineWeight d c lines)) := by
  rw [lineGridWave_eq d c H hs]
  split
  · exact centeredGridWave_valid d c H hs i hi a
  · exact zero_amplitude

/-- The matrix entry of the actual sector multiplier between products
is a sum of one acted pairing and the pairings of all untouched modes. -/
theorem centeredProduct_pair (c : Constants) (H : Harmonics) (hs : 0 < spacing s)
    (lines : Finset ℕ) {n : ℕ} (p q : Fin n → Bin) (a b : Fin n → ℤ)
    (hp : ∀ i, 0 < (p i).2) (hq : ∀ i, 0 < (q i).2) :
    let f := fun i => IdleLaw.wave c H d (p i) (a i)
    let g := fun i => IdleLaw.wave c H d (q i) (b i)
    sectorInner (productSector f) (lineSector d c lines (productSector g)) =
      ∑ i, ∏ j, pairAmp (f j)
        (Function.update g i (weightedAmp (g i) (lineWeight d c lines)) j) := by
  dsimp only
  rw [lineSector_product, sectorInner_finset_sum_right]
  · exact Finset.sum_congr rfl fun _ _ => product_inner _ _
  · exact product_mem (fun i => QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hp i) _)
  · intro i _
    apply product_mem
    intro j
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact selectedGridWave_valid d c H hs lines _ (hq i) _
    · rw [Function.update_of_ne h]
      exact QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hq j) _

/-- If each selected group is entirely in one slot and the ket has
another selected particle at each possible acted position, the
centered matrix entry vanishes for every ordered product component. -/
theorem centeredProduct_group_zero (c : Constants) (H : Harmonics) (hs : 0 < spacing s)
    (lines : Finset ℕ) {n : ℕ} (p q : Fin n → Bin) (a b : Fin n → ℤ)
    (hp : ∀ i, 0 < (p i).2) (hq : ∀ i, 0 < (q i).2)
    (A B : ℤ) (ha : ∀ i, (p i).2 ∈ lines → a i = A) (hb : ∀ i, (q i).2 ∈ lines → b i = B)
    (hother : ∀ i, (q i).2 ∈ lines → ∃ j, j ≠ i ∧ (q j).2 ∈ lines) :
    sectorInner (productSector (fun i => IdleLaw.wave c H d (p i) (a i)))
      (lineSector d c lines (productSector (fun i => IdleLaw.wave c H d (q i) (b i)))) = 0 := by
  rw [centeredProduct_pair d c H hs lines p q a b hp hq]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : (q i).2 ∈ lines
  · by_cases hslt : A = B
    · apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [Function.update_self, lineGridWave_eq d c H hs, ite_eq_left hi]
      apply centeredGridPair_zero d c H hs _ _ (hp i) (hq i)
      by_cases he : (p i).2 = (q i).2
      · exact Or.inr ((ha i (he ▸ hi)).trans (hslt.trans (hb i hi).symm))
      · exact Or.inl he
    · obtain ⟨j, hji, hj⟩ := hother i hi
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [Function.update_of_ne hji, QG.Scalar.Microscopic.visitWave_orthonormal d hs c H _ _ (hp j) (hq j)]
      apply ite_eq_right
      rintro ⟨hbin, hslot⟩
      have hj' : (p j).2 ∈ lines := hbin ▸ hj
      exact hslt ((ha j hj').symm.trans (hslot.trans (hb j hj)))
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Function.update_self, lineGridWave_eq d c H hs, ite_eq_right hi]
    simp [pairAmp]

private theorem band_center (hs : 0 < spacing s) {l : ℕ} {h : ℝ}
    (hh : h ∈ PartnerPorts.portBand d l) : IdleLaw.center s h = IdleLaw.mass s l := by
  rw [idlePortBand_eq_Ioo d hs] at hh
  have he : h / spacing s + 1 / 2 ∈ Ico (l : ℝ) (l + 1 : ℝ) := by
    constructor
    · have hlo : (l : ℝ) - 1 / 2 < h / spacing s := (lt_div_iff₀ hs).mpr (by
        rw [sub_mul, IdleLaw.mass] at *
        linarith [hh.1])
      linarith
    · have hhi : h / spacing s < (l : ℝ) + 1 / 2 := (div_lt_iff₀ hs).mpr (by
        rw [add_mul, IdleLaw.mass] at *
        linarith [hh.2])
      linarith
  rw [IdleLaw.center, Nat.floor_eq_on_Ico l _ he]

private theorem lineWeight_measurable (c : Constants) (lines : Finset ℕ) :
    Measurable (lineWeight d c lines) := by
  have hf : Measurable (frequency c) := by unfold frequency; fun_prop
  have hcenter : Measurable (IdleLaw.center s) :=
    (measurable_of_countable (IdleLaw.mass s)).comp (Nat.measurable_floor.comp (by fun_prop))
  have hbands : MeasurableSet (ExitBands.bands d lines) := by
    unfold ExitBands.bands
    refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => ?_
    apply measurableSet_Ioo.preimage
    fun_prop
  exact (hf.sub (hcenter.comp hf)).piecewise (hbands.preimage hf) measurable_const

private theorem lineWeight_bound (c : Constants) (hs : 0 < spacing s)
    (lines : Finset ℕ) (k : Space3) : |lineWeight d c lines k| ≤ spacing s / 2 := by
  unfold lineWeight
  split
  · rename_i hk
    obtain ⟨l, _, hl⟩ := by simpa only [ExitBands.bands, mem_iUnion] using hk
    rw [centeredWeight, band_center d hs hl]
    rw [idlePortBand_eq_Ioo d hs] at hl
    exact abs_le.mpr ⟨by linarith [hl.1], by linarith [hl.2]⟩
  · simpa only [abs_zero] using div_nonneg hs.le (by norm_num : (0 : ℝ) ≤ 2)

private theorem lineSector_mem (c : Constants) (hs : 0 < spacing s) (lines : Finset ℕ)
    {n : ℕ} {v : Sector n} (hv : ∀ i, MemLp (fun k => v k i) 2 volume) (σ : Spins n) :
    MemLp (fun k => lineSector d c lines v k σ) 2 volume := by
  let M := (n : ℝ) * (spacing s / 2)
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hs.le (by norm_num))
  refine ((hv σ).const_mul (M : ℂ)).mono ?_ ?_
  · have hm : Measurable (fun k : Shell n => ∑ j, (lineWeight d c lines (k j) : ℂ)) :=
      Finset.measurable_sum _ fun j _ =>
        Complex.continuous_ofReal.measurable.comp ((lineWeight_measurable d c lines).comp
          (measurable_pi_apply j))
    exact hm.aestronglyMeasurable.mul (hv σ).aestronglyMeasurable
  · apply Eventually.of_forall
    intro k
    simp only [lineSector, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    simpa only [Complex.norm_real, Real.norm_eq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, M] using
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => lineWeight_bound d c hs lines (k j)))

private theorem lineSector_smul (c : Constants) (lines : Finset ℕ) {n : ℕ}
    (z : ℂ) (v : Sector n) :
    lineSector d c lines (z • v) = z • lineSector d c lines v := by
  funext k σ
  simp only [lineSector, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private theorem lineSector_sum (c : Constants) (lines : Finset ℕ) {n : ℕ} {I : Type*}
    (J : Finset I) (v : I → Sector n) :
    lineSector d c lines (∑ j ∈ J, v j) = ∑ j ∈ J, lineSector d c lines (v j) := by
  funext k σ
  simp only [lineSector, Finset.sum_apply, Finset.mul_sum]

private theorem lineSector_congr (c : Constants) (lines : Finset ℕ) {n : ℕ} {v w : Sector n}
    (h : v =ᵐ[volume] w) :
    lineSector d c lines v =ᵐ[volume] lineSector d c lines w := by
  filter_upwards [h] with k hk
  funext σ
  simp only [lineSector, hk]

/-- The group cancellation is preserved by the full Bose symmetrization
of the two physical occupation products. -/
theorem centeredOccupation_group_zero (c : Constants) (H : Harmonics) (hs : 0 < spacing s)
    (lines : Finset ℕ) {n : ℕ} (p q : Fin n → Bin) (a b : Fin n → ℤ)
    (hp : ∀ i, 0 < (p i).2) (hq : ∀ i, 0 < (q i).2)
    (A B : ℤ) (ha : ∀ i, (p i).2 ∈ lines → a i = A) (hb : ∀ i, (q i).2 ∈ lines → b i = B)
    (hother : ∀ i, (q i).2 ∈ lines → ∃ j, j ≠ i ∧ (q j).2 ∈ lines) :
    sectorInner (occupationSector (fun i => IdleLaw.wave c H d (p i) (a i)))
      (lineSector d c lines (occupationSector (fun i => IdleLaw.wave c H d (q i) (b i)))) = 0 := by
  let f := fun i => IdleLaw.wave c H d (p i) (a i)
  let g := fun i => IdleLaw.wave c H d (q i) (b i)
  have hf (π : Equiv.Perm (Fin n)) :=
    product_mem (f := f ∘ π) (fun j => QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hp (π j)) _)
  have hg (π : Equiv.Perm (Fin n)) :=
    lineSector_mem d c hs lines (product_mem (f := g ∘ π)
      (fun j => QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hq (π j)) _))
  have hzero (π ρ : Equiv.Perm (Fin n)) :
      sectorInner (productSector (f ∘ π)) (lineSector d c lines (productSector (g ∘ ρ))) = 0 := by
    apply centeredProduct_group_zero d c H hs lines (p ∘ π) (q ∘ ρ) (a ∘ π) (b ∘ ρ)
      (fun j => hp (π j)) (fun j => hq (ρ j)) A B (fun j => ha (π j)) (fun j => hb (ρ j))
    intro i hi
    obtain ⟨j, hji, hj⟩ := hother (ρ i) hi
    refine ⟨ρ.symm j, fun he => hji ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using congrArg ρ he
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj
  change sectorInner (occupationSector f) (lineSector d c lines (occupationSector g)) = 0
  rw [occupationSector, occupationSector, lineSector_smul, lineSector_sum, sector_smul_left,
    sector_smul_right, sectorInner_finset_sum_left]
  · have hz (π : Equiv.Perm (Fin n)) :
        sectorInner (productSector (f ∘ π)) (∑ ρ : Equiv.Perm (Fin n),
          lineSector d c lines (productSector (g ∘ ρ))) = 0 := by
      rw [sectorInner_finset_sum_right _ _ _ (hf π) (fun ρ _ => hg ρ)]
      exact Finset.sum_eq_zero fun ρ _ => hzero π ρ
    simp only [hz, Finset.sum_const_zero, mul_zero]
  · exact fun π _ => hf π
  · intro i
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin n))) fun ρ _ => hg ρ i)


private theorem wave_finset_sum {c : Constants} (x : Realized c) (n : ℕ) {ι : Type*}
    (J : Finset ι) (f : ι → x.H.E) :
    x.F.wave n (∑ i ∈ J, f i) =ᵐ[volume] ∑ i ∈ J, x.F.wave n (f i) := by
  let S := QG.Scalar.Microscopic.visitSectors x
  induction J using Finset.induction_on with
  | empty =>
    have he : x.F.wave n ((0 : ℂ) • (0 : x.H.E)) =ᵐ[volume] (0 : ℂ) • x.F.wave n 0 :=
      S.wave_smul n 0 0
    simpa only [Finset.sum_empty, zero_smul] using he
  | insert i J hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (S.wave_add n (f i) (∑ j ∈ J, f j)).trans (EventuallyEq.rfl.add ih)

/-- The selected centered form on the actual physical Fock sector. -/
def physicalLinePair {c : Constants} (x : Realized c) (lines : Finset ℕ) (n : ℕ)
    (v w : x.H.E) : ℂ :=
  sectorInner (x.F.wave n v) (lineSector d c lines (x.F.wave n w))

private theorem physicalPair_smul_left {c : Constants} (x : Realized c)
    (lines : Finset ℕ) (n : ℕ) (z : ℂ) (v w : x.H.E) :
    physicalLinePair d x lines n (z • v) w = conj z * physicalLinePair d x lines n v w := by
  unfold physicalLinePair
  have he : x.F.wave n (z • v) =ᵐ[volume] z • x.F.wave n v :=
    (QG.Scalar.Microscopic.visitSectors x).wave_smul n z v
  rw [sectorInner_congr he EventuallyEq.rfl, sector_smul_left]

private theorem physicalPair_smul_right {c : Constants} (x : Realized c)
    (lines : Finset ℕ) (n : ℕ) (z : ℂ) (v w : x.H.E) :
    physicalLinePair d x lines n v (z • w) = z * physicalLinePair d x lines n v w := by
  unfold physicalLinePair
  have he : x.F.wave n (z • w) =ᵐ[volume] z • x.F.wave n w :=
    (QG.Scalar.Microscopic.visitSectors x).wave_smul n z w
  rw [sectorInner_congr EventuallyEq.rfl (lineSector_congr d c lines he),
    lineSector_smul, sector_smul_right]

private theorem physicalPair_sum_left {c : Constants} (x : Realized c) (hs : 0 < spacing s)
    (lines : Finset ℕ) (n : ℕ) {ι : Type*} (J : Finset ι) (v : ι → x.H.E) (w : x.H.E) :
    physicalLinePair d x lines n (∑ i ∈ J, v i) w = ∑ i ∈ J, physicalLinePair d x lines n (v i) w := by
  unfold physicalLinePair
  rw [sectorInner_congr (wave_finset_sum x n J v) EventuallyEq.rfl]
  exact sectorInner_finset_sum_left _ _ _ (fun j _ => (x.F.valid n (v j)).1)
    (lineSector_mem d c hs lines (x.F.valid n w).1)

private theorem physicalPair_sum_right {c : Constants} (x : Realized c) (hs : 0 < spacing s)
    (lines : Finset ℕ) (n : ℕ) {ι : Type*} (J : Finset ι) (v : x.H.E) (w : ι → x.H.E) :
    physicalLinePair d x lines n v (∑ i ∈ J, w i) = ∑ i ∈ J, physicalLinePair d x lines n v (w i) := by
  unfold physicalLinePair
  rw [sectorInner_congr EventuallyEq.rfl (lineSector_congr d c lines (wave_finset_sum x n J w)),
    lineSector_sum]
  exact sectorInner_finset_sum_right _ _ _ (x.F.valid n v).1
    (fun j _ => lineSector_mem d c hs lines (x.F.valid n (w j)).1)

/-- A zero matrix on physical rows remains zero on their finite
coherent superpositions, with arbitrary complex coefficients. -/
theorem physicalLinePair_superposition_zero {c : Constants} (x : Realized c)
    (hs : 0 < spacing s) (lines : Finset ℕ) (n : ℕ) {ι κ : Type*}
    (I : Finset ι) (K : Finset κ) (v : ι → x.H.E) (w : κ → x.H.E)
    (a : ι → ℂ) (b : κ → ℂ)
    (hzero : ∀ j ∈ I, ∀ k ∈ K, physicalLinePair d x lines n (v j) (w k) = 0) :
    physicalLinePair d x lines n (∑ j ∈ I, a j • v j) (∑ k ∈ K, b k • w k) = 0 := by
  rw [physicalPair_sum_left d x hs]
  apply Finset.sum_eq_zero
  intro j hj
  rw [physicalPair_sum_right d x hs]
  apply Finset.sum_eq_zero
  intro k hk
  rw [physicalPair_smul_left, physicalPair_smul_right, hzero j hj k hk, mul_zero, mul_zero]

private theorem card_list_positions {ι : Type*} (P : ι → Prop) [DecidablePred P] (L : List ι) :
    (Finset.univ.filter (fun j : Fin L.length => P (L.get j))).card =
      ((L : Multiset ι).filter P).card := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have he : (Finset.univ.filter (fun j : Fin (a :: L).length => P ((a :: L).get j))).card =
        (if P a then 1 else 0) + (Finset.univ.filter (fun j : Fin L.length => P (L.get j))).card :=
      Fin.card_filter_univ_succ' (fun j => P ((a :: L).get j))
    rw [he, ih]
    change _ = (Multiset.filter P (a ::ₘ (L : Multiset ι))).card
    rw [Multiset.filter_cons]
    split <;> simp [Nat.add_comm]

private theorem physicalOccupation_zero {c : Constants} (x : Realized c) (H : Harmonics)
    (hs : 0 < spacing s) (lines : Finset ℕ) {l m n : ℕ} (p : Fin l → Bin) (q : Fin m → Bin)
    (a : Fin l → ℤ) (b : Fin m → ℤ) (hp : ∀ i, 0 < (p i).2) (hq : ∀ i, 0 < (q i).2)
    (A B : ℤ) (ha : ∀ i, (p i).2 ∈ lines → a i = A) (hb : ∀ i, (q i).2 ∈ lines → b i = B)
    (hother : ∀ i, (q i).2 ∈ lines → ∃ j, j ≠ i ∧ (q j).2 ∈ lines) :
    physicalLinePair d x lines n
      (occupationVector x (fun i => QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hp i) (a i)))
      (occupationVector x (fun i => QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hq i) (b i))) = 0 := by
  unfold physicalLinePair
  have hVp (i : Fin l) := QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hp i) (a i)
  have hVq (i : Fin m) := QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hq i) (b i)
  by_cases hl : l = n
  · subst l
    by_cases hm : m = n
    · subst m
      rw [sectorInner_congr (occupationVector_wave hVp)
        (lineSector_congr d c lines (occupationVector_wave hVq))]
      exact centeredOccupation_group_zero d c H hs lines p q a b hp hq A B ha hb hother
    · rw [sectorInner_congr EventuallyEq.rfl
        (lineSector_congr d c lines (occupationVector_other hVq (Ne.symm hm)))]
      simp [lineSector, sectorInner]
  · rw [sectorInner_congr (occupationVector_other hVp (Ne.symm hl)) EventuallyEq.rfl]
    simp [sectorInner]

section Histories

variable {c : Constants} {x : Realized c} {w : Field x} {F : Barrier} {f : Factors x} {J : ℝ}
  {B : QG.Canonical.BH.System w f J F} {T : Table B} (t : Live B)

open SortedNewPrice (historyBands BandLabel)
open SortedCountDates (OpeningRecord)

/-- The selected bands of a history all occur at its specified slot,
and their exact recorded occupation is at least two. -/
def IsolatedHistoryGroup (lines : Finset ℕ) (u : OpeningRecord (T := T) t)
    (crossing slot : ℕ) : Prop :=
  ∀ ν ∈ (T.atKey t).ports.usedWords,
    (∀ q ∈ historyBands t u ν, q.2.2 ∈ lines → q.1.getD crossing = slot) ∧
    2 ≤ ((historyBands t u ν).filter (fun q => q.2.2 ∈ lines)).card

private theorem isolated_list_slots {lines : Finset ℕ} {u : OpeningRecord (T := T) t}
    {crossing slot : ℕ} (h : IsolatedHistoryGroup t lines u crossing slot)
    {ν : IdleLaw.Word} (hν : ν ∈ (T.atKey t).ports.usedWords)
    (j : Fin (bandList t u ν).length) (hj : ((bandList t u ν).get j).2.2 ∈ lines) :
    ((bandList t u ν).get j).1.getD crossing = slot := by
  apply (h ν hν).1 _ _ hj
  rw [← bandList_coe]
  exact Multiset.mem_coe.mpr (List.get_mem _ _)

private theorem isolated_other_particle {lines : Finset ℕ} {u : OpeningRecord (T := T) t}
    {crossing slot : ℕ} (h : IsolatedHistoryGroup t lines u crossing slot)
    {ν : IdleLaw.Word} (hν : ν ∈ (T.atKey t).ports.usedWords)
    (i : Fin (bandList t u ν).length) :
    ∃ j, j ≠ i ∧ ((bandList t u ν).get j).2.2 ∈ lines := by
  let P := fun q : BandLabel => q.2.2 ∈ lines
  let I := Finset.univ.filter (fun j : Fin (bandList t u ν).length => P ((bandList t u ν).get j))
  have hI : 2 ≤ I.card := by
    change 2 ≤ (Finset.univ.filter (fun j : Fin (bandList t u ν).length =>
      P ((bandList t u ν).get j))).card
    rw [card_list_positions P, bandList_coe]
    exact (h ν hν).2
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hI
  by_cases he : j = i
  · exact ⟨k, fun hh => hjk (he.trans hh.symm), (Finset.mem_filter.mp hk).2⟩
  · exact ⟨j, he, (Finset.mem_filter.mp hj).2⟩

private theorem frequencyRows_centered {lines : Finset ℕ} (n : ℕ) {a b A C : ℕ}
    {u v : OpeningRecord (T := T) t}
    (hu : PartnerHistory.Separated (T.atKey t).ports (T.atKey t).noSlots u.emitted)
    (hv : PartnerHistory.Separated (T.atKey t).ports (T.atKey t).noSlots v.emitted)
    (hA : IsolatedHistoryGroup t lines u a A) (hC : IsolatedHistoryGroup t lines v b C)
    (ν τ : IdleLaw.Word) :
    physicalLinePair (T.atKey t).d x lines n (frequencyRow t u a hu ν) (frequencyRow t v b hv τ) = 0 := by
  by_cases hν : ν ∈ (T.atKey t).ports.usedWords
  · by_cases hτ : τ ∈ (T.atKey t).ports.usedWords
    · rw [frequencyRow, dite_eq_left hν, frequencyRow, dite_eq_left hτ,
        physicalPair_smul_left, physicalPair_smul_right]
      have hz := physicalOccupation_zero (T.atKey t).d x B.H (T.atKey t).ports.spacingPositive
        lines (n := n) (fun j => ((bandList t u ν).get j).2) (fun j => ((bandList t v τ).get j).2)
        (fun j => -(((bandList t u ν).get j).1.getD a : ℤ))
        (fun j => -(((bandList t v τ).get j).1.getD b : ℤ))
        (bandList_positive t u hu hν) (bandList_positive t v hv hτ)
        (-(A : ℤ)) (-(C : ℤ))
        (fun j hj => congrArg (fun k : ℕ => -(k : ℤ)) (isolated_list_slots t hA hν j hj))
        (fun j hj => congrArg (fun k : ℕ => -(k : ℤ)) (isolated_list_slots t hC hτ j hj))
        (fun j _ => isolated_other_particle t hC hτ j)
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ hz)
    · have he : frequencyRow t v b hv τ = 0 := by rw [frequencyRow, dite_eq_right hτ]
      rw [he]
      simpa only [zero_smul, zero_mul] using
        physicalPair_smul_right (T.atKey t).d x lines n 0 (frequencyRow t u a hu ν) 0
  · have he : frequencyRow t u a hu ν = 0 := by rw [frequencyRow, dite_eq_right hν]
    rw [he]
    simpa only [zero_smul, map_zero, zero_mul] using
      physicalPair_smul_left (T.atKey t).d x lines n 0 0 (frequencyRow t v b hv τ)

/-- The centered selected-group form vanishes between the original
history vectors, with their full signed partner superpositions. -/
theorem historyGroup_centered {lines : Finset ℕ} (n : ℕ) {a b A C : ℕ}
    {u v : OpeningRecord (T := T) t}
    (hu : PartnerHistory.Separated (T.atKey t).ports (T.atKey t).noSlots u.emitted)
    (hv : PartnerHistory.Separated (T.atKey t).ports (T.atKey t).noSlots v.emitted)
    (ha : a < (T.atKey t).noSlots) (hb : b < (T.atKey t).noSlots)
    (hA : IsolatedHistoryGroup t lines u a A) (hC : IsolatedHistoryGroup t lines v b C)
    (j k : (T.atKey t).partnerFrame.Index) :
    physicalLinePair (T.atKey t).d x lines n
      ((T.atKey t).history.vector (T.atKey t).noSlots u.emitted a j)
      ((T.atKey t).history.vector (T.atKey t).noSlots v.emitted b k) = 0 := by
  have hs := (T.atKey t).ports.spacingPositive
  rw [physicalRow_eq t u ha hu j, physicalRow_eq t v hb hv k]
  unfold expandedFrequencyRow Finsupp.sum
  rw [physicalPair_sum_left _ x hs]
  apply Finset.sum_eq_zero
  intro ν _
  rw [physicalPair_sum_right _ x hs]
  apply Finset.sum_eq_zero
  intro τ _
  have hzero := frequencyRows_centered t n hu hv hA hC
  cases j.2.1 <;> cases k.2.1 <;>
    simp [physicalPair_smul_left, physicalPair_smul_right, physicalPair_sum_left _ x hs,
      physicalPair_sum_right _ x hs, hzero]

private theorem word_groups_slot {lines : Finset ℕ} {u : OpeningRecord (T := T) t}
    {crossing slot : ℕ}
    (hord : ∀ k < (T.atKey t).noSlots, ∀ i ∈ (u.emitted k).support, i.2 ∈ lines → k = slot)
    (hpartner : ∀ ν ∈ (T.atKey t).ports.usedWords, ∀ i ∈ ν.support, i.2 ∈ lines → crossing = slot)
    {ν : IdleLaw.Word} (hν : ν ∈ (T.atKey t).ports.usedWords)
    {q : BandLabel} (hq : q ∈ historyBands t u ν) (hl : q.2.2 ∈ lines) :
    q.1.getD crossing = slot := by
  rw [historyBands, Multiset.mem_add, Multiset.mem_sum] at hq
  rcases hq with ⟨k, hk, hq⟩ | hq
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hq
    exact hord k (Finset.mem_range.mp hk) i ((Finsupp.mem_toMultiset _ _).mp hi) hl
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hq
    exact hpartner ν hν i ((Finsupp.mem_toMultiset _ _).mp hi) hl

private theorem partnerWord_card {ν : IdleLaw.Word} (hν : ν ∈ (T.atKey t).ports.usedWords) :
    2 ≤ ν.toMultiset.card := by
  let P := (T.atKey t).ports
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hν
  obtain ⟨α, hα, ha⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨_, _, _, _, he⟩ := P.angleSupport j.1 α hα
  unfold PartnerPorts.Layout.encode
  simp only [Finsupp.toMultiset_add, Multiset.card_add]
  have htwo : α.toMultiset.card = 2 := by
    rw [he, Finsupp.toMultiset_add, Multiset.card_add]
    simp only [Finsupp.toMultiset_single, one_nsmul, Multiset.card_singleton]
  omega

/-- The installed partner lines occur only in the partner packet and
contain at least its two angular particles. -/
theorem partner_isolated (u : OpeningRecord (T := T) t) (a : ℕ)
    (hu : PartnerHistory.Separated (T.atKey t).ports (T.atKey t).noSlots u.emitted) :
    IsolatedHistoryGroup t (T.atKey t).ports.lines u a a := by
  let P := (T.atKey t).ports
  intro ν hν
  refine ⟨fun _ hq hline => word_groups_slot t ?_ (fun _ _ _ _ _ => rfl) hν hq hline, ?_⟩
  · exact fun k hk i hi hl => ((hu k hk i hi).2 hl).elim
  · have hsel : ((ν.toMultiset.map (fun i => ((none, i) : BandLabel))).filter
          (fun q => q.2.2 ∈ P.lines)) = ν.toMultiset.map (fun i => (none, i)) := by
      apply Multiset.filter_eq_self.mpr
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hq
      exact P.usedLines ν hν i ((Finsupp.mem_toMultiset _ _).mp hi)
    change 2 ≤ ((historyBands t u ν).filter (fun q => q.2.2 ∈ P.lines)).card
    rw [historyBands, Multiset.filter_add, hsel, Multiset.card_add, Multiset.card_map]
    have hn := partnerWord_card t hν
    omega

private theorem band_not_of_disjoint {l : ℕ} (lines : Finset ℕ) (hs : 0 < spacing s)
    (h : Disjoint (closure (ExitBands.bands d lines)) (closure (PartnerPorts.portBand d l))) :
    l ∉ lines := by
  intro hl
  have hm : IdleLaw.mass s l ∈ PartnerPorts.portBand d l := by
    rw [idlePortBand_eq_Ioo _ hs]
    exact ⟨by linarith, by linarith⟩
  have he : IdleLaw.mass s l ∈ ExitBands.bands d lines :=
    mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨hl, hm⟩⟩
  exact Set.disjoint_left.mp h (subset_closure he) (subset_closure hm)

private theorem terminal_card {u : IdleLaw.Setting} {e : Mesh u} {m : ℕ}
    {ν : IdleLaw.Word} (hm : 0 < m) (ht : IdleLaw.terminal e m ν) : 2 ≤ ν.toMultiset.card := by
  have hsize : ν.toMultiset.card = IdleLaw.terminalSize e := by
    rw [Finsupp.card_toMultiset]
    exact terminal_size ht
  rw [hsize]
  by_contra! h
  have hhalf : IdleLaw.terminalSize e / 2 = 0 := by omega
  obtain ⟨hi, a, b, _, he⟩ := ht
  let : IsEmpty (Fin (IdleLaw.terminalSize e / 2)) :=
    ⟨fun j => by have hj := j.isLt; omega⟩
  rw [he, Finset.sum_of_isEmpty, IdleLaw.index, Finsupp.sum_zero_index] at hi
  omega

/-- Under the stationary margins, terminal bands occur only in the
recorded positive-to-zero slot and contain at least two particles. -/
theorem terminal_isolated (E : Exit (T.atKey t)) (H : SortedCountDates.StationaryMargins (T := T) t)
    (u : OpeningRecord (T := T) t) (b : ℕ)
    (hu : PartnerHistory.Separated (T.atKey t).ports (T.atKey t).noSlots u.emitted) :
    IsolatedHistoryGroup t E.bands.lines u b (SortedCountDates.terminalSlot t H u) := by
  let a := SortedCountDates.terminalSlot t H u
  let M := T.atKey t
  have ht := SortedCountDates.terminalSlot_spec t H u
  let O (k : ℕ) : Multiset BandLabel := (u.emitted k).toMultiset.map (fun i => (some k, i))
  let sel := fun q : BandLabel => q.2.2 ∈ E.bands.lines
  intro ν hν
  refine ⟨fun _ hq hline => word_groups_slot t ?_ ?_ hν hq hline, ?_⟩
  · intro k hk i hi hl
    by_contra he
    have ho := other_word_ordinary t H u hu hk he hi
    exact band_not_of_disjoint M.d E.bands.lines M.ports.spacingPositive
      (E.bands.earlier (u.m k) ho (u.emitted k) (u.allowed k (by
        have hidx := u.down k
        have hpos : 0 < IdleLaw.index (u.emitted k) := by
          have hnon := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          exact (Nat.mul_pos (hu k hk i hi).1 hnon).trans_le
            (Finset.single_le_sum (f := fun j => j.2 * u.emitted k j) (fun _ _ => Nat.zero_le _) hi)
        omega)) i hi) hl
  · intro τ hτ i hi hl
    exact (band_not_of_disjoint M.d E.bands.lines M.ports.spacingPositive
      (E.bands.partner i.2 (M.ports.usedLines τ hτ i hi)) hl).elim
  · have hsel : (O a).filter sel = O a := by
      apply Multiset.filter_eq_self.mpr
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hq
      exact (terminal_word_lines t E H u ((Finsupp.mem_toMultiset _ _).mp hi)).2
    have ha : a ∈ Finset.range M.noSlots := Finset.mem_range.mpr ht.1
    have he := Finset.sum_erase_add (Finset.range M.noSlots) O ha
    change 2 ≤ (( (∑ k ∈ Finset.range M.noSlots, O k) +
      ν.toMultiset.map (fun i => (none, i))).filter sel).card
    rw [← he, Multiset.filter_add, Multiset.filter_add, hsel, Multiset.card_add, Multiset.card_add]
    have hn : 2 ≤ (O a).card := by
      unfold O
      rw [Multiset.card_map]
      exact terminal_card ht.2.1 ht.2.2.2.2
    omega

/-- The partner group's centered form vanishes between physical count
rows even when their first-crossing slots differ. -/
theorem countPartner_centered (counts : SortedCountCoverage.CountFamily T) (n : ℕ)
    (l m : Fin (counts t).n) {a b : ℕ} (ha : a < (T.atKey t).noSlots)
    (hb : b < (T.atKey t).noSlots) (j k : (T.atKey t).partnerFrame.Index) :
    physicalLinePair (T.atKey t).d x (T.atKey t).ports.lines n
      ((T.atKey t).history.vector (T.atKey t).noSlots ((counts t).result l).emitted a j)
      ((T.atKey t).history.vector (T.atKey t).noSlots ((counts t).result m).emitted b k) = 0 := by
  have hl := ((counts t).packet l).1
  have hm := ((counts t).packet m).1
  exact historyGroup_centered t n hl hm ha hb
    (partner_isolated t _ a hl) (partner_isolated t _ b hm) j k

/-- The terminal group's centered form vanishes between physical count
rows at the installed terminal bands, with the stationary margins. -/
theorem countTerminal_centered (E : Exit (T.atKey t))
    (H : SortedCountDates.StationaryMargins (T := T) t)
    (counts : SortedCountCoverage.CountFamily T) (n : ℕ)
    (l m : Fin (counts t).n) {a b : ℕ} (ha : a < (T.atKey t).noSlots)
    (hb : b < (T.atKey t).noSlots) (j k : (T.atKey t).partnerFrame.Index) :
    physicalLinePair (T.atKey t).d x E.bands.lines n
      ((T.atKey t).history.vector (T.atKey t).noSlots ((counts t).result l).emitted a j)
      ((T.atKey t).history.vector (T.atKey t).noSlots ((counts t).result m).emitted b k) = 0 := by
  have hl := ((counts t).packet l).1
  have hm := ((counts t).packet m).1
  exact historyGroup_centered t n hl hm ha hb
    (terminal_isolated t E H _ a hl) (terminal_isolated t E H _ b hm) j k

end Histories


section Reached

open QG.Recognition
open SortedSectionClock (Section)
open private view_branch view_inner_re from QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountCoverage

variable {c : Constants} {x : Realized c} {w : Field x} {F : Barrier} {f : Factors x} {J R : ℝ}
  {B : QG.Canonical.BH.System w f J F} {T : Table B}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {D : Placement Y T} {C : Chart D} {N : Link D C}

private def clippedEnergy (x : Realized c) (R : ℝ) : Op x.H :=
  x.F.energy.bounded (fun e => ((min (R ^ 5) (max 0 (e / c.mass)) : ℝ) : ℂ))

private def clippedSectionOp (R : ℝ) (t : Live B) : Section T t →L[ℂ] Section T t :=
  ((T.atKey t).join.joint.right.pull (clippedEnergy x R)).compLpL 2
    (terminalMeasure (T.atKey t).frame.μ)

/-- The canonical clipped frequency observable on a terminal section. -/
def clippedSectionMean (R : ℝ) (t : Live B) (u : Section T t) : ℝ :=
  (⟪u, clippedSectionOp R t u⟫_ℂ).re

private theorem clippedSectionOp_norm (t : Live B) (hR : 0 ≤ R) :
    ‖clippedSectionOp (T := T) R t‖ ≤ R ^ 5 := by
  let Q := (T.atKey t).join.joint.right.pull (clippedEnergy x R)
  have hcap : 0 ≤ R ^ 5 := pow_nonneg hR _
  have hpoint (e : ℝ) : ‖((min (R ^ 5) (max 0 (e / c.mass)) : ℝ) : ℂ)‖ ≤ R ^ 5 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_min hcap (le_max_left _ _))]
    exact min_le_left _ _
  have hQ : ‖Q‖ ≤ R ^ 5 := by
    refine (QG.Witness.pullNorm (T.atKey t).join.joint.right.toOperation _).trans ?_
    exact boundedNorm _ ⟨(measurable_const.min
      (measurable_const.max (measurable_id.div_const _))).complex_ofReal, _, hpoint⟩ hcap hpoint
  apply ContinuousLinearMap.opNorm_le_bound _ hcap
  intro u
  exact (Q.norm_compLp_le u).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg u))

private theorem clippedSection_reached (Z : Sorted N A i h) (t : Live B) (v : Letters.E) :
    Z.mean t v true (clippedEnergy x R) =
      clippedSectionMean R t (Z.view t (Z.state v)) := by
  let u := Z.branch t v
  let Q := clippedEnergy x R
  let U := (Z.leg t true).pull Q
  let z := Z.view t u
  have hu : Z.seen t u = u := DFunLike.congr_fun (Z.setting.1 t).2 (Z.state v)
  have hU : Z.seen t (U u) = U u := by
    rw [show Z.seen t (U u) = U (Z.seen t u) from DFunLike.congr_fun (Z.onLeg t true Q).1.eq u, hu]
  have hview : Z.view t (U u) = clippedSectionOp R t z := by
    apply Lp.ext
    filter_upwards [(Z.onLeg t true Q).2 u,
      ((T.atKey t).join.joint.right.pull Q).coeFn_compLpL z] with g hg hv
    exact hg.trans hv.symm
  change (⟪u, U u⟫_ℂ).re = _
  rw [view_inner_re Z t hu hU, hview, clippedSectionMean]
  simp only [z, u, view_branch Z t v]

private theorem clippedSectionMean_sub (t : Live B) (hR : 0 ≤ R)
    (u v : Section T t) : |clippedSectionMean R t u - clippedSectionMean R t v| ≤
    R ^ 5 * ((‖u‖ + ‖v‖) * ‖u - v‖) := by
  let Q := clippedSectionOp (T := T) R t
  let z := u - v
  have hQ (y : Section T t) : ‖Q y‖ ≤ R ^ 5 * ‖y‖ :=
    (Q.le_opNorm y).trans (mul_le_mul_of_nonneg_right (clippedSectionOp_norm t hR) (norm_nonneg y))
  change |(⟪u, Q u⟫_ℂ).re - (⟪v, Q v⟫_ℂ).re| ≤ _
  rw [← Complex.sub_re, show ⟪u, Q u⟫_ℂ - ⟪v, Q v⟫_ℂ =
    ⟪z, Q u⟫_ℂ + ⟪v, Q z⟫_ℂ by
      dsimp only [z]
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  calc
    _ ≤ (‖z‖ * (R ^ 5 * ‖u‖)) + (‖v‖ * (R ^ 5 * ‖z‖)) :=
      add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hQ u) (norm_nonneg z)))
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hQ z) (norm_nonneg v)))
    _ = _ := by change _ = R ^ 5 * ((‖u‖ + ‖v‖) * ‖z‖); ring

/-- The reached clipped read is compared with the same read on the
ideal sections. The bound retains the setting-wise section errors. -/
theorem newActual_clipped_ideal_error (Z : Sorted N A i h) (hR : 0 ≤ R)
    (v : Letters.E) (ideal : ∀ t, Section T t) :
    |newActual Z v - ∑ t ∈ Z.settings, clippedSectionMean R t (ideal t)| ≤
      R ^ 5 * ∑ t ∈ Z.settings,
        (‖Z.view t (Z.state v)‖ + ‖ideal t‖) * ‖Z.view t (Z.state v) - ideal t‖ := by
  rw [newActual, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  change |Z.mean t v true (clippedEnergy x R) - clippedSectionMean R t (ideal t)| ≤ _
  rw [clippedSection_reached Z t v]
  exact clippedSectionMean_sub t hR _ _

/-- To apply the centered comparison, supply the ideal frequency
identity after the isolated groups cancel, the remaining nonterminal
mean, and the clipping and reached comparison errors. -/
theorem newActual_error_of_centered_ideal (Z : Sorted N A i h) (hR : 0 ≤ R)
    (v : Letters.E) (ideal : ∀ t, Section T t)
    (unclipped nonterminal reachErr clipErr nonterminalErr : ℝ)
    (hreached : R ^ 5 * ∑ t ∈ Z.settings,
      (‖Z.view t (Z.state v)‖ + ‖ideal t‖) * ‖Z.view t (Z.state v) - ideal t‖ ≤ reachErr)
    (hclip : |(∑ t ∈ Z.settings, clippedSectionMean R t (ideal t)) - unclipped| ≤ clipErr)
    (hfrequency : unclipped = (∑ t ∈ Z.settings, Z.weight t v * entryPrice t T) + nonterminal)
    (hnonterminal : |nonterminal| ≤ nonterminalErr) :
    |newActual Z v - ∑ t ∈ Z.settings, Z.weight t v * entryPrice t T| ≤
      reachErr + clipErr + nonterminalErr := by
  let I := ∑ t ∈ Z.settings, clippedSectionMean R t (ideal t)
  have hr : |newActual Z v - I| ≤ reachErr :=
    (newActual_clipped_ideal_error Z hR v ideal).trans hreached
  have he : newActual Z v - (∑ t ∈ Z.settings, Z.weight t v * entryPrice t T) =
      (newActual Z v - I) + (I - unclipped) + nonterminal := by linarith
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hr hclip)) hnonterminal)

end Reached

end QG.Scalar.Evaporation.SortedCenteredFrequency
