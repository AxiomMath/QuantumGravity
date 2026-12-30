import QG.Scalar.BlackHoles.Binding.Vacancies.ReserveVacancyLimit
import QG.Scalar.BlackHoles.Binding.Occupation.SavedSlots

/-! Selection of the actual register on compact families of switched
label-time coefficient sections. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding HighClock LineFibre analysed blockVector
open QG.Canonical.BH (HighClock LineFibre analysed blockVector)
open QG.Canonical.MovingProduct
open QG.Canonical.ReserveFibre (occupationMeasure)
open scoped Classical Topology ENNReal InnerProductSpace

namespace QG.Scalar.Binding.SavedReserveSelection

open private lowRead lowRead_contracts tends_lowRead vacancy_loss_le
  from QG.Scalar.BlackHoles.Binding.Vacancies.ReserveVacancyLimit

variable {c : Constants} (x : Realized c)

private theorem enorm_sq_eq_lintegral {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E]
    {μ : Measure T} (g : Lp E 2 μ) :
    ‖g‖ₑ ^ (2 : ℕ) = ∫⁻ a, ‖g a‖ₑ ^ (2 : ℕ) ∂μ := by
  simp only [Lp.enorm_def]
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable g))

section SectionVacancy

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

private def lowSection (t : ℝ) : Lp x.H.E 2 μ →L[ℂ] Lp (Lp ℂ 2 occupationMeasure) 2 μ :=
  (lowRead x t).compLpL 2 μ

private theorem lowSection_contracts (t : ℝ) (g : Lp x.H.E 2 μ) :
    ‖lowSection x t g‖ ≤ ‖g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(lowRead x t).coeFn_compLpL g] with a ha
  change ‖lowSection x t g a‖ ≤ ‖g a‖
  rw [show lowSection x t g a = lowRead x t (g a) from ha]
  exact lowRead_contracts x t (g a)

private theorem tends_lowSection (g : Lp x.H.E 2 μ) :
    Tendsto (fun t => lowSection x t g) (𝓝 0) (𝓝 0) := by
  let m (t : ℝ) (a : T) := ‖lowRead x t (g a)‖ₑ ^ (2 : ℕ)
  have hm : Tendsto (fun t => ∫⁻ a, m t a ∂μ) (𝓝 0) (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' (fun a => ‖g a‖ₑ ^ (2 : ℕ))
    · exact Eventually.of_forall fun t =>
        ((lowRead x t).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)).enorm.pow_const 2
    · exact Eventually.of_forall fun t => ae_of_all _ fun a =>
        pow_le_pow_left' (enorm_le_iff_norm_le.mpr (lowRead_contracts x t (g a))) 2
    · rw [← enorm_sq_eq_lintegral g]
      finiteness
    · exact ae_of_all _ fun a => by
        simpa only [m, Function.comp_def, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          (ENNReal.continuous_pow 2).continuousAt.tendsto.comp (tends_lowRead x (g a)).enorm
  have he (t : ℝ) : ‖lowSection x t g‖ₑ ^ (2 : ℕ) = ∫⁻ a, m t a ∂μ := by
    rw [enorm_sq_eq_lintegral]
    apply lintegral_congr_ae
    filter_upwards [(lowRead x t).coeFn_compLpL g] with a ha
    exact congrArg (fun v : Lp ℂ 2 occupationMeasure => ‖v‖ₑ ^ (2 : ℕ)) ha
  have hs : Tendsto (fun t => ‖lowSection x t g‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hm.congr fun t => (he t).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, sub_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hs)

private theorem uniform_lowSection {K : Set (Lp x.H.E 2 μ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun t g => lowSection x t g) (fun _ => 0) (𝓝 (0 : ℝ)) K := by
  apply QG.Recognition.compactUniform hK continuousOn_const
  intro g _
  have hg := (tends_lowSection x g).comp (tendsto_fst (f := 𝓝 (0 : ℝ)) (g := 𝓝[K] g))
  apply hg.congr_dist
  have hv : Tendsto (fun i : ℝ × Lp x.H.E 2 μ => i.2) (𝓝 (0 : ℝ) ×ˢ 𝓝[K] g) (𝓝 g) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := g)).dist hv
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa only [dist_self] using h)
  intro i
  simp only [dist_eq_norm, Function.comp_apply, ← map_sub]
  exact lowSection_contracts x i.1 (g - i.2)

/-- A single sequence of widths lies below the native widths and makes
the actual complementary register projections small on each compact set
of Hilbert-valued coefficient sections, in their original L² norms. -/
theorem exists_reserve_for_sections (H : Harmonics) (native : ℕ → ℝ) (hn : ∀ k, 0 < native k)
    (μ : ℕ → Measure T) (K : ∀ j, Set (Lp x.H.E 2 (μ j))) (hK : ∀ j, IsCompact (K j))
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ a : Body.Reserve H, (∀ k, a.δ k < native k) ∧
      ∀ j g, g ∈ K j → ‖(1 - ReservedRegister.vacancy a x j).compLp g‖ < ε j := by
  have hselect (j : ℕ) : ∃ t > (0 : ℝ), ∀ g ∈ K j, ‖lowSection x t g‖ < ε j := by
    have ht := Metric.tendstoUniformlyOn_iff.mp (uniform_lowSection x (hK j)) (ε j) (hε j)
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp ht
    have hm : d / 2 ∈ Metric.ball (0 : ℝ) d := by
      change dist (d / 2) 0 < d
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)]
      linarith
    refine ⟨d / 2, half_pos hd, ?_⟩
    simpa only [Set.mem_ofPred_eq, dist_zero_left, dist_zero_right] using hball hm
  choose t ht hbound using hselect
  have hmem (k : ℕ) : k ∈ Body.neighbours k :=
    mem_reserve_neighbours_iff.mpr ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  let cap (k : ℕ) := min (native k) ((Body.neighbours k).inf' ⟨k, hmem k⟩ t)
  have hc (k : ℕ) : 0 < cap k := lt_min (hn k) ((Finset.lt_inf'_iff _).mpr fun j _ => ht j)
  let a := reserveBelow H cap hc
  refine ⟨a, fun k => (reserveBelow_width_lt H cap hc k).trans_le (min_le_left _ _), ?_⟩
  intro j g hg
  have hcap (k : ℕ) (hk : k ∈ Body.neighbours j) : a.δ k ≤ t j := by
    have hjk := mem_reserve_neighbours_iff.mpr (mem_reserve_neighbours_iff.mp hk).symm
    exact (reserveBelow_width_lt H cap hc k).le.trans ((min_le_right _ _).trans (Finset.inf'_le t hjk))
  refine lt_of_le_of_lt ?_ (hbound j g hg)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(1 - ReservedRegister.vacancy a x j).coeFn_compLp' g,
    (lowRead x (t j)).coeFn_compLp' g] with u hu hlow
  rw [hu, show lowSection x (t j) g u = lowRead x (t j) (g u) from hlow]
  exact vacancy_loss_le x a j hcap (g u)

end SectionVacancy

/-- The original integer mass label, natural fraction label, and clock time. -/
abbrev SlotIndex := (ℤ × ℕ) × ℝ

/-- Counting measure on both labels and Lebesgue measure after the exact
delay switch of `slotMissed`. -/
def sectionMeasure (s : Schedule) (j : ℕ) : Measure SlotIndex :=
  Measure.count.prod (volume.restrict {u | 3 * Δ s j < clockSpeed s j * u})

section PhysicalSection

variable {x} {f : Factors x} {J : ℝ}

/-- The physical analysis coefficient, zero on the labels excluded by the
canonical missed-slot sum. -/
def switchedSection (clock : HighClock x f J) (Z : ℝ → Spectrum x.H) (j : ℕ)
    (y : ℝ → x.H.E) (a : SlotIndex) : x.H.E :=
  let b := (a.1.1 : ℝ) * weight clock.s j
  let z := (a.1.2 : ℝ) * clock.s.ζ j
  if 0 < b ∧ z ≤ 1 / 8 then analysed clock Z j b z y a.2 else 0

/-- The full canonical missed-slot reading is the squared L² norm of the
complementary projection of the actual switched section. -/
theorem slotMissed_eq_section_norm (clock : HighClock x f J) (Z : ℝ → Spectrum x.H)
    (j : ℕ) (Q : Op x.H) (y : ℝ → x.H.E) (g : Lp x.H.E 2 (sectionMeasure clock.s j))
    (hg : g =ᵐ[sectionMeasure clock.s j] switchedSection clock Z j y) :
    slotMissed clock Z j Q y = ‖(1 - Q).compLp g‖ₑ ^ (2 : ℕ) := by
  let μ := sectionMeasure clock.s j
  let d := (1 - Q).compLp g
  let G (a : SlotIndex) := ENNReal.ofReal (‖(1 - Q) (switchedSection clock Z j y a)‖ ^ 2)
  have he : (fun a => ‖d a‖ₑ ^ (2 : ℕ)) =ᵐ[μ] G := by
    filter_upwards [(1 - Q).coeFn_compLp' g, hg] with a ha hga
    rw [show d a = (1 - Q) (g a) from ha, hga]
    simp only [G, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hG := ((Lp.aestronglyMeasurable d).enorm.pow_const 2).congr he
  rw [enorm_sq_eq_lintegral, lintegral_congr_ae he]
  change slotMissed clock Z j Q y = ∫⁻ a, G a ∂μ
  exact (by
    rw [show μ = Measure.count.prod (volume.restrict {u | 3 * Δ clock.s j < clockSpeed clock.s j * u})
        from rfl, lintegral_prod _ hG, lintegral_count]
    unfold slotMissed
    apply tsum_congr
    intro p
    dsimp only [G, switchedSection]
    split_ifs with hp
    · rfl
    · simp)

private abbrev letterBasis := EuclideanSpace.basisFun (Fin 3) ℂ

private theorem switchedSection_sum (clock : HighClock x f J) (Z : ℝ → Spectrum x.H) (j : ℕ)
    (y : Fin 3 → ℝ → x.H.E) (v : Letters.E) (a : SlotIndex) :
    switchedSection clock Z j (fun t => ∑ k, ⟪letterBasis k, v⟫_ℂ • y k t) a =
      ∑ k, ⟪letterBasis k, v⟫_ℂ • switchedSection clock Z j (y k) a := by
  dsimp only [switchedSection]
  split_ifs
  · unfold analysed
    simp only [map_sum, map_smul, Finset.smul_sum, smul_comm (Real.sqrt _)]
  · simp

/-- Summation on the switched L² representatives controls every unit-ball
combination without extra measurability outside the physical slot window. -/
theorem slotMissed_sum_le_of_sections (clock : HighClock x f J) (Z : ℝ → Spectrum x.H)
    (j : ℕ) (Q : Op x.H) (y : Fin 3 → ℝ → x.H.E) (v : Letters.E) (hv : ‖v‖ ≤ 1)
    (g : Fin 3 → Lp x.H.E 2 (sectionMeasure clock.s j))
    (hg : ∀ k, g k =ᵐ[sectionMeasure clock.s j] switchedSection clock Z j (y k)) :
    slotMissed clock Z j Q (fun t => ∑ k, ⟪letterBasis k, v⟫_ℂ • y k t) ≤
      ∑ k, slotMissed clock Z j Q (y k) := by
  let μ := sectionMeasure clock.s j
  let Y (t : ℝ) := ∑ k, ⟪letterBasis k, v⟫_ℂ • y k t
  let G : Lp x.H.E 2 μ := ∑ k, ⟪letterBasis k, v⟫_ℂ • g k
  have hG : G =ᵐ[μ] switchedSection clock Z j Y := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k => ⟪letterBasis k, v⟫_ℂ • g k),
      ae_all_iff.mpr fun k => (Lp.coeFn_smul ⟪letterBasis k, v⟫_ℂ (g k)).trans ((hg k).const_smul _)]
      with a ha hc
    rw [show G a = _ from ha, switchedSection_sum]
    simp only [Finset.sum_apply, hc, Pi.smul_apply]
  let D := (1 - Q).compLp G
  let d (k : Fin 3) := (1 - Q).compLp (g k)
  let loss (k : Fin 3) (a : SlotIndex) := ‖d k a‖ₑ ^ (2 : ℕ)
  change slotMissed clock Z j Q Y ≤ _
  rw [slotMissed_eq_section_norm clock Z j Q Y G hG]
  simp_rw [slotMissed_eq_section_norm clock Z j Q (y _) (g _) (hg _), enorm_sq_eq_lintegral]
  change (∫⁻ a, ‖D a‖ₑ ^ (2 : ℕ) ∂μ) ≤ ∑ k, ∫⁻ a, loss k a ∂μ
  rw [← lintegral_finsetSum' (f := loss) Finset.univ
    (fun k _ => (Lp.aestronglyMeasurable (d k)).enorm.pow_const 2)]
  apply lintegral_mono_ae
  filter_upwards [((1 - Q).coeFn_compLp' G).trans (hG.fun_comp fun w => (1 - Q) w),
    ae_all_iff.mpr fun k => ((1 - Q).coeFn_compLp' (g k)).trans ((hg k).fun_comp fun w => (1 - Q) w)]
    with a ha hc
  change ‖D a‖ₑ ^ (2 : ℕ) ≤ ∑ k, ‖d k a‖ₑ ^ (2 : ℕ)
  rw [show D a = (1 - Q) (switchedSection clock Z j Y a) from ha]
  simp_rw [show ∀ k, d k a = (1 - Q) (switchedSection clock Z j (y k) a) from hc]
  dsimp only [switchedSection]
  split_ifs
  · simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (slotTerm_sum_le clock Z j Q _ _ y v hv a.2)
  · simp

end PhysicalSection

private def dyadTolerance (j : ℕ) : ℝ := (r j ^ (2 : ℕ)) ^ (-(j : ℝ) / 2)

private theorem dyadTolerance_pos (j : ℕ) : 0 < dyadTolerance j := by
  unfold dyadTolerance r
  positivity

private theorem eventually_active_ge (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → n ≤ j := by
  filter_upwards [eventually_ge_atTop (4 * r n + 1)] with R hR j hj
  by_contra! hnj
  have hrj : r j ≤ r n := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnj.le
  linarith [hj.1]

private theorem eventually_dyadTolerance_sq_le (q : ℝ) (hq : 0 < q) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → dyadTolerance j ^ 2 ≤ R ^ (-q) := by
  let n := max 2 ⌈q⌉₊
  have hn : q ≤ (n : ℝ) := (Nat.le_ceil q).trans (by exact_mod_cast le_max_right 2 ⌈q⌉₊)
  filter_upwards [eventually_active_ge n] with R hR j hj
  have hjn := hR j hj
  have hj2 : 2 ≤ j := (le_max_left _ _).trans hjn
  have hrj : 4 ≤ r j := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj2
    simpa only [r, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using h
  have hpos : 0 < R := by linarith [hj.2]
  have hsq : R ≤ r j ^ 2 := by nlinarith [hj.1]
  have hqj : q ≤ (j : ℝ) := hn.trans (by exact_mod_cast hjn)
  calc
    dyadTolerance j ^ 2 = (r j ^ (2 : ℕ)) ^ (-(j : ℝ)) := by
      unfold dyadTolerance
      rw [← Real.rpow_two ((r j ^ (2 : ℕ)) ^ (-(j : ℝ) / 2)),
        ← Real.rpow_mul (by positivity : 0 ≤ r j ^ (2 : ℕ))]
      congr 1
      ring
    _ ≤ (r j ^ (2 : ℕ)) ^ (-q) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith) (neg_le_neg hqj)
    _ ≤ R ^ (-q) := Real.rpow_le_rpow_of_nonpos hpos hsq (neg_nonpos.mpr hq.le)

section Occupied

variable {x} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F}

/-- At a fixed dyad, compactness is required only for the actual switched
L² sections of the three occupied letters, at the three canonical dates.
The family uses neither a reserve nor a target exponent. -/
structure CompactSections (A : QG.Canonical.BH.Occupation B) where
  family : ∀ j, Set (Lp x.H.E 2 (sectionMeasure B.clock.s j))
  isCompact : ∀ j, IsCompact (family j)
  columns : ∀ R (h : R ≥ A.first) i
    (t : ℝ), t ∈ ({QG.Canonical.BH.startTime B R, Body.mark false * R ^ 3,
        Body.mark true * R ^ 3} : Set ℝ) → ∀ j, B.clock.s.floor ≤ j → active R j → ∀ k : Fin 3,
      ∃ (y : ℝ → x.H.E) (g : Lp x.H.E 2 (sectionMeasure B.clock.s j)),
        LineFibre B.clock j (blockVector B.clock j ((A.cols i R h).atTime t (ket k))) y ∧
        g ∈ family j ∧ g =ᵐ[sectionMeasure B.clock.s j] switchedSection B.clock B.Y.Z j y

/-- A bounded exact section read also transfers compactness from the
occupied physical columns before the clock analysis. -/
def CompactSections.of_read (A : QG.Canonical.BH.Occupation B)
    (read : ∀ j, x.H.E →L[ℂ] Lp x.H.E 2 (sectionMeasure B.clock.s j))
    (hRead : ∀ j, B.clock.s.floor ≤ j → ∀ v, ∃ y : ℝ → x.H.E,
      LineFibre B.clock j (blockVector B.clock j v) y ∧
      read j v =ᵐ[sectionMeasure B.clock.s j] switchedSection B.clock B.Y.Z j y)
    (K : ℕ → Set x.H.E) (hK : ∀ j, IsCompact (K j))
    (hColumns : ∀ R (h : R ≥ A.first) i
      (t : ℝ), t ∈ ({QG.Canonical.BH.startTime B R, Body.mark false * R ^ 3,
        Body.mark true * R ^ 3} : Set ℝ) → ∀ j, B.clock.s.floor ≤ j → active R j → ∀ k : Fin 3,
      (A.cols i R h).atTime t (ket k) ∈ K j) : CompactSections A where
  family j := read j '' K j
  isCompact j := (hK j).image (read j).continuous
  columns R h i t ht j hFloor hj k := by
    let v := (A.cols i R h).atTime t (ket k)
    obtain ⟨y, hy, hEq⟩ := hRead j hFloor v
    exact ⟨y, read j v, hy, mem_image_of_mem (read j) (hColumns R h i t ht j hFloor hj k), hEq⟩

/-- The original register selected below the native widths satisfies the
canonical saved-slot assertion, simultaneously in all prescribed dyads,
dates, and occupied unit-ball inputs. -/
theorem exists_reserve_and_saved (A : QG.Canonical.BH.Occupation B)
    (D : CompactSections A) (native : ℕ → ℝ) (hn : ∀ j, 0 < native j) :
    ∃ a : Body.Reserve B.H, (∀ j, a.δ j < native j) ∧ QG.Canonical.BH.Body.saved A a := by
  obtain ⟨a, hnative, hsmall⟩ := exists_reserve_for_sections x B.H native hn
    (sectionMeasure B.clock.s) D.family D.isCompact dyadTolerance dyadTolerance_pos
  let S := ReservedRegister.registerMap a x
  refine ⟨a, hnative, S, ?_⟩
  intro q hq
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_active_ge B.clock.s.floor,
    eventually_dyadTolerance_sq_le (q+1) (by linarith)] with R hR hFloor hD
  intro h i v hv t ht j hj
  choose y g hy hg hread using D.columns R h i t ht j (hFloor j hj) hj
  have hLoss (k : Fin 3) : slotMissed B.clock B.Y.Z j (S.Q j) (y k) ≤ ENNReal.ofReal (R ^ (-(q+1))) := by
    rw [slotMissed_eq_section_norm B.clock B.Y.Z j (S.Q j) (y k) (g k) (hread k),
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact (pow_le_pow_left₀ (norm_nonneg _) (hsmall j (g k) (hg k)).le 2).trans (hD j hj)
  refine ⟨fun u => ∑ k, ⟪letterBasis k, v⟫_ℂ • y k u,
    occupied_lineFibre B.clock j ((A.cols i R h).atTime t) v y hy, ?_⟩
  have hRpos : 0 < R := by linarith
  calc
    _ ≤ ∑ k, slotMissed B.clock B.Y.Z j (S.Q j) (y k) :=
      slotMissed_sum_le_of_sections B.clock B.Y.Z j (S.Q j) y v hv g hread
    _ ≤ ∑ _ : Fin 3, ENNReal.ofReal (R ^ (-(q+1))) := Finset.sum_le_sum fun k _ => hLoss k
    _ = ENNReal.ofReal (3 * R ^ (-(q+1))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_nsmul]
      simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show -(q+1) = -q - 1 by ring, Real.rpow_sub hRpos, Real.rpow_one]
      calc
        3 * (R ^ (-q) / R) = (3 / R) * R ^ (-q) := by ring
        _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hRpos.le _) ((div_le_one hRpos).mpr hR)

end Occupied

end QG.Scalar.Binding.SavedReserveSelection
