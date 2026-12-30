import QG.Canonical.BlackHoles.MovingProduct
import Mathlib.MeasureTheory.Group.Prod

/-! The stored-frequency window of Volume V and its actual moving-cell masks. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped ENNReal BigOperators

namespace QG.Scalar.Binding.OccupiedWindow

variable {E : Type*} [NormedAddCommGroup E]

abbrev LineLp (F : Type*) [NormedAddCommGroup F] :=
  Lp F 2 (volume : Measure ℝ)

abbrev PlaneLp (F : Type*) [NormedAddCommGroup F] :=
  Lp F 2 (volume : Measure (ℝ × ℝ))

private theorem storedShear :
    MeasurePreserving (fun z : ℝ × ℝ => (z.2, z.1 - z.2)) volume volume := by
  change MeasurePreserving _ ((volume : Measure ℝ).prod volume) (volume.prod volume)
  simpa only [sub_eq_neg_add] using
    (measurePreserving_prod_neg_add_swap (volume : Measure ℝ) (volume : Measure ℝ))

private theorem storedSnd : Measure.QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) volume volume :=
  Measure.quasiMeasurePreserving_snd

private theorem mass_eq_eLpNorm_sq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} (u : Lp F 2 μ) :
    (∫⁻ z, ‖u z‖ₑ ^ 2 ∂μ) = eLpNorm u 2 μ ^ 2 := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) (Lp.aestronglyMeasurable u), eLpNorm']
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_mul_natCast]
  norm_num

private theorem mass_ne_top {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (u : Lp F 2 μ) : (∫⁻ z, ‖u z‖ₑ ^ 2 ∂μ) ≠ ∞ := by
  rw [mass_eq_eLpNorm_sq]
  exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u)

private theorem norm_sq_eq_mass {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (u : Lp F 2 μ) :
    ‖u‖ ^ 2 = (∫⁻ z, ‖u z‖ₑ ^ 2 ∂μ).toReal := by
  rw [mass_eq_eLpNorm_sq, Lp.norm_def, ENNReal.toReal_pow]

section Window

variable [InnerProductSpace ℂ E]

private def raw (g : LineLp ℂ) (h : LineLp E) (z : ℝ × ℝ) : E :=
  g (z.1 - z.2) • h z.2

private theorem raw_mass (g : LineLp ℂ) (h : LineLp E) :
    (∫⁻ z : ℝ × ℝ, ‖raw g h z‖ₑ ^ 2) =
      (∫⁻ η : ℝ, ‖h η‖ₑ ^ 2) * ∫⁻ t : ℝ, ‖g t‖ₑ ^ 2 := by
  have hh := (Lp.stronglyMeasurable h).enorm.pow_const (2 : ℕ)
  have hg := (Lp.stronglyMeasurable g).enorm.pow_const (2 : ℕ)
  let q := fun z : ℝ × ℝ => ‖h z.1‖ₑ ^ 2 * ‖g z.2‖ₑ ^ 2
  have hq : Measurable q := (hh.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    _ = ∫⁻ z : ℝ × ℝ, q (z.2, z.1 - z.2) := by
      apply lintegral_congr
      intro z
      simp only [raw, q, enorm_smul, mul_pow, mul_comm]
    _ = ∫⁻ z : ℝ × ℝ, q z := storedShear.lintegral_comp hq
    _ = _ := lintegral_prod_mul hh.aemeasurable hg.aemeasurable

private theorem raw_memLp (g : LineLp ℂ) (h : LineLp E) : MemLp (raw g h) 2 volume := by
  have hm : StronglyMeasurable (raw g h) :=
    ((Lp.stronglyMeasurable g).comp_measurable (measurable_fst.sub measurable_snd)).smul
      ((Lp.stronglyMeasurable h).comp_measurable measurable_snd)
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hm.aestronglyMeasurable, eLpNorm']
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [raw_mass]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (mass_ne_top h) (mass_ne_top g))

private def windowLinear (g : LineLp ℂ) : LineLp E →ₗ[ℂ] PlaneLp E where
  toFun h := (raw_memLp g h).toLp (raw g h)
  map_add' h k := by
    apply Lp.ext
    filter_upwards [(raw_memLp g (h + k)).coeFn_toLp, (raw_memLp g h).coeFn_toLp,
      (raw_memLp g k).coeFn_toLp,
      Lp.coeFn_add ((raw_memLp g h).toLp (raw g h)) ((raw_memLp g k).toLp (raw g k)),
      storedSnd.ae_eq_comp (Lp.coeFn_add h k)] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    change (h + k) z.2 = h z.2 + k z.2 at h₅
    simp only [raw, h₅, smul_add]
  map_smul' c h := by
    apply Lp.ext
    filter_upwards [(raw_memLp g (c • h)).coeFn_toLp, (raw_memLp g h).coeFn_toLp,
      Lp.coeFn_smul c ((raw_memLp g h).toLp (raw g h)),
      storedSnd.ae_eq_comp (Lp.coeFn_smul c h)] with z h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂]
    change (c • h) z.2 = c • h z.2 at h₄
    simp only [raw, h₄]
    exact smul_comm (g (z.1 - z.2)) c (h z.2)

/-- For a normalized Fourier window, the stored variable is an isometric
copy of the input frequency, with every Hilbert-valued spectator retained. -/
def window (g : LineLp ℂ) (hg : ‖g‖ = 1) : LineLp E →ₗᵢ[ℂ] PlaneLp E where
  toLinearMap := windowLinear g
  norm_map' h := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(raw_memLp g h).toLp (raw g h)‖ ^ 2 = ‖h‖ ^ 2
    have hmass :
        (∫⁻ z : ℝ × ℝ, ‖(raw_memLp g h).toLp (raw g h) z‖ₑ ^ 2) =
          ∫⁻ z : ℝ × ℝ, ‖raw g h z‖ₑ ^ 2 := by
      apply lintegral_congr_ae
      filter_upwards [(raw_memLp g h).coeFn_toLp] with z hz
      rw [hz]
    rw [norm_sq_eq_mass, hmass, raw_mass, ENNReal.toReal_mul, ← norm_sq_eq_mass,
      ← norm_sq_eq_mass, hg, one_pow, mul_one]

theorem window_ae (g : LineLp ℂ) (hg : ‖g‖ = 1) (h : LineLp E) :
    window g hg h =ᵐ[volume] fun z : ℝ × ℝ => g (z.1 - z.2) • h z.2 :=
  (raw_memLp g h).coeFn_toLp

end Window

/-- The canonical mask on the pair of hard and stored frequencies. -/
def goodEvent (a : Cell) : Set (ℝ × ℝ) := {z | a.good z.1 z.2}

theorem goodEvent_measurable (a : Cell) : MeasurableSet (goodEvent a) := by
  unfold goodEvent Cell.good QG.Canonical.ReleasedColumn.workingFrequencies
  exact (measurable_snd measurableSet_Ico).inter
    ((measurable_fst measurableSet_Ioo).inter ((measurable_snd measurableSet_Ioo).inter
      (measurableSet_le (measurable_fst.sub measurable_snd).abs measurable_const)))

private theorem edge_mono (a : Cell) : Monotone (edge a) := by
  intro i j hij
  unfold edge
  exact min_le_min le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (Real.rpow_nonneg (by unfold r; positivity) _)))

/-- The mesh uses half-open bands. Clipping at the upper edge may leave
empty bands and preserves disjointness. -/
theorem goodEvent_disjoint {a b : Cell} (hj : a.dyad = b.dyad) (hi : a.index ≠ b.index) :
    Disjoint (goodEvent a) (goodEvent b) := by
  have he (k : ℕ) : edge a k = edge b k := by simp only [edge, hj]
  apply Set.disjoint_left.mpr
  intro z hza hzb
  have ha : z.2 ∈ a.band := hza.1
  have hb : z.2 ∈ b.band := hzb.1
  rcases lt_or_gt_of_ne hi with hab | hba
  · have hm := edge_mono a (Nat.succ_le_of_lt hab)
    rw [he b.index] at hm
    exact ((ha.2.trans_le hm).trans_le hb.1).false
  · have hm := edge_mono b (Nat.succ_le_of_lt hba)
    rw [← he a.index] at hm
    exact ((hb.2.trans_le hm).trans_le ha.1).false

private theorem mask_memLp (a : Cell) (u : PlaneLp E) :
    MemLp ((goodEvent a).indicator u) 2 volume :=
  (Lp.memLp u).indicator (goodEvent_measurable a).nullMeasurableSet

/-- Restrict a spectral column by the literal good event of the cell. -/
def restrictGood (a : Cell) (u : PlaneLp E) : PlaneLp E :=
  (mask_memLp a u).toLp ((goodEvent a).indicator u)

theorem restrictGood_ae (a : Cell) (u : PlaneLp E) :
    restrictGood a u =ᵐ[volume] (goodEvent a).indicator u :=
  (mask_memLp a u).coeFn_toLp

theorem cellWindow_ae [InnerProductSpace ℂ E] (g : LineLp ℂ) (hg : ‖g‖ = 1)
    (h : LineLp E) (a : Cell) :
    restrictGood a (window g hg h) =ᵐ[volume]
      (goodEvent a).indicator (fun z : ℝ × ℝ => g (z.1 - z.2) • h z.2) := by
  filter_upwards [restrictGood_ae a (window g hg h), window_ae g hg h] with z h₁ h₂
  rw [h₁]
  by_cases hz : z ∈ goodEvent a
  · simpa only [indicator_of_mem hz] using h₂
  · simp only [indicator_of_notMem hz]

/-- The finite restriction budget holds on the whole plane and thus also
for the window output. The three fixed cell flags identify the mesh. -/
theorem restrictGood_budget (j : ℕ) (positive parity : Bool) (s : Finset Cell)
    (hs : ∀ a ∈ s, a.dyad = j ∧ a.positive = positive ∧ a.parity = parity) (u : PlaneLp E) :
    ∑ a ∈ s, ‖restrictGood a u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  classical
  have hapart {a b : Cell} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
      Disjoint (goodEvent a) (goodEvent b) := by
    obtain ⟨had, hap, haq⟩ := hs a ha
    obtain ⟨hbd, hbp, hbq⟩ := hs b hb
    have hd := had.trans hbd.symm
    apply goodEvent_disjoint hd
    intro hi
    exact hne (by cases a; cases b; simp_all)
  let m := fun a (z : ℝ × ℝ) => ‖(goodEvent a).indicator u z‖ₑ ^ 2
  have hm (a : Cell) : Measurable (m a) :=
    ((Lp.stronglyMeasurable u).indicator (goodEvent_measurable a)).enorm.pow_const _
  have hmass (a : Cell) :
      (∫⁻ z : ℝ × ℝ, m a z) = ∫⁻ z : ℝ × ℝ, ‖restrictGood a u z‖ₑ ^ 2 := by
    apply lintegral_congr_ae
    filter_upwards [restrictGood_ae a u] with z hz
    simp only [m, hz]
  have hp (z : ℝ × ℝ) : ∑ a ∈ s, m a z ≤ ‖u z‖ₑ ^ 2 := by
    by_cases he : ∃ a ∈ s, z ∈ goodEvent a
    · obtain ⟨a, ha, hz⟩ := he
      rw [Finset.sum_eq_single_of_mem a ha]
      · simp only [m, indicator_of_mem hz, le_refl]
      · intro b hb hba
        have hnot : z ∉ goodEvent b := fun h => (Set.disjoint_left.mp (hapart hb ha hba)) h hz
        simp [m, indicator_of_notMem hnot]
    · have hz (a : Cell) (ha : a ∈ s) : m a z = 0 := by
        have hnot : z ∉ goodEvent a := fun hz => he ⟨a, ha, hz⟩
        simp [m, indicator_of_notMem hnot]
      rw [Finset.sum_eq_zero hz]
      exact bot_le
  simp only [norm_sq_eq_mass, ← hmass]
  rw [← ENNReal.toReal_sum (fun a _ => by rw [hmass]; exact mass_ne_top (restrictGood a u)),
    ← lintegral_finsetSum s (fun a _ => hm a)]
  exact ENNReal.toReal_mono (mass_ne_top u) (lintegral_mono hp)

theorem cellWindow_budget [InnerProductSpace ℂ E] (j : ℕ) (positive parity : Bool) (s : Finset Cell)
    (hs : ∀ a ∈ s, a.dyad = j ∧ a.positive = positive ∧ a.parity = parity)
    (g : LineLp ℂ) (hg : ‖g‖ = 1) (h : LineLp E) :
    ∑ a ∈ s, ‖restrictGood a (window g hg h)‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  simpa only [LinearIsometry.norm_map] using
    restrictGood_budget j positive parity s hs (window g hg h)

end QG.Scalar.Binding.OccupiedWindow
