import QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh
import QG.Scalar.BlackHoles.Barriers.RadialWaves.MonopoleComparison

/-! Exponential decay of the stationary zero-word trace on the original
main and rounded low oscillator lists. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators ENNReal Topology

namespace QG.Scalar.Microscopic

open private spacing_mul_mass from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh
open private conditional_integrable from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceComparison
open private lowOscillator from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLists

private def stationaryBinGrid (ω a b : ℝ) : Finset ℕ := Finset.Icc ⌈a / ω⌉₊ ⌊b / ω⌋₊

private theorem stationaryBinGrid_bounds {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a)
    (hab : a ≤ b) {j : ℕ} (hj : j ∈ stationaryBinGrid ω a b) :
    0 < j ∧ (j : ℝ) * ω ∈ Icc a b := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
  have hl := (Nat.le_ceil (a / ω)).trans (Nat.cast_le.mpr hlo)
  have hu := (Nat.cast_le.mpr hhi).trans (Nat.floor_le (div_nonneg (ha.le.trans hab) hω.le))
  have hl' := (div_le_iff₀ hω).mp hl
  have hj₀ : (0 : ℝ) < j := by
    by_contra! hz
    exact ha.not_ge (hl'.trans (mul_nonpos_of_nonpos_of_nonneg hz hω.le))
  exact ⟨Nat.cast_pos.mp hj₀, hl', (le_div_iff₀ hω).mp hu⟩

private theorem stationaryBinGrid_card {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a)
    (hwidth : 2 * ω ≤ b - a) :
    (b - a) / (2 * ω) ≤ ((stationaryBinGrid ω a b).card : ℝ) := by
  have hb : 0 < b := by linarith
  have hceil := Nat.ceil_lt_add_one (div_nonneg ha.le hω.le)
  have hfloor := Nat.lt_floor_add_one (b / ω)
  have hlarge : 2 ≤ b / ω - a / ω := by
    rw [← sub_div, le_div_iff₀ hω]
    exact hwidth
  have hsub : ⌈a / ω⌉₊ ≤ ⌊b / ω⌋₊ + 1 := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [hceil, hfloor, hlarge]
  rw [stationaryBinGrid, Nat.card_Icc, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one]
  rw [show (b - a) / (2 * ω) = (b / ω - a / ω) / 2 by field_simp]
  linarith only [hceil, hfloor, hlarge]

variable {s : IdleLaw.Setting} {d : Mesh s}

/-- A linearly large subset of the literal monopole bins in both ordinary
regimes. The width condition is on the actual main band. The low range uses
the original rounded list and retains distinct images of its temperature grid. -/
theorem stationaryList_monopole_subset (D : Allocation d) (hR : 0 < s.2.1)
    (hL : 0 < length₂ s) {w H : ℝ} (hw : 0 < w) (hH : d.high ≤ H)
    (hwidth : w ≤ d.high - d.low)
    (hstep : 2 * (2 * Real.pi / length₂ s) ≤ min w (1 / 10))
    {m : ℕ} (hr : main d m ∨ lowRange d m) :
    ∃ J : Finset Bin, J ⊆ D.I m ∧
      (min w (1 / 10) / (4 * Real.pi)) * length₂ s ≤ (J.card : ℝ) ∧
      ∀ i ∈ J, i.1 = monopole ∧
        IdleLaw.mass s m * IdleLaw.mass s i.2 ≤ max (2 * H) (1 / 4) := by
  let ω := 2 * Real.pi / length₂ s
  let E := IdleLaw.mass s m
  let z := E * spacing s
  let η := min w (1 / 10)
  have hω : 0 < ω := by positivity
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hL)
  have hunit : s.2.1 * spacing s = ω := spacing_mul_mass hR hL
  have hη : 0 < η := lt_min hw (by norm_num)
  have he : η / (2 * ω) = (η / (4 * Real.pi)) * length₂ s := by
    dsimp [ω]
    field_simp
    ring
  rcases hr with hm | hm
  · let P := stationaryBinGrid ω d.low d.high
    let f (j : ℕ) : Bin := (monopole, j)
    refine ⟨P.image f, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hj₀, hjBand⟩ := stationaryBinGrid_bounds hω d.allowed.2.1 d.allowed.2.2.1.le hj
      apply (D.bands m (f j)).mpr
      refine ⟨hj₀, ?_⟩
      rw [ite_eq_left hm]
      change monopole ∈ d.list ∧ s.2.1 * IdleLaw.mass s j ∈ Icc d.low d.high
      rw [IdleLaw.mass, mul_left_comm, hunit]
      exact ⟨d.allowed.1.1, hjBand⟩
    · have hcard : (P.image f).card = P.card :=
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      rw [hcard, ← he]
      exact (div_le_div_of_nonneg_right ((min_le_left _ _).trans hwidth) (by positivity)).trans
        (stationaryBinGrid_card hω d.allowed.2.1
          ((hstep.trans (min_le_left _ _)).trans hwidth))
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have hjBand := (stationaryBinGrid_bounds hω d.allowed.2.1 d.allowed.2.2.1.le hj).2
      refine ⟨rfl, ?_⟩
      change E * IdleLaw.mass s j ≤ _
      calc
        _ ≤ (2 * s.2.1) * IdleLaw.mass s j :=
          mul_le_mul_of_nonneg_right hm.2 (mul_nonneg (Nat.cast_nonneg _) hs.le)
        _ = 2 * ((j : ℝ) * ω) := by rw [IdleLaw.mass, ← hunit]; ring
        _ ≤ 2 * H := mul_le_mul_of_nonneg_left (hjBand.2.trans hH) (by norm_num)
        _ ≤ _ := le_max_left _ _
  · let P := stationaryBinGrid ω (1 / 10) (1 / 5)
    let f := lowOscillator (s := s) m
    have hE : 0 < E := (mul_pos (zero_lt_one.trans d.allowed.2.2.2.2.2.2.1)
      (Real.sqrt_pos.mpr hL)).trans hm.1
    have hz : 0 < z := mul_pos hE hs
    have hnmain : ¬main d m := fun h => hm.2.not_ge h.1
    have hhalf : E ≤ s.2.1 / 2 := hm.2.le.trans (by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using
        mul_le_mul_of_nonneg_right d.allowed.2.2.2.1.2.le hR.le)
    have hzω : z ≤ ω / 2 := calc
      _ ≤ (s.2.1 / 2) * spacing s := mul_le_mul_of_nonneg_right hhalf hs.le
      _ = _ := by rw [div_mul_eq_mul_div, hunit]
    have hzsmall : z ≤ 1 / 10 := by
      have h := hstep.trans (min_le_right w (1 / 10))
      linarith only [hzω, h]
    have hround (n : ℕ) :
        |((f n).2 : ℝ) - (n : ℝ) * ω / z| ≤ 1 / 2 := by
      simpa only [f, lowOscillator, ω, z, E, ← mul_div_assoc, mul_assoc] using
        QG.Scalar.Records.nearest ((n : ℝ) * ω / z)
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hω.le) hz.le)
    have hround' (n : ℕ) :
        -(1 / 2) * z ≤ ((f n).2 : ℝ) * z - (n : ℝ) * ω ∧
          ((f n).2 : ℝ) * z - (n : ℝ) * ω ≤ (1 / 2) * z := by
      obtain ⟨hl, hu⟩ := abs_le.mp (hround n)
      have hl' := mul_le_mul_of_nonneg_right hl hz.le
      have hu' := mul_le_mul_of_nonneg_right hu hz.le
      rw [sub_mul, div_mul_cancel₀ _ hz.ne'] at hl' hu'
      exact ⟨hl', hu'⟩
    have hgap (n n' : ℕ) (hlt : n < n') : f n ≠ f n' := by
      intro heq
      have hj := congrArg Prod.snd heq
      have hlow := (hround' n').1
      have hhigh := (hround' n).2
      rw [← hj] at hlow
      have hab : ((n : ℝ) + 1) ≤ n' := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hjgap := mul_le_mul_of_nonneg_right hab hω.le
      rw [add_mul, one_mul] at hjgap
      linarith only [hhigh, hlow, hjgap, hzω, hω]
    have hinj : Function.Injective f := fun n n' hh => by
      rcases lt_trichotomy n n' with h | h | h
      · exact (hgap n n' h hh).elim
      · exact h
      · exact (hgap n' n h hh.symm).elim
    refine ⟨P.image f, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      have hnBand := (stationaryBinGrid_bounds hω (by norm_num) (by norm_num) hn).2
      have hj₀ : (0 : ℝ) < (f n).2 := by
        by_contra! hj
        have h := mul_nonpos_of_nonpos_of_nonneg hj hz.le
        linarith only [(hround' n).1, h, hnBand.1, hzsmall]
      refine (D.bands m (f n)).mpr ⟨Nat.cast_pos.mp hj₀, ?_⟩
      rw [ite_eq_right hnmain]
      refine ⟨hm, rfl, n, ?_, ?_⟩
      · have he' : (n : ℝ) * 2 * Real.pi / length₂ s = (n : ℝ) * ω := by unfold ω; ring
        rw [he']
        convert hnBand using 1
        norm_num
      · simp only [f, lowOscillator, mul_assoc]
    · have hcard : (P.image f).card = P.card := Finset.card_image_of_injective _ hinj
      rw [hcard, ← he]
      exact (div_le_div_of_nonneg_right (show η ≤ (1 / 5 : ℝ) - 1 / 10 by
        linarith only [show η ≤ 1 / 10 from min_le_right w (1 / 10)]) (by positivity)).trans
        (stationaryBinGrid_card hω (by norm_num) (by
          linarith only [hstep.trans (min_le_right w (1 / 10))]))
    · intro i hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      have hnBand := (stationaryBinGrid_bounds hω (by norm_num) (by norm_num) hn).2
      refine ⟨rfl, ?_⟩
      change E * IdleLaw.mass s (f n).2 ≤ _
      rw [show E * IdleLaw.mass s (f n).2 = ((f n).2 : ℝ) * z by unfold IdleLaw.mass z; ring]
      exact (show ((f n).2 : ℝ) * z ≤ 1 / 4 by
        linarith only [(hround' n).2, hnBand.2, hzsmall]).trans (le_max_right _ _)

variable {F : Barrier} (g : Gates F d)

private def zeroVacuumFactor (m : ℕ) (u : ℝ) (i : Bin) : ℝ :=
  (1 + Γ F i.1.type i.1.degree (IdleLaw.mass s m * IdleLaw.mass s i.2) /
    (Real.exp (u * IdleLaw.mass s i.2) - 1))⁻¹

private theorem zeroConditional_product (m : ℕ) {u : ℝ} (hu : 0 < u) :
    conditional g m u 0 = ∏ i ∈ g.slots.I m, zeroVacuumFactor (s := s) (F := F) m u i := by
  unfold conditional
  simp [hu.not_ge, IdleLaw.part, zeroVacuumFactor, one_div]

private def zeroMonopoleFloor (δ : ℝ) : ℝ := 16 * δ ^ 2 / (1 + 16 * δ ^ 2)

/-- A uniform positive lower bound on a transmitting monopole's mean occupancy
on the central inverse-temperature window when its scaled frequency is in `[δ,U]`. -/
def stationaryZeroMeanFloor (δ U : ℝ) : ℝ :=
  zeroMonopoleFloor δ / (Real.exp (12 * Real.pi * U) - 1)

private theorem stationaryZeroMeanFloor_pos {δ U : ℝ} (hδ : 0 < δ) (hU : 0 < U) :
    0 < stationaryZeroMeanFloor δ U := by
  unfold stationaryZeroMeanFloor zeroMonopoleFloor
  exact div_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

private theorem zeroConditional_le_on_window (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {δ U u : ℝ} (hδ : 0 < δ) (hU : 0 < U)
    (hu : u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m))
    (J : Finset Bin) (hJ : J ⊆ g.slots.I m)
    (hdata : ∀ i ∈ J, i.1 = monopole ∧
      IdleLaw.mass s m * IdleLaw.mass s i.2 ∈ Icc δ U) :
    conditional g m u 0 ≤
      Real.exp (-(J.card : ℝ) * Real.log (1 + stationaryZeroMeanFloor δ U)) := by
  let E := IdleLaw.mass s m
  let κ := stationaryZeroMeanFloor δ U
  let V := zeroVacuumFactor (s := s) (F := F) m u
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr hm) hs
  have hr := d.allowed.2.2.2.2.1
  have hu₀ : 0 < u := (mul_pos hr.1 hE).trans hu.1
  have hκ : 0 < κ := stationaryZeroMeanFloor_pos hδ hU
  have hω (i : Bin) (hi : i ∈ g.slots.I m) : 0 < IdleLaw.mass s i.2 :=
    mul_pos (Nat.cast_pos.mpr ((g.slots.bands m i).mp hi).1) hs
  have hden (i : Bin) (hi : i ∈ g.slots.I m) : 0 < Real.exp (u * IdleLaw.mass s i.2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hu₀ (hω i hi)))
  have hT (i : Bin) (hi : i ∈ g.slots.I m) :
      0 ≤ Γ F i.1.type i.1.degree (E * IdleLaw.mass s i.2) :=
    (QG.Scalar.Barriers.transmission_bounds F i.1.high (mul_pos hE (hω i hi))).1.le
  have hV (i : Bin) (hi : i ∈ g.slots.I m) : V i ∈ Icc 0 1 := by
    have hn := div_nonneg (hT i hi) (hden i hi).le
    exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith only [hn])⟩
  have hl (i : Bin) (hi : i ∈ J) : V i ≤ (1 + κ)⁻¹ := by
    obtain ⟨hmono, hz⟩ := hdata i hi
    have hpos : 0 < E * IdleLaw.mass s i.2 := hδ.trans_le hz.1
    have htrans : zeroMonopoleFloor δ ≤ Γ F i.1.type i.1.degree (E * IdleLaw.mass s i.2) := by
      rw [hmono]
      refine (show zeroMonopoleFloor δ ≤
        16 * (E * IdleLaw.mass s i.2) ^ 2 / (1 + 16 * (E * IdleLaw.mass s i.2) ^ 2) from ?_).trans
        (QG.Scalar.Barriers.gamma_monopole_static F hpos)
      unfold zeroMonopoleFloor
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_le_pow_left₀ hδ.le hz.1 2]
    have harg : u * IdleLaw.mass s i.2 ≤ 12 * Real.pi * U := calc
      _ ≤ (3 * d.rate * E) * IdleLaw.mass s i.2 :=
        mul_le_mul_of_nonneg_right hu.2.le (hω i (hJ hi)).le
      _ = (3 * d.rate) * (E * IdleLaw.mass s i.2) := by ring
      _ ≤ (12 * Real.pi) * U := mul_le_mul (by linarith [hr.2]) hz.2 hpos.le (by positivity)
    have hden' : Real.exp (u * IdleLaw.mass s i.2) - 1 ≤ Real.exp (12 * Real.pi * U) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr harg) _
    have hn : κ ≤ Γ F i.1.type i.1.degree (E * IdleLaw.mass s i.2) /
        (Real.exp (u * IdleLaw.mass s i.2) - 1) :=
      (div_le_div_of_nonneg_left (by unfold zeroMonopoleFloor; positivity)
        (hden i (hJ hi)) hden').trans (div_le_div_of_nonneg_right htrans (hden i (hJ hi)).le)
    exact inv_anti₀ (by positivity) (by linarith only [hn])
  rw [zeroConditional_product g m hu₀]
  change (∏ i ∈ g.slots.I m, V i) ≤ _
  calc
    _ ≤ ∏ i ∈ J, V i := Finset.prod_le_prod_of_subset_of_le_one₀ hJ
      (fun i hi => (hV i hi).1) (fun i hi _ => (hV i hi).2)
    _ ≤ ∏ _i ∈ J, (1 + κ)⁻¹ := Finset.prod_le_prod₀ (fun i hi => (hV i (hJ hi)).1) hl
    _ = _ := by
      rw [Finset.prod_const, inv_pow]
      conv_lhs => rw [← Real.exp_log (show 0 < 1 + κ by positivity), ← Real.exp_nat_mul, ← Real.exp_neg]
      rw [neg_mul]

private theorem zeroConditional_le_one (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    conditional g m u 0 ≤ 1 := by
  have h := ENNReal.le_tsum (f := fun β => ENNReal.ofReal (conditional g m u β)) 0
  rw [conditional_ofReal_tsum_one g hs hm u] at h
  simpa only [ENNReal.toReal_one, ENNReal.toReal_ofReal (conditional_nonneg g hs hm u 0)] using
    ENNReal.toReal_mono ENNReal.one_ne_top h

private theorem gaussianZeroWordMass_le (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {c : ℝ} (hwindow : ∀ u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m),
      conditional g m u 0 ≤ c) (hc : 0 ≤ c) :
    gaussianWordMass g m 0 ≤ c + 2 * Real.exp (-(d.rate * IdleLaw.mass s m ^ 2 / 4)) := by
  let E := IdleLaw.mass s m
  let μ := cavityGaussianLaw d.rate E
  let W := Ioo (d.rate * E) (3 * d.rate * E)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (gaussianReal (2 * d.rate * E) (Real.toNNReal (2 * d.rate))))
  have hf := conditional_integrable g hs hm 0
  have hW : MeasurableSet W := measurableSet_Ioo
  have hi : (∫ u in W, conditional g m u 0 ∂μ) ≤ c := calc
    _ ≤ ∫ _ in W, c ∂μ := by
      apply integral_mono_ae hf.integrableOn (integrable_const _)
      filter_upwards [ae_restrict_mem (μ := μ) hW] with u hu
      exact hwindow u hu
    _ ≤ _ := by
      rw [setIntegral_const, smul_eq_mul]
      simpa using mul_le_mul_of_nonneg_right (measureReal_le_one (μ := μ) (s := W)) hc
  have ho : (∫ u in Wᶜ, conditional g m u 0 ∂μ) ≤
      2 * Real.exp (-(d.rate * E ^ 2 / 4)) := calc
    _ ≤ ∫ _ in Wᶜ, (1 : ℝ) ∂μ :=
      integral_mono_ae hf.integrableOn (integrable_const _) (ae_of_all _ (zeroConditional_le_one g hs hm))
    _ ≤ _ := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact cavityGaussianLaw_window_tail d.allowed.2.2.2.2.1.1
        (mul_nonneg (Nat.cast_nonneg _) hs.le)
  rw [gaussianWordMass, ← integral_add_compl hW hf]
  exact add_le_add hi ho

/-- The original transition at the zero word, using a supplied trace
comparison and literal selected monopoles in the cavity list. -/
theorem stationaryTransition_zero_of_monopole_subset (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {δ U ε : ℝ} (hδ : 0 < δ) (hU : 0 < U) (hε : 0 ≤ ε) (htrace : traceLaw g m ε)
    (J : Finset Bin) (hJ : J ⊆ g.slots.I m)
    (hdata : ∀ i ∈ J, i.1 = monopole ∧
      IdleLaw.mass s m * IdleLaw.mass s i.2 ∈ Icc δ U) :
    transition g m 0 ≤ Real.exp (-(J.card : ℝ) * Real.log (1 + stationaryZeroMeanFloor δ U)) +
      2 * Real.exp (-(d.rate * IdleLaw.mass s m ^ 2 / 4)) + 2 * ε := by
  have ht := htrace
  unfold traceLaw at ht
  simp_rw [← gaussianWordMass_eq_canonical] at ht
  have hzero := (ENNReal.le_tsum
    (f := fun ν => ENNReal.ofReal |transition g m ν - gaussianWordMass g m ν|) 0).trans ht
  have habs := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ 2 * ε by positivity)).mp hzero
  have hg := gaussianZeroWordMass_le g hs hm
    (fun _ hu => zeroConditional_le_on_window g hs hm hδ hU hu J hJ hdata) (Real.exp_nonneg _)
  linarith only [habs, le_abs_self (transition g m 0 - gaussianWordMass g m 0), hg]

/-- Uniform exponential decay of the actual stationary zero-word trace.
The lower low-range edge is the original `d.C * sqrt (length₂ s)`. The
constant (C₀) supplies the existing trace comparison. The width lower
bound fixes the main band's geometry uniformly across meshes. -/
theorem stationaryTransition_zero_uniform_largeMass
    (ρ a x₀ H K w : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hw : 0 < w) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ M₀ c : ℝ, 0 < c ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
        w ≤ d.high - d.low → C₀ ≤ d.C → d.C ≤ Cmax →
        ∀ {F : Barrier} (g : Gates F d) (m : ℕ), main d m ∨ lowRange d m →
          transition g m 0 ≤ Real.exp (-c * length₂ s) := by
  obtain ⟨C₀, hTrace⟩ := stationaryTrace_uniform_largeMass ρ a x₀ H K hρ ha hx₀ hH hK
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨Mtrace, hTrace⟩ := hTrace Cmax
  let η := min w (1 / 10)
  let β := η / (4 * Real.pi)
  let δ := min (x₀ * a) (1 / 20)
  let U := max (2 * H) (1 / 4)
  let κ := stationaryZeroMeanFloor δ U
  let b := Real.log (1 + κ)
  let c := min (β * b) (min (ρ / 4) Cmax⁻¹)
  have hη : 0 < η := lt_min hw (by norm_num)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hδ : 0 < δ := lt_min (mul_pos hx₀ ha) (by norm_num)
  have hU : 0 < U := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (le_max_right _ _)
  have hκ : 0 < κ := stationaryZeroMeanFloor_pos hδ hU
  have hb : 0 < b := Real.log_pos (by linarith only [hκ])
  have hc : 0 < c := lt_min (mul_pos hβ hb) (lt_min (by positivity) (by positivity))
  let B := max (1 + 10 * Real.pi + 4 * Real.pi / η) (2 * Real.log 5 / c)
  have hscales := (tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop 1) (Cmax / x₀ + 1)).and
    (eventually_ge_atTop B)
  obtain ⟨Mgeom, hGeom⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.eventually hscales).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max Mtrace Mgeom, c / 2, by positivity,
    fun {s} hM d hrate hlo hxlo hhi hcard hwidth hC₀ hCd {F} g m hr => ?_⟩
  obtain ⟨⟨hscale, hB⟩, hR₁⟩ := hGeom s.2.1 ((le_max_right _ _).trans hM)
  let L := length₂ s
  let R := s.2.1
  let x := Real.log R
  let E := IdleLaw.mass s m
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hlog : 1 + 10 * Real.pi + 4 * Real.pi / η ≤ x := (le_max_left _ _).trans hB
  have hx : 1 ≤ x := by
    linarith only [hlog, show 0 ≤ 10 * Real.pi by positivity, show 0 ≤ 4 * Real.pi / η by positivity]
  have hx₁ : 0 < x := zero_lt_one.trans_le hx
  have hxL : x ≤ L := by
    change x ≤ x ^ 2
    nlinarith only [mul_nonneg hx₁.le (sub_nonneg.mpr hx)]
  have hLp : 0 < L := hx₁.trans_le hxL
  have hL : 10 * Real.pi ≤ L := by
    apply le_trans _ hxL
    linarith only [hlog, show 0 ≤ 4 * Real.pi / η by positivity]
  have hstep : 2 * (2 * Real.pi / L) ≤ η := by
    have h₁ : 4 * Real.pi / η ≤ L := by
      apply le_trans _ hxL
      linarith only [hlog, show 0 ≤ 10 * Real.pi by positivity]
    calc
      2 * (2 * Real.pi / L) = 4 * Real.pi / L := by ring
      _ ≤ η := (div_le_iff₀ hLp).mpr (by simpa only [mul_comm] using (div_le_iff₀ hη).mp h₁)
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hLp)
  have hRlarge : Cmax * x ≤ x₀ * R := by
    change Cmax / x₀ + 1 ≤ Real.exp x / x ^ 1 at hscale
    rw [pow_one, Real.exp_log hR, le_div_iff₀ hx₁] at hscale
    have h := mul_le_mul_of_nonneg_left hscale hx₀.le
    rw [show x₀ * ((Cmax / x₀ + 1) * x) = (Cmax + x₀) * x by field_simp] at h
    nlinarith only [h, mul_nonneg hx₀.le hx₁.le]
  have hE : d.C * Real.sqrt L ≤ E := by
    rcases hr with hm | hm
    · rw [show Real.sqrt L = x from Real.sqrt_sq hx₁.le]
      exact ((mul_le_mul_of_nonneg_right hCd hx₁.le).trans hRlarge).trans
        ((mul_le_mul_of_nonneg_right hxlo hR.le).trans hm.1)
    · exact hm.1.le
  have hC := d.allowed.2.2.2.2.2.2.1
  have hCpos : 0 < d.C := zero_lt_one.trans hC
  have hE₀ : 0 < E := (mul_pos hCpos (Real.sqrt_pos.mpr hLp)).trans_le hE
  have hm : 0 < m := by
    by_contra! hh
    have hz : m = 0 := Nat.eq_zero_of_le_zero hh
    simp [E, hz, IdleLaw.mass] at hE₀
  obtain ⟨J, hJ, hcount, hdata⟩ :=
    stationaryList_monopole_subset g.slots hR hLp hw hhi hwidth hstep hr
  have hfreq := stationaryList_scaledFrequency_ge g.slots hR hL hlo hx₀ hxlo (m := m)
  have hbands (i : Bin) (hi : i ∈ J) : i.1 = monopole ∧ E * IdleLaw.mass s i.2 ∈ Icc δ U :=
    ⟨(hdata i hi).1, hfreq i (hJ hi), (hdata i hi).2⟩
  have htrace := hTrace ((le_max_left _ _).trans hM) d hrate hlo hxlo hhi hcard hC₀ hCd g m hr
  have hzero := stationaryTransition_zero_of_monopole_subset g hs hm hδ hU
    (Real.exp_nonneg _) htrace J hJ hbands
  have hmain : Real.exp (-(J.card : ℝ) * b) ≤ Real.exp (-c * L) := by
    have h₁ := mul_le_mul_of_nonneg_right (show c ≤ β * b from min_le_left _ _) hLp.le
    have h₂ := mul_le_mul_of_nonneg_right hcount hb.le
    apply Real.exp_le_exp.mpr
    nlinarith only [h₁, h₂]
  have hgauss : Real.exp (-(d.rate * E ^ 2 / 4)) ≤ Real.exp (-c * L) := by
    have hroot : Real.sqrt L ≤ E :=
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hC.le).trans hE
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rw [Real.sq_sqrt hLp.le] at hsq
    have h₁ := mul_le_mul hrate hsq hLp.le (hρ.le.trans hrate)
    have h₂ := mul_le_mul_of_nonneg_right
      ((min_le_right (β * b) _).trans (min_le_left (ρ / 4) Cmax⁻¹) : c ≤ ρ / 4) hLp.le
    apply Real.exp_le_exp.mpr
    linarith only [h₁, h₂]
  have herr : Real.exp (-L / d.C) ≤ Real.exp (-c * L) := by
    have h₁ : c ≤ Cmax⁻¹ := (min_le_right (β * b) _).trans (min_le_right (ρ / 4) Cmax⁻¹)
    have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (inv_anti₀ hCpos hCd)) hLp.le
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    nlinarith only [h₂]
  change transition g m 0 ≤ Real.exp (-(J.card : ℝ) * b) +
    2 * Real.exp (-(d.rate * E ^ 2 / 4)) + 2 * Real.exp (-L / d.C) at hzero
  calc
    _ ≤ 5 * Real.exp (-c * L) := by linarith only [hzero, hmain, hgauss, herr]
    _ = Real.exp (Real.log 5 + (-c * L)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    _ ≤ Real.exp (-(c / 2) * L) := by
      have hlog₅ : 2 * Real.log 5 / c ≤ L := ((le_max_right _ _).trans hB).trans hxL
      apply Real.exp_le_exp.mpr
      linarith only [(div_le_iff₀ hc).mp hlog₅]

end QG.Scalar.Microscopic
