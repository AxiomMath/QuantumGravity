import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassReference
import QG.Scalar.BlackHoles.Barriers.Apertures.Rates
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The stationary main rate is a right-endpoint Riemann sum after rescaling by mass. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalCompactRate

open QG.Scalar.Barriers MainMassReference

open private stationaryBinGrid from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryZeroTrace
open private spacing_mul_mass from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh

/-- Power density of one stationary line at the actual shell entropy rate. -/
def powerDensity (F : Barrier) (rate : ℝ) (i : ModeIndex) (u : ℝ) : ℝ :=
  u * (Γ F i.type i.degree u / (Real.exp (2 * rate * u) - 1)) / (2 * Real.pi)

theorem powerDensity_nonneg (F : Barrier) {rate : ℝ} (hr : 0 < rate)
    (i : ModeIndex) {u : ℝ} (hu : 0 < u) : 0 ≤ powerDensity F rate i u := by
  unfold powerDensity
  have h : 0 < Real.exp (2 * rate * u) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  exact div_nonneg (mul_nonneg hu.le (div_nonneg (transmission_bounds F i.high hu).1.le h.le))
    (by positivity)

theorem powerDensity_continuousOn (F : Barrier) {rate : ℝ} (hr : 0 < rate) (i : ModeIndex) :
    ContinuousOn (powerDensity F rate i) (Ioi 0) := by
  have hd : Continuous (fun u : ℝ => Real.exp (2 * rate * u) - 1) := by fun_prop
  refine (continuousOn_id.mul ((gamma_smooth F i.high 0).continuousOn.div hd.continuousOn ?_)).div_const _
  intro u hu
  exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by positivity) hu))).ne'

private def cell (Δ : ℝ) (j : ℕ) : Set ℝ := Ioc ((j : ℝ) * Δ - Δ) ((j : ℝ) * Δ)

private theorem cell_disjoint {Δ : ℝ} (hΔ : 0 ≤ Δ) : Pairwise (fun j k => Disjoint (cell Δ j) (cell Δ k)) := by
  intro j k hjk
  have before (j k : ℕ) (hjk : j < k) : Disjoint (cell Δ j) (cell Δ k) := by
    apply Set.disjoint_left.mpr
    intro u hj hk
    have hcast : (j : ℝ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hjk)
    have hle := mul_le_mul_of_nonneg_right hcast hΔ
    have h₁ : u ≤ (j : ℝ) * Δ := hj.2
    have h₂ : (k : ℝ) * Δ - Δ < u := hk.1
    linarith only [add_mul (j : ℝ) 1 Δ, one_mul Δ, hle, h₁, h₂]
  rcases lt_or_gt_of_ne hjk with h | h
  · exact before j k h
  · exact (before k j h).symm

private theorem cell_volume {Δ : ℝ} (hΔ : 0 ≤ Δ) (j : ℕ) :
    (volume : Measure ℝ).real (cell Δ j) = Δ := by
  rw [measureReal_def, cell, Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal hΔ]

private theorem quadrature_mode {a H : ℝ} (ha : 0 < a) (hH : 0 < H)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ {Δ : ℝ}, 0 < Δ → Δ < δ →
      ∀ G : Finset ℕ, (∀ j ∈ G, (j : ℝ) * Δ ∈ Icc a H) →
        let U := ⋃ j ∈ G, cell Δ j
        U ⊆ Ioi 0 ∧
        |(∑ j ∈ G, Δ * f ((j : ℝ) * Δ)) - ∫ u in U, f u| ≤ η := by
  let I := Icc (a / 2) H
  have hI : I ⊆ Ioi 0 := fun _ h => (half_pos ha).trans_le h.1
  obtain ⟨τ, hτ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hf.mono hI)) (η / H) (div_pos hη hH)
  refine ⟨min (a / 2) τ, lt_min (half_pos ha) hτ, ?_⟩
  intro Δ hΔ hsmall G hG U
  have hc (j : ℕ) (hj : j ∈ G) : cell Δ j ⊆ I := by
    intro u hu
    have hl := (hG j hj).1
    have hh := (hG j hj).2
    have hu₁ : (j : ℝ) * Δ - Δ < u := hu.1
    have hu₂ : u ≤ (j : ℝ) * Δ := hu.2
    exact ⟨by linarith only [hl, hu₁, hsmall.trans_le (min_le_left _ _)],
      hu₂.trans hh⟩
  have hUI : U ⊆ I := iUnion₂_subset hc
  have hUpos : U ⊆ Ioi 0 := hUI.trans hI
  have hInt (j : ℕ) (hj : j ∈ G) : IntegrableOn f (cell Δ j) :=
    ((hf.mono hI).integrableOn_compact isCompact_Icc).mono_set (hc j hj)
  have hdis : Set.PairwiseDisjoint (↑G : Set ℕ) (cell Δ) :=
    fun _ _ _ _ h => cell_disjoint hΔ.le h
  have hsumCells : ∑ j ∈ G, Δ ≤ H := by
    have hmeas := measureReal_biUnion_finset (μ := (volume : Measure ℝ)) hdis
      (fun j _ => (measurableSet_Ioc : MeasurableSet (cell Δ j)))
      (fun j _ => by unfold cell; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    simp only [cell_volume hΔ.le] at hmeas
    rw [← hmeas]
    have hU : U ⊆ Ioc 0 H := fun u hu => ⟨hUpos hu, (hUI hu).2⟩
    exact (measureReal_mono hU (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).trans_eq (by
      rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hH.le])
  refine ⟨hUpos, ?_⟩
  change |(∑ j ∈ G, Δ * f ((j : ℝ) * Δ)) - ∫ u in ⋃ j ∈ G, cell Δ j, f u| ≤ η
  rw [integral_biUnion_finset (s := cell Δ) G (fun _ _ => measurableSet_Ioc) hdis hInt,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ G, Δ * (η / H) := by
      apply Finset.sum_le_sum
      intro j hj
      let q := (j : ℝ) * Δ
      have hq : q ∈ I := ⟨(by linarith only [(hG j hj).1, ha]), (hG j hj).2⟩
      have hmeas : MeasurableSet (cell Δ j) := measurableSet_Ioc
      have hfinite : (volume : Measure ℝ) (cell Δ j) < ⊤ := by
        rw [cell, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hconst : IntegrableOn (fun _ => f q) (cell Δ j) := integrableOn_const hfinite.ne
      rw [show Δ * f q = ∫ _u in cell Δ j, f q from by
        rw [integral_const, measureReal_restrict_apply_univ, cell_volume hΔ.le, smul_eq_mul],
        ← integral_sub hconst (hInt j hj), ← Real.norm_eq_abs]
      let cellFinite : IsFiniteMeasure ((volume : Measure ℝ).restrict (cell Δ j)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfinite⟩
      calc
        _ ≤ (η / H) * ((volume : Measure ℝ).restrict (cell Δ j)).real univ := by
          apply norm_integral_le_of_norm_le_const
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hmeas] with u hu
          have hle : 0 ≤ q - u := sub_nonneg.mpr hu.2
          have hleft : q - Δ < u := hu.1
          have hlt : q - u < τ := by linarith only [hleft, hsmall.trans_le (min_le_right _ _)]
          have hdist : dist q u < τ := by rwa [Real.dist_eq, abs_of_nonneg hle]
          exact (hclose q hq u (hc j hj hu) hdist).le
        _ = Δ * (η / H) := by
          rw [measureReal_restrict_apply_univ, cell_volume hΔ.le, mul_comm]
    _ = (∑ j ∈ G, Δ) * (η / H) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsumCells (div_nonneg hη.le hH.le)).trans_eq (by
      field_simp [hH.ne'])

variable {s : IdleLaw.Setting}

/-- At one fixed finite band and shell rate, the mass-squared stationary
sum is bounded by the integral over its actual cells plus a uniform
quadrature budget. All original angular lines are included. -/
theorem mainMassRate_le_cellPower (F : Barrier) (κ : ℝ) (hκ : 0 < κ)
    (modes : Finset ModeIndex) {a H b m ε : ℝ}
    (ha : 0 < a) (hH : 0 < H) (hb : 0 < b) (hm : 0 < m) (hε : 0 < ε) :
    ∃ Mmin : ℝ, ∀ {s : IdleLaw.Setting} (d : Mesh s), Mmin ≤ s.2.1 →
      d.list ⊆ modes → a ≤ d.low → d.high ≤ H → d.rate = κ →
      ∀ z ∈ Icc b m, ∃ U : Set ℝ, MeasurableSet U ∧ U ⊆ Ioi 0 ∧
        |z ^ 2 * mainMassRate d F z - ∑ i ∈ d.list, ∫ u in U, powerDensity F κ i u| ≤ ε := by
  let e := ε / (modes.card + 1)
  have he : 0 < e := div_pos hε (by positivity)
  choose δ hδ hquad using fun i : ModeIndex =>
    quadrature_mode (mul_pos hb ha) (mul_pos hm hH)
      (powerDensity_continuousOn F hκ i) he
  let τ := (insert (1 : ℝ) (modes.image δ)).min' (Finset.insert_nonempty _ _)
  have hτ : 0 < τ := by
    apply (Finset.lt_min'_iff _ _).mpr
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hδ i
  have hτle (i : ModeIndex) (hi : i ∈ modes) : τ ≤ δ i :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ hi))
  obtain ⟨M₀, hlarge⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * (m * (2 * Real.pi)) / τ)))
  refine ⟨max 1 M₀, ?_⟩
  intro s d hs hd hlo hhi hrate z hz
  let L := length₂ s
  let ω := s.2.1 * spacing s
  let Δ := z * ω
  let G := stationaryBinGrid ω d.low d.high
  let U := ⋃ j ∈ G, cell Δ j
  have hs₀ : 0 < s.2.1 := zero_lt_one.trans_le ((le_max_left _ _).trans hs)
  have hlog := hlarge _ ((le_max_right _ _).trans hs)
  have hlog₁ : 1 ≤ Real.log s.2.1 := (le_max_left _ _).trans hlog
  have hL : 0 < L := pow_pos (zero_lt_one.trans_le hlog₁) 2
  have hz₀ : 0 < z := hb.trans_le hz.1
  have hω : ω = 2 * Real.pi / L := spacing_mul_mass hs₀ hL
  have hΔ : 0 < Δ := by unfold Δ; rw [hω]; positivity
  have hLge : Real.log s.2.1 ≤ L := le_self_pow₀ hlog₁ (by decide)
  have hΔsmall : Δ < τ := by
    rw [show Δ = (z * (2 * Real.pi)) / L by unfold Δ; rw [hω]; ring]
    apply (div_lt_iff₀ hL).mpr
    have hlarge' := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hlog) hτ.le
    have hle := mul_le_mul_of_nonneg_left hLge hτ.le
    have hstrict := mul_pos hm (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    have hz' := mul_le_mul_of_nonneg_right hz.2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le)
    rw [mul_comm τ, div_mul_cancel₀ _ hτ.ne'] at hlarge'
    linarith only [hlarge', hle, hstrict, hz']
  have hfreq (j : ℕ) : (j : ℝ) * ω = scaledFrequency s j := by
    unfold ω scaledFrequency IdleLaw.mass
    ring
  have hG (j : ℕ) (hj : j ∈ G) : (j : ℝ) * Δ ∈ Icc (b * a) (m * H) := by
    have hmm := (Finset.mem_Icc.mp hj)
    have hω₀ : 0 < ω := by rw [hω]; positivity
    have hlow' : a ≤ (j : ℝ) * ω := hlo.trans
      ((div_le_iff₀ hω₀).mp (Nat.ceil_le.mp hmm.1))
    have hhigh' : (j : ℝ) * ω ≤ H := ((le_div_iff₀ hω₀).mp
      ((Nat.cast_le.mpr hmm.2).trans (Nat.floor_le (div_nonneg
        (d.allowed.2.1.trans d.allowed.2.2.1).le hω₀.le)))).trans hhi
    rw [show (j : ℝ) * Δ = z * ((j : ℝ) * ω) by unfold Δ; ring]
    exact ⟨mul_le_mul hz.1 hlow' ha.le hz₀.le,
      mul_le_mul hz.2 hhigh' ((ha.le).trans hlow') hm.le⟩
  have hU : U ⊆ Ioi 0 := by
    apply iUnion₂_subset
    intro j hj u hu
    have hjpos : 1 ≤ j := by
      by_contra! h
      have hjzero : j = 0 := by omega
      have hh := (hG j hj).1
      rw [hjzero, Nat.cast_zero, zero_mul] at hh
      exact (mul_pos hb ha).not_ge hh
    have hc : (1 : ℝ) ≤ j := by exact_mod_cast hjpos
    have hleft : 0 ≤ (j : ℝ) * Δ - Δ := by
      apply sub_nonneg.mpr
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hΔ.le
    exact hleft.trans_lt hu.1
  refine ⟨U, Finset.measurableSet_biUnion (f := cell Δ) G (fun _ _ => measurableSet_Ioc), hU, ?_⟩
  have heq : z ^ 2 * mainMassRate d F z =
      ∑ i ∈ d.list, ∑ j ∈ G, Δ * powerDensity F κ i ((j : ℝ) * Δ) := by
    unfold mainMassRate mainBins
    rw [Finset.sum_product, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hx : (j : ℝ) * Δ = z * scaledFrequency s j := by
      unfold Δ
      rw [← hfreq]
      ring
    rw [powerDensity, hx, mainBinRate, hrate]
    change z ^ 2 * (scaledFrequency s j * _) / L = Δ * (z * scaledFrequency s j * _ / _)
    unfold Δ
    rw [hω]
    field_simp [Real.pi_ne_zero, hL.ne']
  rw [heq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ d.list, |(∑ j ∈ G, Δ * powerDensity F κ i ((j : ℝ) * Δ)) -
      ∫ u in U, powerDensity F κ i u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ d.list, e := Finset.sum_le_sum fun i hi =>
      (hquad i hΔ (hΔsmall.trans_le (hτle i (hd hi))) G hG).2
    _ = d.list.card * e := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (modes.card + 1) * e := by
      apply mul_le_mul_of_nonneg_right _ he.le
      have hc : (d.list.card : ℝ) ≤ modes.card := Nat.cast_le.mpr (Finset.card_le_card hd)
      linarith only [hc]
    _ = ε := mul_div_cancel₀ _ (by positivity)

end QG.Scalar.Microscopic.PhysicalCompactRate
