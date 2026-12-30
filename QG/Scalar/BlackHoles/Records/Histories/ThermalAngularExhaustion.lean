import QG.Scalar.BlackHoles.Records.Histories.ThermalFrequencyTails
import QG.Scalar.BlackHoles.Records.Histories.Mesh
import QG.Scalar.BlackHoles.Barriers.Apertures.Rates

/-! The matched moments under angular exhaustion and the ordered choice of
a frozen finite list and a refining frequency mesh. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Scalar.Barriers

/-- On any finite list, the continuum integral is the sum of its actual
normalized modal integrals. -/
theorem thermalFrequencyContinuum_eq_sum (F : Barrier) (L : Finset ModeIndex)
    {weight : ℝ → ℝ → ℝ} (hw : weight = (· * ·) ∨ weight = fun _ => boson)
    {x : ℝ} (hx : 0 < x) :
    thermalFrequencyContinuum F L weight x =
      ∑ i ∈ L, ∫ k in Ioi 0, weight k (occupation F i (x * k)) / (2 * Real.pi) := by
  have hi (i : ModeIndex) : IntegrableOn (fun k => weight k (occupation F i (x * k))) (Ioi 0) := by
    have hr : 0 < 4 * Real.pi := by positivity
    obtain ⟨_, _, _, _, ht⟩ := thermalFrequency_tails F {i} hr le_rfl hx
    simpa only [Finset.sum_singleton] using (ht weight hw (x := x) le_rfl).1
  rw [thermalFrequencyContinuum, integral_finsetSum L (fun i _ => hi i), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [div_eq_mul_inv, integral_mul_const]

/-- The unit-mass matched finite-list moments converge to the actual full
power and entropy moments as the finite lists exhaust the mode index. -/
theorem thermalMoments_tendsto (F : Barrier) :
    Tendsto (fun L : Finset ModeIndex => thermalFrequencyContinuum F L (· * ·) 1)
      atTop (𝓝 (alpha F)) ∧
    Tendsto (fun L : Finset ModeIndex => thermalFrequencyContinuum F L (fun _ => boson) 1)
      atTop (𝓝 (sigmaRate F)) := by
  constructor
  · have h : Tendsto (fun L : Finset ModeIndex =>
        ∑ i ∈ L, ∫ z in Ioi 0, z * occupation F i z / (2 * Real.pi)) atTop (𝓝 (alpha F)) :=
      hasSum_power F
    refine h.congr fun L => ?_
    simpa only [one_mul] using
      (thermalFrequencyContinuum_eq_sum F L (Or.inl rfl) zero_lt_one).symm
  · have h : Tendsto (fun L : Finset ModeIndex =>
        ∑ i ∈ L, ∫ z in Ioi 0, boson (occupation F i z) / (2 * Real.pi))
      atTop (𝓝 (sigmaRate F)) := hasSum_entropy F
    refine h.congr fun L => ?_
    simpa only [one_mul] using
      (thermalFrequencyContinuum_eq_sum F L (Or.inr rfl) zero_lt_one).symm

private theorem uniformlyOn_divisor {ι α : Type*} {l : Filter ι} {S : Set α}
    {u : ι → ℝ} {m c : ℝ} {g : α → ℝ} (hc : 0 < c) (hg : ∀ x ∈ S, c ≤ g x)
    (hu : Tendsto u l (𝓝 m)) :
    TendstoUniformlyOn (fun n x => u n / g x) (fun x => m / g x) l S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have h := Metric.tendsto_nhds.mp hu (ε * c) (mul_pos hε hc)
  filter_upwards [h] with n hn
  intro x hx
  have hgx := hc.trans_le (hg x hx)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hgx]
  rw [dist_comm, Real.dist_eq] at hn
  exact (div_lt_iff₀ hgx).mpr (hn.trans_le (mul_le_mul_of_nonneg_left (hg x hx) hε.le))

private theorem power_continuum_at_mass (F : Barrier) (L : Finset ModeIndex)
    {x : ℝ} (hx : 0 < x) :
    thermalFrequencyContinuum F L (· * ·) x =
      thermalFrequencyContinuum F L (· * ·) 1 / x ^ 2 := by
  rw [thermalDriftFull_change_variables F L hx, thermalDriftFull_change_variables F L zero_lt_one]
  simp only [one_pow, mul_one, div_div]

private theorem entropy_continuum_at_mass (F : Barrier) (L : Finset ModeIndex)
    {x : ℝ} (hx : 0 < x) :
    thermalFrequencyContinuum F L (fun _ => boson) x =
      thermalFrequencyContinuum F L (fun _ => boson) 1 / x := by
  rw [thermalEntropyFull_change_variables F L hx, thermalEntropyFull_change_variables F L zero_lt_one]
  simp only [mul_one, div_div]

/-- Angular exhaustion of the matched continuum power and entropy holds
uniformly on compact positive mass intervals. The filter is the inclusion
order on finite subsets of the full mode index. -/
theorem thermalContinuum_tendstoUniformlyOn (F : Barrier) {x₀ x₁ : ℝ} (hx₀ : 0 < x₀) :
    TendstoUniformlyOn (fun L : Finset ModeIndex => thermalFrequencyContinuum F L (· * ·))
      (fun x => alpha F / x ^ 2) atTop (Icc x₀ x₁) ∧
    TendstoUniformlyOn (fun L : Finset ModeIndex => thermalFrequencyContinuum F L (fun _ => boson))
      (fun x => sigmaRate F / x) atTop (Icc x₀ x₁) := by
  obtain ⟨hp, he⟩ := thermalMoments_tendsto F
  have hp' := uniformlyOn_divisor (pow_pos hx₀ 2)
    (S := Icc x₀ x₁) (g := fun x => x ^ 2)
    (fun _ hx => pow_le_pow_left₀ hx₀.le hx.1 2) hp
  have he' := uniformlyOn_divisor hx₀ (S := Icc x₀ x₁) (g := id) (fun _ hx => hx.1) he
  exact ⟨hp'.congr (Eventually.of_forall fun L x hx => (power_continuum_at_mass F L
      (hx₀.trans_le hx.1)).symm),
    he'.congr (Eventually.of_forall fun L x hx => (entropy_continuum_at_mass F L
      (hx₀.trans_le hx.1)).symm)⟩

/-- All degree-bounded complete multiplets exhaust the two exact continuum
moments uniformly over the mass interval, along every cofinal degree map. -/
theorem thermalContinuum_degreeLines_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    (F : Barrier) {N : ι → ℕ} (hN : Tendsto N l atTop) {x₀ x₁ : ℝ} (hx₀ : 0 < x₀) :
    TendstoUniformlyOn (fun n => thermalFrequencyContinuum F (degreeLines (N n)) (· * ·))
      (fun x => alpha F / x ^ 2) l (Icc x₀ x₁) ∧
    TendstoUniformlyOn (fun n => thermalFrequencyContinuum F (degreeLines (N n)) (fun _ => boson))
      (fun x => sigmaRate F / x) l (Icc x₀ x₁) := by
  have hL : Tendsto (fun n => degreeLines (N n)) l atTop := by
    refine tendsto_atTop.mpr fun L => ?_
    filter_upwards [(tendsto_atTop.mp hN) (L.sup ModeIndex.degree)] with n hn i hi
    exact (mem_degreeLines (N n) i).mpr ((Finset.le_sup hi).trans hn)
  obtain ⟨hp, he⟩ := thermalContinuum_tendstoUniformlyOn F (x₁ := x₁) hx₀
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    exact hL.eventually (Metric.tendstoUniformlyOn_iff.mp hp ε hε)
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    exact hL.eventually (Metric.tendstoUniformlyOn_iff.mp he ε hε)

private theorem fixedList_mesh_tolerance (F : Barrier) (L : Finset ModeIndex)
    {x₀ x₁ ε : ℝ} (hx₀ : 0 < x₀) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ d : Mesh, d.δ < η → |d.rate - 4 * Real.pi| < η → |d.v - 1| < η →
      ∀ x ∈ Icc x₀ x₁,
        dist (thermalFrequencyContinuum F L (· * ·) x)
          (thermalFrequencyFull d F L (· * ·) x) < ε ∧
        dist (thermalFrequencyContinuum F L (fun _ => boson) x)
          (thermalFrequencyFull d F L (fun _ => boson) x) < ε := by
  let p (d : Mesh) : ℝ × ℝ × ℝ := (d.δ, d.rate, d.v)
  let a : ℝ × ℝ × ℝ := (0, 4 * Real.pi, 1)
  let l := comap p (𝓝 a)
  have hp : Tendsto p l (𝓝 a) := tendsto_comap
  have hδ := (continuous_fst.continuousAt (x := a)).tendsto.comp hp
  have hr := ((continuous_fst.comp continuous_snd).continuousAt (x := a)).tendsto.comp hp
  have hv := ((continuous_snd.comp continuous_snd).continuousAt (x := a)).tendsto.comp hp
  have hP := Metric.tendstoUniformlyOn_iff.mp
    (thermalDriftFull_tendstoUniformlyOn id F L (x₁ := x₁) hx₀ hδ hr hv) ε hε
  have hE := Metric.tendstoUniformlyOn_iff.mp
    (thermalEntropyFull_tendstoUniformlyOn id F L (x₁ := x₁) hx₀ hδ hr hv) ε hε
  obtain ⟨S, hS, hsub⟩ := mem_comap.mp (hP.and hE)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨η, hη, fun d hδd hrd hvd x hx => ?_⟩
  have hnear : p d ∈ Metric.ball a η := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    simpa only [p, a, Real.dist_eq, sub_zero, abs_of_pos d.positive.2.1] using
      And.intro hδd (And.intro hrd hvd)
  have hd := hsub (hball hnear)
  exact ⟨hd.1 x hx, hd.2 x hx⟩

/-- For every tolerance, a degree threshold first fixes enough angular
lines. For every finite list containing those lines, a subsequent mesh
tolerance gives both actual full-series rates uniformly in the mass.
The mesh tolerance may depend on the chosen finite list. -/
theorem thermalRates_frozen_approximation (F : Barrier) {x₀ x₁ ε : ℝ}
    (hx₀ : 0 < x₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L : Finset ModeIndex, degreeLines N ⊆ L →
      ∃ η > (0 : ℝ), ∀ d : Mesh, d.list = L →
        d.δ < η → |d.rate - 4 * Real.pi| < η → |d.v - 1| < η →
        ∀ x ∈ Icc x₀ x₁,
          |drift d F x - alpha F / x ^ 2| < ε ∧
          |production d F x - sigmaRate F / x| < ε := by
  obtain ⟨hp, he⟩ := thermalContinuum_tendstoUniformlyOn F (x₁ := x₁) hx₀
  have hε₂ := half_pos hε
  have hp' := Metric.tendstoUniformlyOn_iff.mp hp (ε / 2) hε₂
  have he' := Metric.tendstoUniformlyOn_iff.mp he (ε / 2) hε₂
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hp'.and he')
  refine ⟨S.sup ModeIndex.degree, fun L hL => ?_⟩
  have hSL : S ⊆ L := fun i hi => hL ((mem_degreeLines _ i).mpr (Finset.le_sup hi))
  obtain ⟨hP, hE⟩ := hS L hSL
  obtain ⟨η, hη, hm⟩ := fixedList_mesh_tolerance F L (x₁ := x₁) hx₀ hε₂
  refine ⟨η, hη, fun d hd hδ hr hv x hx => ?_⟩
  obtain ⟨hPm, hEm⟩ := hm d hδ hr hv x hx
  rw [← hd, thermalFrequencyFull_drift] at hPm
  rw [← hd, thermalFrequencyFull_production] at hEm
  rw [hd] at hPm hEm
  constructor
  · rw [← Real.dist_eq, dist_comm]
    refine (dist_triangle _ (thermalFrequencyContinuum F L (· * ·) x) _).trans_lt ?_
    simpa only [add_halves] using add_lt_add (hP x hx) hPm
  · rw [← Real.dist_eq, dist_comm]
    refine (dist_triangle _ (thermalFrequencyContinuum F L (fun _ => boson) x) _).trans_lt ?_
    simpa only [add_halves] using add_lt_add (hE x hx) hEm

/-- The canonical meshes realize the ordered approximation. Choose the complete
degree cutoff first, hold it fixed, and then refine the remaining mesh parameters. -/
theorem thermalRates_frozen_meshAt (F : Barrier) {x₀ x₁ ε : ℝ}
    (hx₀ : 0 < x₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ K ≥ N, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc x₀ x₁,
      |drift (meshAt K n n n n n) F x - alpha F / x ^ 2| < ε ∧
      |production (meshAt K n n n n n) F x - sigmaRate F / x| < ε := by
  obtain ⟨N, hN⟩ := thermalRates_frozen_approximation F (x₁ := x₁) hx₀ hε
  refine ⟨N, fun K hK => ?_⟩
  have hsub : degreeLines N ⊆ degreeLines K := fun i hi =>
    (mem_degreeLines K i).mpr ((mem_degreeLines N i).mp hi |>.trans hK)
  obtain ⟨η, hη, hmesh⟩ := hN (degreeLines K) hsub
  obtain ⟨_, hδ, _, _, hv, _, hr⟩ := refiningMesh_refines
  filter_upwards [hδ.eventually (gt_mem_nhds hη),
      Metric.tendsto_nhds.mp hr η hη, Metric.tendsto_nhds.mp hv η hη] with n hδn hrn hvn
  exact hmesh (meshAt K n n n n n) rfl hδn (by simpa only [Real.dist_eq, refiningMesh, meshAt] using hrn)
    (by simpa only [Real.dist_eq, refiningMesh, meshAt] using hvn)

end QG.Scalar.Records
