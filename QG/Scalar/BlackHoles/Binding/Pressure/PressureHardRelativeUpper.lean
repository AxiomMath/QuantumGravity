import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardRelativeMass

/-! Upper mass bounds for selected length windows on compact hard supports. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ENNReal Topology

namespace QG.Scalar.Binding.PressureHardRelativeUpper

open MovingHardQuotient HardFibreDensity PressureHardCartesianChart PressureHardLengthSlab
  PressureHardShapeCone PressureHardRatioChart PressureHardRelativeMass
open private orbitLength orbitLength_continuous radialShape vacancyRestShape_radial
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private coareaLength_pos vacancyRadialPower from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private Patch.mass Patch.mass_lt_top from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity
open private radialIntegral_bounds from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardRelativeMass
open private smul_pair from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardQuotient

private def chartRead {n : ℕ} (q : Shell n) := totalSplit n (rawLengths n q)

private theorem chart_total {n : ℕ} (q : Shell n) :
    (chartRead q).1 = orbitLength (vacancyRestClose q) := by
  rw [chartRead, totalSplit_apply]
  rfl

private theorem chart_leg {n : ℕ} (q : Shell n) (i : Fin n) :
    (chartRead q).2 i = rawLengths n q i.castSucc := by
  rw [chartRead, totalSplit_apply]
  rfl

private def cartesianCap {n : ℕ} (S : Set (Shell (n + 1)))
    (s : Finset (Fin n)) (y : Fin n → ℝ) (w : ℝ) : Set (Shell n) :=
  {q | orbitLength (vacancyRestClose q) ∈ Icc 1 2 ∧ shape (vacancyRestClose q) ∈ S ∩ cap s y w}

private theorem cartesianCap_measurable {n : ℕ} {S : Set (Shell (n + 1))} (hS : MeasurableSet S)
    (s : Finset (Fin n)) (y : Fin n → ℝ) (w : ℝ) :
    MeasurableSet (cartesianCap S s y w) :=
  (measurableSet_Icc.preimage ((orbitLength_continuous _).comp
    (vacancyRestClose_continuous n)).measurable).inter
    ((hS.inter (cap_measurable s y w)).preimage
      ((vacancyShape_measurable _).comp (vacancyRestClose_continuous n).measurable))

private theorem exists_chart_cap_upper {n : ℕ} (x : Shell n)
    (hx : ∀ i, vacancyRestClose x i ≠ 0) {u v : Fin (n + 1)} (huv : u ≠ v)
    (hpair : LinearIndependent ℝ ![vacancyRestClose x u, vacancyRestClose x v])
    {S : Set (Shell (n + 1))} (hS : MeasurableSet S) (s : Finset (Fin n)) :
    ∃ (U : Set (Shell n)) (B : ℝ≥0∞), IsOpen U ∧ x ∈ U ∧ B < ⊤ ∧
      ∀ (y : Fin n → ℝ) {w : ℝ}, 0 ≤ w →
        volume (U ∩ cartesianCap S s y w) ≤ B * ENNReal.ofReal w ^ s.card := by
  obtain ⟨K, E, U₀, a, _, hU₀, hxU₀, hUE, hCoord, ha, hat, _, _, hControl⟩ :=
    exists_totalLength_volumeChart x hx huv hpair
  let z₀ := (E x).2
  let W : Set ((ℝ × (Fin n → ℝ)) × K) := univ ×ˢ Metric.ball z₀ 1
  let U := U₀ ∩ (E.source ∩ E ⁻¹' W)
  let μ := (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))
  let haar := Measure.addHaar (G := K)
  let ν := μ.prod haar
  let C₀ := haar (Metric.ball z₀ 1)
  have hC₀ : C₀ < ⊤ := measure_ball_lt_top
  obtain ⟨C, _, hC, hMass⟩ := ratioSlab_power s (v := 2) (a := 1) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨U, a⁻¹ * (C * C₀), hU₀.inter
    (E.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball)),
    ⟨hxU₀, hUE hxU₀, mem_univ _, Metric.mem_ball_self zero_lt_one⟩,
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr ha) (ENNReal.mul_lt_top hC hC₀), ?_⟩
  intro y w hw
  let t : Fin n → ℝ := fun i => if i ∈ s then y i else 0
  let D := ratioSlab s t 2 w 1 2 ×ˢ Metric.ball z₀ 1
  let P := U ∩ cartesianCap S s y w
  have hPm : MeasurableSet P := (hU₀.inter
    (E.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball))).measurableSet.inter
      (cartesianCap_measurable hS s y w)
  have hImage : E '' P ⊆ D := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hqU, hTotal, _, hCap⟩ := hq
    refine ⟨?_, hqU.2.2.2⟩
    rw [hCoord q]
    change (chartRead q).1 ∈ Icc 1 2 ∧ ∀ i, (chartRead q).2 i ∈ lengthWindow s t 2 w (chartRead q).1 i
    refine ⟨chart_total q ▸ hTotal, ?_⟩
    have hPos : 0 < (chartRead q).1 := by rw [chart_total]; exact one_pos.trans_le hTotal.1
    intro i
    by_cases hi : i ∈ s
    · have h := (mem_iInter.mp hCap) ⟨i, hi⟩
      change ‖shape (vacancyRestClose q) i.castSucc‖ ∈ Icc (y i - w) (y i + w) at h
      rw [shape_rawLengths, ← chart_leg] at h
      simp only [lengthWindow, hi, t, ↓reduceIte]
      exact ⟨by simpa only [mul_comm] using (le_div_iff₀ hPos).mp h.1,
        by simpa only [mul_comm] using (div_le_iff₀ hPos).mp h.2⟩
    · have htLo : 0 ≤ (chartRead q).2 i := by rw [chart_leg]; exact norm_nonneg _
      have htHi : (chartRead q).2 i ≤ 2 := by
        rw [chart_leg]
        exact (Finset.single_le_sum (fun j _ => norm_nonneg (vacancyRestClose q j))
          (Finset.mem_univ i.castSucc)).trans hTotal.2
      simp only [lengthWindow, hi, t, ↓reduceIte, zero_sub, zero_add]
      exact ⟨by linarith, htHi⟩
  have hBound := (hControl P (fun _ hq => hq.1.1) hPm).1.trans (measure_mono (μ := ν) hImage)
  have hMassD : ν D = (C * C₀) * ENNReal.ofReal w ^ s.card := by
    change μ.prod haar (_ ×ˢ _) = _
    rw [Measure.prod_prod, hMass t hw, mul_right_comm]
  rw [hMassD] at hBound
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel ha.ne' hat.ne, one_mul]
    using mul_le_mul_right hBound a⁻¹

private def conicalImage {n : ℕ} (S : Set (Shell (n + 1))) : Set (Shell n) :=
  (fun p : ℝ × Shell (n + 1) => Fin.init (p.1 • p.2)) '' (Icc (1 : ℝ) 2 ×ˢ S)

private theorem conicalImage_compact {n : ℕ} {S : Set (Shell (n + 1))} (hS : IsCompact S) :
    IsCompact (conicalImage S) :=
  (isCompact_Icc.prod hS).image (continuous_pi fun i =>
    continuous_fst.smul ((continuous_apply i.castSucc).comp continuous_snd))

private theorem cap_subset_conicalImage {n : ℕ} {S : Set (Shell (n + 1))}
    (s : Finset (Fin n)) (y : Fin n → ℝ) (w : ℝ) :
    cartesianCap S s y w ⊆ conicalImage S := by
  intro q hq
  let r := orbitLength (vacancyRestClose q)
  have hr : r ≠ 0 := (one_pos.trans_le hq.1.1).ne'
  refine ⟨(r, shape (vacancyRestClose q)), ⟨hq.1, hq.2.1⟩, ?_⟩
  rw [vacancyRestShape_radial]
  funext i
  change r • (r⁻¹ • vacancyRestClose q i.castSucc) = q i
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  simp only [vacancyRestClose, Fin.snoc_castSucc]

/-- On a compact regular hard support the selected length-window mass
is at most a constant times the corresponding width power. The constant
is independent of the window centre and width. -/
theorem reference_cap_upper (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    {S : Set (Shell (m + 2))} (hS : IsCompact S) (hPatch : S ⊆ MovingHardGeometry.patch (m + 2))
    (hNZ : ∀ z ∈ S, ∀ i, z i ≠ 0) {u v : Fin (m + 2)} (huv : u ≠ v)
    (hPair : ∀ z ∈ S, LinearIndependent ℝ ![z u, z v]) (s : Finset (Fin (m + 1))) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (y : Fin (m + 1) → ℝ) {w : ℝ}, 0 ≤ w →
      reference c hn (S ∩ cap s y w) ≤ B * ENNReal.ofReal w ^ s.card := by
  let n := m + 1
  let K := conicalImage S
  have hK := conicalImage_compact hS
  have hChart (x : K) :
      ∃ (U : Set (Shell n)) (B : ℝ≥0∞), IsOpen U ∧ x.val ∈ U ∧ B < ⊤ ∧
        ∀ (y : Fin n → ℝ) {w : ℝ}, 0 ≤ w →
          volume (U ∩ cartesianCap S s y w) ≤ B * ENNReal.ofReal w ^ s.card := by
    obtain ⟨⟨r, z⟩, ⟨hr, hz⟩, hx⟩ := x.property
    have hr₀ : r ≠ 0 := (one_pos.trans_le hr.1).ne'
    have hSum : ∑ i, (r • z) i = 0 := by
      simp only [Pi.smul_apply, ← Finset.smul_sum, (hPatch hz).1.1, smul_zero]
    have hExact : vacancyRestClose x.val = r • z := by
      rw [← hx]
      exact vacancyRestClose_init hSum
    apply exists_chart_cap_upper x.val _ huv _ hS.isClosed.measurableSet s
    · intro i
      rw [hExact, Pi.smul_apply]
      exact smul_ne_zero hr₀ (hNZ z hz i)
    · rw [hExact]
      exact smul_pair hr₀ (hPair z hz)
  choose U B hU hCov hB hBound using hChart
  have hCover : K ⊆ ⋃ j : K, U j := fun q hq =>
    mem_iUnion.mpr ⟨⟨q, hq⟩, hCov ⟨q, hq⟩⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover U hU hCover
  let a := c.length
  let b := 2 * c.length
  have ha := coareaLength_pos c
  have hab : a < b := by dsimp [a, b]; linarith
  let I := ∫⁻ t in Icc a b, ENNReal.ofReal (t ^ vacancyRadialPower n)
  obtain ⟨hI, _⟩ := radialIntegral_bounds ha hab (vacancyRadialPower n)
  let M := MovingHardGeometry.densityPatch c (n := n) hn
  let D := I * Patch.mass M
  have hD : 0 < D := ENNReal.mul_pos hI.ne' M.mass_pos.ne'
  have hDt : D < ⊤ := ENNReal.mul_lt_top
    (radialIntegral_bounds ha hab (vacancyRadialPower n)).2 (Patch.mass_lt_top M)
  refine ⟨D⁻¹ * ∑ j ∈ J, B j,
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hD) (ENNReal.sum_lt_top.mpr (fun j _ => hB j)), ?_⟩
  intro y w hw
  let T := cartesianCap S s y w
  have hT : T ⊆ ⋃ j ∈ J, U j ∩ T := by
    intro q hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ (cap_subset_conicalImage s y w hq))
    obtain ⟨hjJ, hqU⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjJ, hqU, hq⟩⟩
  have hSum : volume T ≤ (∑ j ∈ J, B j) * ENNReal.ofReal w ^ s.card := by
    rw [Finset.sum_mul]
    exact ((measure_mono hT).trans (measure_biUnion_finset_le J (fun j => U j ∩ T))).trans
      (Finset.sum_le_sum fun j _ => hBound j y hw)
  have hEq : T = {q : Shell n | BH.Body.energy c (vacancyRestClose q) ∈ Icc a b ∧
      shape (vacancyRestClose q) ∈ S ∩ cap s y w} := by
    ext q
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [energy_rawLengths, ← chartRead, chart_total]
    refine and_congr ?_ Iff.rfl
    rw [show a = c.length * 1 by simp [a], show b = c.length * 2 by simp [b, mul_comm]]
    simp only [mem_Icc, mul_le_mul_iff_right₀ ha]
  have hCone : volume T = D * reference c hn (S ∩ cap s y w) := by
    rw [hEq]
    exact reference_conical_slab c hn (b := b) (hS.isClosed.measurableSet.inter (cap_measurable s y w))
      (inter_subset_left.trans hPatch) ha
  rw [hCone] at hSum
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD.ne' hDt.ne, one_mul]
    using mul_le_mul_right hSum D⁻¹

end QG.Scalar.Binding.PressureHardRelativeUpper
