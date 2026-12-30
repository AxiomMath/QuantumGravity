import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardRatioChart

/-! Local lower mass for the normalized physical hard shape law. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ENNReal Topology

namespace QG.Scalar.Binding.PressureHardRelativeMass

open MovingHardQuotient HardFibreDensity PressureHardCartesianChart PressureHardLengthSlab PressureHardShapeCone
  PressureHardRatioChart
open private vacancyRadialPower coareaLength_pos from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private Patch.mass Patch.mass_lt_top from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity

/-- Only the designated labelled lengths are restricted. The last leg
is determined by the total and the remaining lengths. -/
def cap {n : ℕ} (s : Finset (Fin n)) (y : Fin n → ℝ) (w : ℝ) : Set (Shell (n + 1)) :=
  ⋂ i : s, (fun z : Shell (n + 1) => ‖z (i.val.castSucc)‖) ⁻¹' Icc (y i - w) (y i + w)

theorem cap_measurable {n : ℕ} (s : Finset (Fin n)) (y : Fin n → ℝ) (w : ℝ) :
    MeasurableSet (cap s y w) :=
  MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (continuous_apply i.val.castSucc).norm.measurable

private theorem radialIntegral_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) (d : ℕ) :
    let I := ∫⁻ t in Icc a b, ENNReal.ofReal (t ^ d)
    0 < I ∧ I < ⊤ := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hVol : μ univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
  have hLow : ENNReal.ofReal (a ^ d) * μ univ ≤ ∫⁻ t, ENNReal.ofReal (t ^ d) ∂μ := by
    rw [← lintegral_const]
    apply lintegral_mono_ae
    exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le ht.1 _)
  have hHigh : ∫⁻ t, ENNReal.ofReal (t ^ d) ∂μ ≤ ENNReal.ofReal (b ^ d) * μ univ := by
    rw [← lintegral_const]
    apply lintegral_mono_ae
    exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (ha.le.trans ht.1) ht.2 _)
  rw [hVol] at hLow hHigh
  exact ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos ha _)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne').trans_le hLow,
    hHigh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩

/-- The lower bound is uniform in every nearby vector of centres and in
the selected half-width. The measure is the actual normalized hard
reference, and the exponent is the number of selected directions. -/
theorem reference_cap_lower (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (x : Shell (m + 1)) (hx : ∀ i, vacancyRestClose x i ≠ 0)
    {u v : Fin (m + 2)} (huv : u ≠ v)
    (hpair : LinearIndependent ℝ ![vacancyRestClose x u, vacancyRestClose x v])
    (hTotal : (totalSplit (m + 1) (rawLengths (m + 1) x)).1 = 1)
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S) (hPatch : S ⊆ MovingHardGeometry.patch (m + 2))
    (hNear : ∀ᶠ q in 𝓝 x, shape (vacancyRestClose q) ∈ S) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ s : Finset (Fin (m + 1)), ∃ A : ℝ≥0∞, 0 < A ∧ A < ⊤ ∧
      ∀ (y : Fin (m + 1) → ℝ), dist y (totalSplit (m + 1) (rawLengths (m + 1) x)).2 ≤ ε →
      ∀ {w : ℝ}, 0 ≤ w → w ≤ ε →
        A * ENNReal.ofReal w ^ s.card ≤ reference c hn (S ∩ cap s y w) := by
  let n := m + 1
  obtain ⟨G, hGS, hG, hxG⟩ := mem_nhds_iff.mp hNear
  obtain ⟨U, ε, _, _, hUG, hε, hε₁, hLocal⟩ :=
    exists_cartesian_ratio_bounds x hx huv hpair hTotal hG hxG
  let a := c.length * (1 - ε)
  let b := c.length * (1 + ε)
  have hL := coareaLength_pos c
  have ha : 0 < a := mul_pos hL (by linarith)
  have hab : a < b := mul_lt_mul_of_pos_left (by linarith) hL
  let I := ∫⁻ t in Icc a b, ENNReal.ofReal (t ^ vacancyRadialPower n)
  obtain ⟨hI, hIt⟩ := radialIntegral_bounds ha hab (vacancyRadialPower n)
  let M := MovingHardGeometry.densityPatch c (n := n) hn
  let D := I * Patch.mass M
  have hD : 0 < D := ENNReal.mul_pos hI.ne' M.mass_pos.ne'
  have hDt : D < ⊤ := ENNReal.mul_lt_top hIt (Patch.mass_lt_top M)
  have hInv : 0 < D⁻¹ := ENNReal.inv_pos.mpr hDt.ne
  have hInvt : D⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr hD
  refine ⟨ε, hε, ?_⟩
  intro s
  obtain ⟨A, _, hA, hAt, _, _, hWidth⟩ := hLocal s
  refine ⟨D⁻¹ * A, ENNReal.mul_pos hInv.ne' hA.ne', ENNReal.mul_lt_top hInvt hAt, ?_⟩
  intro y hy w hw hwε
  let f (q : Shell n) := totalSplit n (rawLengths n q)
  let P := U ∩ f ⁻¹' ratioSlab s y ε w (1 - ε) (1 + ε)
  let S' := S ∩ cap s y w
  let T := {q : Shell n | BH.Body.energy c (vacancyRestClose q) ∈ Icc a b ∧
    shape (vacancyRestClose q) ∈ S'}
  have hg (q : Shell n) (i : Fin n) : (f q).2 i = rawLengths n q i.castSucc := by
    change (totalSplit n (rawLengths n q)).2 i = _
    rw [totalSplit_apply]
    rfl
  have hSub : P ⊆ T := by
    intro q hq
    obtain ⟨hqU, ht, hWindows⟩ := hq
    refine ⟨?_, hGS (hUG hqU), ?_⟩
    · rw [energy_rawLengths]
      exact ⟨mul_le_mul_of_nonneg_left ht.1 hL.le, mul_le_mul_of_nonneg_left ht.2 hL.le⟩
    · apply mem_iInter.mpr
      intro i
      have hi := hWindows i.val
      simp only [lengthWindow, i.property, ↓reduceIte] at hi
      have ht₀ : 0 < (f q).1 := (show 0 < 1 - ε by linarith).trans_le ht.1
      change ‖shape (vacancyRestClose q) i.val.castSucc‖ ∈ Icc (y i - w) (y i + w)
      rw [shape_rawLengths, ← hg q i.val]
      exact ⟨(le_div_iff₀ ht₀).mpr (by simpa only [mul_comm] using hi.1),
        (div_le_iff₀ ht₀).mpr (by simpa only [mul_comm] using hi.2)⟩
  have hCone : volume T = D * reference c hn S' :=
    reference_conical_slab c hn (b := b) (hS.inter (cap_measurable s y w))
      (inter_subset_left.trans hPatch) ha
  have hV : A * ENNReal.ofReal w ^ s.card ≤ volume P := (hWidth y hy hw hwε).1
  have hCompare := hV.trans (measure_mono hSub)
  rw [hCone] at hCompare
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD.ne' hDt.ne, one_mul]
    using mul_le_mul_right hCompare D⁻¹

end QG.Scalar.Binding.PressureHardRelativeMass
