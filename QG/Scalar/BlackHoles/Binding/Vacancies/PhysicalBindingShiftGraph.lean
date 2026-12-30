import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadSupport
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSharp
import QG.Boson.Cone
import Mathlib.Analysis.PSeries

/-! Ordinary kinetic graph control for the two canonical binding shifts. -/

noncomputable section

open ContinuousLinearMap Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.Canonical.BindingRanges
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PhysicalBindingShiftGraph

open private coordinates component sourceSum targetSum mem_complement_iff from
  QG.Scalar.BlackHoles.Binding.Vacancies.Shift
open private freeEnergy_over_mass from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSharp
open private block_lower_ge from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadSupport

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}

private theorem mass_pos : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

private theorem freeTotal_eq_mass_mul {n : ℕ} (k : Shell n) :
    (freeTotal c.hbar k).1 = c.mass * Body.energy c k := by
  rw [mul_comm]
  exact (div_eq_iff (mass_pos (c := c)).ne').mp (freeEnergy_over_mass c k)

private theorem energyProjection_of_shell (x : Realized c) {S : Set ℝ} (hS : MeasurableSet S)
    (v : x.H.E) (h : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      (freeTotal c.hbar k).1 ∈ S) : x.F.energy.P S v = v := by
  let E : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply E.ext
  intro n
  change x.F.wave n (x.F.energy.P S v) =ᵐ[volume] x.F.wave n v
  rw [x.F.totalEnergy S hS]
  filter_upwards [x.F.particles (Prod.fst ⁻¹' S) (measurable_fst hS) n v, h n] with k hk hs
  rw [hk]
  by_cases he : freeTotal c.hbar k ∈ Prod.fst ⁻¹' S
  · exact ite_eq_left he
  · rw [ite_eq_right he]
    funext σ
    exact (not_ne_iff.mp (fun hn => he (hs σ hn))).symm

private theorem ordinaryEnergy_nonnegative (x : Realized c) : x.F.energy.nonnegative := by
  apply ContinuousLinearMap.ext
  intro v
  change x.F.energy.P (Iio 0) v = 0
  apply QG.Boson.wave_eq_zero x.F
  intro n
  rw [x.F.totalEnergy _ measurableSet_Iio]
  filter_upwards [x.F.particles (Prod.fst ⁻¹' Iio (0 : ℝ)) (measurable_fst measurableSet_Iio) n v]
    with k hk
  have hp : 0 ≤ (freeTotal c.hbar k).1 :=
    (norm_nonneg _).trans (QG.Boson.freeTotal_mem_cone c.quantum.le k)
  simpa [not_lt_of_ge hp] using hk

/-- A physical vacancy read localizes the dimensionful Fock energy. -/
theorem vacancy_fixes_energy {I S : Set ℝ} (V : Vacancy x I) (hS : MeasurableSet S)
    (hband : ∀ d ∈ I, c.mass * d ∈ S) {v : x.H.E} (hv : V.reads v) :
    x.F.energy.P S v = v := by
  apply energyProjection_of_shell x hS v
  intro n
  by_cases h5 : n = 5
  · subst n
    filter_upwards [hv.2.1] with k hk
    intro σ hn
    rw [freeTotal_eq_mass_mul]
    exact hband _ (hk σ hn).1
  by_cases h6 : n = 6
  · subst n
    filter_upwards [hv.2.2] with k hk
    intro σ hn
    rw [freeTotal_eq_mass_mul]
    exact hband _ (hk σ hn).1
  filter_upwards [hv.1 n h5 h6] with k hk
  intro σ hn
  exact (hn (congrFun hk σ)).elim

private theorem projection_add_compl (A : Spectrum x.H) {S : Set ℝ} (hS : MeasurableSet S)
    (v : x.H.E) : A.P S v + A.P Sᶜ v = v := by
  have h : ind S + ind Sᶜ = (1 : ℝ → ℂ) := by
    funext z
    by_cases hz : z ∈ S <;> simp [ind, hz]
  have he : A.P S + A.P Sᶜ = 1 := by
    rw [← boundedInd A hS, ← boundedInd A hS.compl]
    apply operatorDiag
    intro z
    let := A.finite z
    rw [add_apply, inner_add_right, boundedDiag A (indBB hS), boundedDiag A (indBB hS.compl),
      ← integral_add (bbInt _ (indBB hS)) (bbInt _ (indBB hS.compl)), ← Pi.add_def, h,
      ← boundedDiag A bbOne, boundedOne A z, one_apply_eq_self]
  simpa only [add_apply, one_apply_eq_self] using congrArg (fun T : Op x.H => T v) he

private theorem rowSpan_fixes_energy {m : ℕ} {copy : Bool} {S : Set ℝ}
    (hS : MeasurableSet S)
    (hs : ∀ {n : ℕ} {hard : Bool} {g : Space3 → Sector n} {k : Shell (n + 3)}
      {σ : Spins (n + 3)}, Body.sectionWave p x (scale m) copy hard univ g k σ ≠ 0 →
        c.mass * Body.energy c k ∈ S) {v : x.H.E} (hv : v ∈ rowSpan x p m copy univ) :
    x.F.energy.P S v = v := by
  have hz := rowSpan_kineticProjection_zero p x hS.compl (fun {_ _ _ k _} h => by
    rw [freeTotal_eq_mass_mul]
    exact not_not_intro (hs h)) hv
  simpa only [hz, add_zero] using projection_add_compl x.F.energy hS v

theorem fixed_zero_before_start (C : Compression M) {m : ℕ} (hm : m < M.first) :
    C.fixed m = 0 := by
  simp only [C.fixed_eq, C.rowBeforeStart m hm, zero_mul, sub_zero, add_zero]

/-- The common calibrated enclosure fixes the ordinary energy of the full fixed row. -/
theorem fixedRow_fixes_energy (C : Compression M) {m first : ℕ}
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first)
    (hfirst : first ≤ M.first) {S : Set ℝ} (hS : MeasurableSet S)
    (hband : ∀ d ∈ GlobalRowSpans.energyWindow (p.κ ^ (-8/3:ℝ)) m, c.mass * d ∈ S)
    (v : x.H.E) : x.F.energy.P S (C.fixed m v) = C.fixed m v := by
  by_cases hm : M.first ≤ m
  · have hrow (copy : Bool) (u : x.H.E) : x.F.energy.P S (C.row m copy u) = C.row m copy u := by
      refine rowSpan_fixes_energy (p := p) (m := m) (copy := copy) hS ?_ ?_
      · intro n hard g k σ hn
        exact hband _ (enclosure m (hfirst.trans hm) copy hard n univ g k σ hn)
      · rw [← C.rowRange m hm copy]
        exact ⟨u, rfl⟩
    simp only [C.fixed_eq, add_apply, sub_apply, mul_apply_eq_comp, map_add, map_sub, hrow]
  · rw [fixed_zero_before_start C (lt_of_not_ge hm), zero_apply, map_zero]

section Chain

variable {ι : Type} {S : Iso x.H x.H} (D : Chain x ι S)

private theorem level_step_apply (j : ℕ) (i : ι) (v : x.H.E) :
    S (D.level j i (S.toContinuousLinearMap.adjoint v)) = D.level (j + 1) i v :=
  congrArg (fun T : Op x.H => T v) (D.step j i)

private theorem level_step_on_source (j : ℕ) (i : ι) (v : x.H.E) :
    D.level (j + 1) i (S v) = S (D.level j i v) := by
  have hid : S.toContinuousLinearMap.adjoint (S v) = v :=
    congrArg (fun T : Op x.H => T v) S.adjoint_comp_self
  rw [← level_step_apply D, hid]

private def stepIsometry (j : ℕ) (i : ι) :
    (D.level j i).toLinearMap.range →ₗᵢ[ℂ] (D.level (j + 1) i).toLinearMap.range where
  toFun v := ⟨S v, by
    obtain ⟨w, hw⟩ := v.property
    refine ⟨S w, ?_⟩
    change D.level (j + 1) i (S w) = S v.val
    change D.level j i w = v.val at hw
    exact (level_step_on_source D j i w).trans (congrArg S hw)⟩
  map_add' u v := Subtype.ext (S.map_add (u : x.H.E) (v : x.H.E))
  map_smul' a v := Subtype.ext (S.map_smul a (v : x.H.E))
  norm_map' v := S.norm_map (v : x.H.E)

/-- Recover the graph-bound inputs from the canonical isometry and its projections. -/
def shiftLevels : ShiftLevels x.H ι where
  level := D.level
  projection := D.projection
  apart := D.apart
  successor j i := LinearIsometryEquiv.ofSurjective (stepIsometry D j i) (by
    intro v
    obtain ⟨w, hw⟩ := v.property
    refine ⟨⟨D.level j i (S.toContinuousLinearMap.adjoint w), ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
    change S (D.level j i (S.toContinuousLinearMap.adjoint w)) = v.val
    exact (level_step_apply D j i w).trans hw)

theorem shiftLevels_shift : (shiftLevels D).shift = S := by
  apply LinearIsometry.ext
  intro v
  let A := shiftLevels D
  apply (targetSum A v).unique
  apply ((sourceSum A v).mapL S.toContinuousLinearMap).congr_fun
  intro a
  cases a with
  | none =>
    have h := (mem_complement_iff A _).mp (coordinates A v none).property
    exact (D.identityOutside _ h).symm
  | some a =>
    rcases a with ⟨j, i⟩
    rfl

private theorem level_zero_of_head_zero (i : ι) (h : D.level 0 i = 0) (j : ℕ) :
    D.level j i = 0 := by
  induction j with
  | zero => exact h
  | succ j ih => rw [← D.step j i, ih, mul_zero, zero_mul]

end Chain

private def growth (m : ℕ) : ℝ := (scale m) ^ (5/3:ℝ)

private theorem growth_nonneg (m : ℕ) : 0 ≤ growth m := by
  unfold growth scale
  positivity

private theorem le_growth (m : ℕ) : (m : ℝ) ≤ growth m := by
  by_cases hm : m = 0
  · subst m
    simpa only [Nat.cast_zero] using growth_nonneg 0
  · have h : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hscale : (m : ℝ) ≤ scale m := le_self_pow₀ h (by decide : (4 : ℕ) ≠ 0)
    calc
      _ ≤ (scale m) ^ (1 : ℝ) := (Real.rpow_one _).symm ▸ hscale
      _ ≤ growth m := Real.rpow_le_rpow_of_exponent_le (h.trans hscale) (by norm_num)

private theorem summable_inverseSquare : Summable (fun m : ℕ => (1 + (m : ℝ)) ^ (-2 : ℝ)) := by
  have h := (summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ (-2 : ℝ)) 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num))
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using h

private theorem inverseSquare_le {a t : ℝ} (ha : 0 < a) {m : ℕ} (hm : (m : ℝ) ≤ t) :
    (1 + a * t) ^ (-2 : ℝ) ≤ (min 1 a) ^ (-2 : ℝ) * (1 + (m : ℝ)) ^ (-2 : ℝ) := by
  have hmin : 0 < min 1 a := lt_min one_pos ha
  have hle : min 1 a * (1 + (m : ℝ)) ≤ 1 + a * t := by
    rw [mul_add, mul_one]
    exact add_le_add (min_le_left _ _) ((mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Nat.cast_nonneg m)).trans (mul_le_mul_of_nonneg_left hm ha.le))
  rw [← Real.mul_rpow hmin.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hmin (by positivity)) hle (by norm_num)

private theorem summable_inverseFourth_max {a : ℝ} (ha : 0 < a) :
    Summable (fun z : ℕ × ℕ => (1 + a * (max z.1 z.2 : ℕ)) ^ (-4 : ℝ)) := by
  let r (m : ℕ) := (min 1 a) ^ (-2 : ℝ) * (1 + (m : ℝ)) ^ (-2 : ℝ)
  have hr : Summable r := summable_inverseSquare.mul_left _
  have hr0 (m : ℕ) : 0 ≤ r m := by unfold r; positivity
  have hprod : Summable (fun z : ℕ × ℕ => r z.1 * r z.2) := by
    refine (summable_prod_of_nonneg (fun z => mul_nonneg (hr0 z.1) (hr0 z.2))).mpr ⟨?_, ?_⟩
    · intro m
      exact hr.mul_left (r m)
    · simp_rw [tsum_mul_left]
      exact hr.mul_right _
  refine hprod.of_nonneg_of_le (fun z => Real.rpow_nonneg (by positivity) _) ?_
  intro z
  have hbase : 0 < 1 + a * (max z.1 z.2 : ℕ) := by positivity
  rw [show (-4 : ℝ) = (-2 : ℝ) + (-2 : ℝ) by norm_num, Real.rpow_add hbase]
  exact mul_le_mul (inverseSquare_le ha (by exact_mod_cast le_max_left z.1 z.2))
    (inverseSquare_le ha (by exact_mod_cast le_max_right z.1 z.2))
    (Real.rpow_nonneg hbase.le _) (hr0 _)

private theorem linear_band_ratio {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    1 + b * t ≤ (1 + b / a) * (1 + a * t) ^ (1 : ℝ) := by
  rw [Real.rpow_one, mul_add, mul_one, ← mul_assoc]
  have h₀ := div_nonneg hb ha.le
  have h₁ : b ≤ (1 + b / a) * a := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ ha.ne']
    linarith
  exact add_le_add (le_add_of_nonneg_right h₀) (mul_le_mul_of_nonneg_right h₁ ht)

/-- The two dimensionful ordinary-energy estimates at each nonnegative order. -/
def TwoSidedOrdinaryGraph {x : Realized c} (S : Iso x.H x.H) : Prop :=
  ∀ r ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ v : (x.F.energy.power q).domain,
    x.F.energy.graphBound r (S v) (C * ‖x.F.energy.power q v‖) ∧
      x.F.energy.graphBound r (S.toContinuousLinearMap.adjoint v) (C * ‖x.F.energy.power q v‖)

private theorem graph_of_bands {ι : Type} {S : Iso x.H x.H} (D : Chain x ι S) (l u : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hlu : ∀ i, l i ≤ u i)
    (support : ∀ i j v, x.F.energy.P (Icc (l i) (u i)) (D.level j i v) = D.level j i v)
    {C k : ℝ} (hC : 0 < C) (upper : ∀ i, 1 + u i ≤ C * (1 + l i) ^ (1 : ℝ))
    (inverse : Summable fun i => (1 + l i) ^ (-k)) : TwoSidedOrdinaryGraph S := by
  have h := BindingShiftGraphBounds.twoSided_of_polynomial_bands (shiftLevels D) x.F.energy
    (ordinaryEnergy_nonnegative x) l u hl hlu support hC upper inverse
  rw [shiftLevels_shift D] at h
  exact h

/-- First-chain graph control before choosing the installed assignment. -/
theorem first_chain_graph_of_support {S : Iso x.H x.H} (D : Chain x ℕ S)
    (p : Body.Calibration b) (first : ℕ) (strip : ℕ → ℕ)
    (weight : ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ m ≥ first,
      lo * growth m ≤ strip m ∧ (strip m : ℝ) + 1 ≤ hi * growth m)
    (zeroHead : ∀ m < first, D.level 0 m = 0)
    (head : ∀ m ≥ first, ∀ S, MeasurableSet S →
      (∀ d ∈ GlobalRowSpans.energyWindow (p.κ ^ (-8/3 : ℝ)) m, c.mass * d ∈ S) →
      ∀ v, x.F.energy.P S (D.level 0 m v) = D.level 0 m v)
    (copies : ∀ m j, ∀ v, ∃ V : Vacancy x (stripWindow (strip m)),
      V.reads (D.level (j + 1) m v)) : TwoSidedOrdinaryGraph S := by
  obtain ⟨lo, hi, hlo, hhi, hstrip⟩ := weight
  let K := p.κ ^ (-8/3:ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos p.price.1 _
  let a := c.mass * min (K / 4) lo
  let B := c.mass * max (2 * K) hi
  have ha : 0 < a := mul_pos mass_pos (lt_min (by positivity) hlo)
  have hB : 0 < B := mul_pos mass_pos (hhi.trans_le (le_max_right _ _))
  have haB : a ≤ B := by
    apply mul_le_mul_of_nonneg_left _ (mass_pos (c := c)).le
    exact (min_le_left _ _).trans ((by linarith : K / 4 ≤ 2 * K).trans (le_max_left _ _))
  apply graph_of_bands D (fun m => a * growth m) (fun m => B * growth m)
  · intro m
    exact mul_nonneg ha.le (growth_nonneg m)
  · intro m
    exact mul_le_mul_of_nonneg_right haB (growth_nonneg m)
  · intro m j v
    by_cases hm : first ≤ m
    · cases j with
      | zero =>
        apply head m hm _ measurableSet_Icc _ v
        intro d hd
        refine ⟨?_, ?_⟩
        · rw [show a * growth m = c.mass * (min (K / 4) lo * growth m) by ring]
          apply mul_le_mul_of_nonneg_left _ (mass_pos (c := c)).le
          calc
            _ ≤ (K / 4) * growth m :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (growth_nonneg m)
            _ = K * growth m / 4 := by ring
            _ ≤ d := hd.1
        · rw [show B * growth m = c.mass * (max (2 * K) hi * growth m) by ring]
          apply mul_le_mul_of_nonneg_left _ (mass_pos (c := c)).le
          exact hd.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (growth_nonneg m))
      | succ j =>
        obtain ⟨V, hV⟩ := copies m j v
        refine vacancy_fixes_energy V measurableSet_Icc ?_ hV
        intro d hd
        have hs := hstrip m hm
        refine ⟨?_, ?_⟩
        · rw [show a * growth m = c.mass * (min (K / 4) lo * growth m) by ring]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (min_le_right _ _) (growth_nonneg m)).trans
              (hs.1.trans hd.1)) (mass_pos (c := c)).le
        · rw [show B * growth m = c.mass * (max (2 * K) hi * growth m) by ring]
          exact mul_le_mul_of_nonneg_left
            (hd.2.le.trans (hs.2.trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (growth_nonneg m))))
            (mass_pos (c := c)).le
    · rw [level_zero_of_head_zero D m (zeroHead m (lt_of_not_ge hm)) j, zero_apply, map_zero]
  · exact show 0 < 1 + B / a by positivity
  · intro m
    exact linear_band_ratio ha hB.le (growth_nonneg m)
  · exact (summable_inverseSquare.mul_left ((min 1 a) ^ (-2 : ℝ))).of_nonneg_of_le
      (fun m => Real.rpow_nonneg (by have := growth_nonneg m; positivity) _)
      (fun m => inverseSquare_le ha (le_growth m))

/-- The first shift and its adjoint use the common calibrated head enclosure
and the exact assigned first-copy strips. -/
theorem first_chain_graph (D : Binding M) {first : ℕ}
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first)
    (hfirst : first ≤ M.first) : TwoSidedOrdinaryGraph M.I₁ := by
  apply first_chain_graph_of_support D.firstChain p M.first D.firstStrip D.firstWeight
  · intro m hm
    rw [D.firstHead, fixed_zero_before_start D.compression hm]
  · intro m hm U hU hband v
    rw [D.firstHead]
    exact fixedRow_fixes_energy D.compression enclosure hfirst hU hband v
  · intro m j v
    exact ⟨D.firstVacancy m j, D.firstWave m j v⟩

private theorem le_half_scale {m : ℕ} (hm : 1024 ≤ m) : (m : ℝ) ≤ scale m / 2 := by
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : 2 * (m : ℝ) ≤ (m : ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (m : ℝ) - 2 by linarith) (Nat.cast_nonneg m)]
  have hpow : (m : ℝ)^2 ≤ ((m : ℝ)^2)^2 :=
    le_self_pow₀ (one_le_pow₀ (show (1 : ℝ) ≤ m by linarith)) (by decide : (2 : ℕ) ≠ 0)
  unfold scale
  linarith only [hm2.trans hpow, show ((m : ℝ)^2)^2 = (m : ℝ)^4 by ring]

/-- Only rows with index at most the strip index can contribute to a large
assigned strip. Rows below the assignment floor contribute zero. -/
theorem assigned_head_zero_of_strip_lt_row (D : Binding M) (hfirst : 1024 ≤ M.first)
    {m i : ℕ} (hi : i < m) : D.assignedChain.level 0 (m, i) = 0 := by
  have hz : M.compressed.P (stripWindow i) * D.compression.fixed m = 0 := by
    by_cases hm : M.first ≤ m
    · let W := RowTableBlocks.window m
      have hblock : M.compressed.P W * D.compression.fixed m = D.compression.fixed m :=
        D.compression.blockSpectrum m
      have hI : MeasurableSet (stripWindow i) := measurableSet_Ico
      have hW : MeasurableSet W := RowTableBlocks.measurableSet_window m
      have hnull : stripWindow i ∩ W = ∅ := Set.not_nonempty_iff_eq_empty.mp (by
        rintro ⟨d, hd, hw⟩
        have hm' := hfirst.trans hm
        have hdlo : (m : ℝ) ≤ d := ((le_half_scale hm').trans (block_lower_ge hm')).trans hw.1
        have hdi : (i : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hi
        exact (not_lt_of_ge (hdi.trans hdlo)) hd.2)
      have hzero : M.compressed.P ∅ = 0 := by
        apply ContinuousLinearMap.ext
        intro w
        exact (lawZero M.compressed MeasurableSet.empty w).mp measure_empty
      calc
        _ = M.compressed.P (stripWindow i) * (M.compressed.P W * D.compression.fixed m) := by
          rw [hblock]
        _ = 0 := by
          rw [← mul_assoc, ← M.compressed.inter (stripWindow i) W hI hW, hnull, hzero, zero_mul]
    · rw [fixed_zero_before_start D.compression (lt_of_not_ge hm), mul_zero]
  rw [D.assignedHead m i, hz]
  simp [pullOp]

/-- Assigned-chain graph control on the physical ranges at every depth. -/
theorem assigned_chain_graph_of_support {S : Iso x.H x.H} (D : Chain x (ℕ × ℕ) S)
    (zeroHead : ∀ m i, i < m → D.level 0 (m, i) = 0)
    (copies : ∀ m i j, ∀ v, ∃ V : Vacancy x (stripWindow i), V.reads (D.level j (m, i) v)) :
    TwoSidedOrdinaryGraph S := by
  have ha : 0 < c.mass := mass_pos
  let l (z : ℕ × ℕ) := c.mass * (max z.1 z.2 : ℕ)
  let u (z : ℕ × ℕ) := c.mass * ((max z.1 z.2 : ℕ) + 1 : ℝ)
  apply graph_of_bands D l u
  · intro z
    exact mul_nonneg ha.le (Nat.cast_nonneg _)
  · intro z
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le
  · rintro ⟨m, i⟩ j v
    by_cases hm : m ≤ i
    · obtain ⟨V, hV⟩ := copies m i j v
      refine vacancy_fixes_energy V measurableSet_Icc ?_ hV
      intro d hd
      simp only [l, u, max_eq_right hm]
      exact ⟨mul_le_mul_of_nonneg_left hd.1 ha.le, mul_le_mul_of_nonneg_left hd.2.le ha.le⟩
    · rw [level_zero_of_head_zero D (m, i) (zeroHead m i (lt_of_not_ge hm)) j, zero_apply, map_zero]
  · exact show 0 < 1 + c.mass by positivity
  · intro z
    dsimp only [l, u]
    rw [Real.rpow_one]
    nlinarith only [mul_nonneg (mul_nonneg ha.le ha.le) (Nat.cast_nonneg (α := ℝ) (max z.1 z.2))]
  · exact summable_inverseFourth_max ha

/-- Bound the assigned shift and its adjoint on the full row-strip index. -/
theorem assigned_chain_graph (D : Binding M) (hfirst : 1024 ≤ M.first) :
    TwoSidedOrdinaryGraph M.I₂ :=
  assigned_chain_graph_of_support D.assignedChain
    (fun _ _ h => assigned_head_zero_of_strip_lt_row D hfirst h)
    (fun m i j v => ⟨D.assignedVacancy i m j, D.assignedWave m i j v⟩)

theorem frozen_assignment_graph {j : ℕ} (G : FixedCompression.Inputs p x j)
    (K : FixedCompression.Completion G f) (D : Binding (FixedCompression.assignment G K)) :
    TwoSidedOrdinaryGraph K.I₁ ∧ TwoSidedOrdinaryGraph K.I₂ :=
  ⟨first_chain_graph D G.enclosure (le_max_right 1024 j),
    assigned_chain_graph D (le_max_left 1024 j)⟩

end QG.Scalar.Binding.PhysicalBindingShiftGraph
