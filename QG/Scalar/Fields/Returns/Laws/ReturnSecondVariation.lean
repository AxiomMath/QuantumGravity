import QG.Scalar.Fields.Peierls.WaitSecondVariation
import QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
import QG.Scalar.Fields.Returns.Laws.ClosingPulse

/-! Propagation of the second vacuum variation through canonical kicks and waits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.TangentBuffer Canonical.BH.RegularFlow Boson
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

/-- Carry the second derivative in order-zero energy coordinates along the
history. A kick changes only the first variation. -/
def followSecondVariation (G : Phase → Phase) (c : Constants) : History → Amp → Phase → Phase
  | [], _, q => q
  | a :: tail, v, q =>
    let v₁ := v + energyData c a.1
    let q₁ := phaseFreeFlight a.2 q +
      ∫ s in 0..a.2, flightSpeed (a.2-s) (vacuumGradientSecond G (coordinates 2 (freeFlight s v₁)))
    followSecondVariation G c tail (freeFlight a.2 v₁) q₁

variable {c : Constants} {C : Chart c}

private theorem follow_second_variation (e : Canonical.Evolution C)
    {G : Phase → Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    (d : History) {U : Set ℝ} (hU : IsOpen U) (h₀ : (0 : ℝ) ∈ U)
    {y : ℝ → Amp} (hy : SmoothFamily y U) (hy₀ : y 0 =ᵐ[volume] 0)
    {v : Amp} (hv : X 2 v) (hd : HasDerivAt (coordinates 2 ∘ y) (coordinates 2 v) 0) :
    iteratedDeriv 2 (fun b => coordinates 0 (Canonical.follow e (scaled b d) (y b))) 0 =
      followSecondVariation G c d v (iteratedDeriv 2 (coordinates 0 ∘ y) 0) := by
  induction d generalizing U y v with
  | nil => rfl
  | cons a tail ih =>
    let k (b : ℝ) := y b + energyData c (b • a.1)
    have hvE := Canonical.CarrierLabels.smoothLabels c a.1
    have hk : SmoothFamily k U := by
      simpa only [k, energyData_smul] using smoothFamily_scaled_kick hy hvE
    have hk₀ : k 0 =ᵐ[volume] 0 := by
      simpa only [k, energyData_smul, zero_smul, add_zero] using hy₀
    let δ := min e.small (e.time / (|a.2| + 1))
    have hden : 0 < |a.2| + 1 := by positivity
    have hδ : δ ∈ Ioc 0 e.small :=
      ⟨lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hden), min_le_left _ _⟩
    have htime : |a.2| ≤ e.time / δ := by
      apply (le_div_iff₀ hδ.1).mpr
      have hmul := (le_div_iff₀ hden).mp (min_le_right e.small (e.time / (|a.2| + 1)))
      nlinarith [hδ.1]
    have hsize : xNorm 6 (k 0) ≤ δ := by
      refine (xNorm_le_coordinates (hk.1 0 h₀ 6)).trans ?_
      rw [Canonical.SmallBranch.coordinates_congr (hk.1 0 h₀ 6) (x_zero 6) hk₀,
        coordinates_zero, norm_zero, mul_zero]
      exact hδ.1.le
    obtain ⟨N⟩ := familyBuffer e hU h₀ hk hsize hδ
    let v₁ := v + energyData c a.1
    have hv₁ : X 2 v₁ := x_add hv (hvE 2)
    have hlinear (m : ℕ) : (coordinates m ∘ k) =ᶠ[𝓝 0]
        (coordinates m ∘ y) + fun b => b • coordinates m (energyData c a.1) := by
      filter_upwards [hU.mem_nhds h₀] with b hb
      change coordinates m (y b + energyData c (b • a.1)) =
        coordinates m (y b) + b • coordinates m (energyData c a.1)
      rw [energyData_smul, coordinates_add (hy.1 b hb m) (x_smul b (hvE m)), coordinates_smul b (hvE m)]
    have hlin (m : ℕ) (b : ℝ) :
        HasDerivAt (fun x : ℝ => x • coordinates m (energyData c a.1))
          (coordinates m (energyData c a.1)) b := by
      simpa only [one_smul] using (hasDerivAt_id' b).smul_const (coordinates m (energyData c a.1))
    have hkick : HasDerivAt (coordinates 2 ∘ k) (coordinates 2 v₁) 0 := by
      rw [show coordinates 2 v₁ = coordinates 2 v + coordinates 2 (energyData c a.1)
        from coordinates_add hv (hvE 2)]
      exact (hd.add (hlin 2 0)).congr_of_eventuallyEq (hlinear 2)
    have hkick₂ : iteratedDeriv 2 (coordinates 0 ∘ k) 0 = iteratedDeriv 2 (coordinates 0 ∘ y) 0 := by
      have hc : ContDiffAt ℝ 2 (coordinates 0 ∘ y) 0 :=
        ((hy.2 0 0 h₀).contDiffAt (hU.mem_nhds h₀)).of_le (by simp)
      have hl : ContDiff ℝ 2 (fun b : ℝ => b • coordinates 0 (energyData c a.1)) :=
        contDiff_id.smul contDiff_const
      have hconst : deriv (fun b : ℝ => b • coordinates 0 (energyData c a.1)) =
          fun _ : ℝ => coordinates 0 (energyData c a.1) :=
        funext fun b => (hlin 0 b).deriv
      have hl₂ : iteratedDeriv 2 (fun b : ℝ => b • coordinates 0 (energyData c a.1)) 0 = 0 := by
        rw [show 2 = 1 + 1 by decide, iteratedDeriv_succ', hconst, iteratedDeriv_one, deriv_const]
      rw [(hlinear 0).iteratedDeriv_eq 2, iteratedDeriv_add hc hl.contDiffAt, hl₂, add_zero]
    let z (b : ℝ) := e.flow (k b) a.2
    have hz : SmoothFamily z N.domain := smoothFamily_wait (e := e) N htime
    have hz₀ : z 0 =ᵐ[volume] 0 :=
      ((e.evolution (k 0) δ (hk.1 0 h₀) hsize hδ).2.1 _ (zero_development e hk₀ _) _
        htime).symm
    have hzd := buffered_wait_first e N hδ hsize hk₀ hv₁ hkick htime
    have hzd₂ := buffered_wait_second e N hδ hsize hk₀ hv₁ hkick hG hGeq hGid htime
    rw [hkick₂] at hzd₂
    have htail := ih N.openDomain N.centre hz hz₀ (freeFlight_X a.2 hv₁) hzd
    change iteratedDeriv 2 _ 0 = followSecondVariation G c tail _
      (iteratedDeriv 2 (fun b => coordinates 0 (e.flow (k b) a.2)) 0) at htail
    rw [hzd₂] at htail
    simpa only [z, k, scaled, List.map_cons, Canonical.follow, List.foldl_cons, followSecondVariation, v₁]
      using htail

/-- The exact second variation from vacuum is the oriented Duhamel
recursion over the free first variations of the kick-and-wait list. -/
theorem scaled_history_second_variation (e : Canonical.Evolution C)
    {G : Phase → Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p) (d : History) :
    iteratedDeriv 2 (fun b => coordinates 0 (Canonical.follow e (scaled b d))) 0 =
      followSecondVariation G c d 0 0 := by
  have hy : SmoothFamily (fun _ : ℝ => (0 : Amp)) univ :=
    ⟨fun _ _ => x_zero, fun _ => contDiffOn_const⟩
  have hd : HasDerivAt (coordinates 2 ∘ fun _ : ℝ => (0 : Amp)) (coordinates 2 0) 0 := by
    simpa only [Function.comp_def, coordinates_zero] using (hasDerivAt_const (0 : ℝ) (coordinates 2 (0 : Amp)))
  simpa only [Function.comp_def, iteratedDeriv_const, Nat.reduceEqDiff, ite_false] using
    follow_second_variation e hG hGeq hGid d isOpen_univ (mem_univ _) hy EventuallyEq.rfl (x_zero 2) hd

/-- For the actual two-kick closing pulse the final zero wait contributes
no quadratic source. The only source is on the first signed wait. -/
theorem closingPulse_second_variation (e : Canonical.Evolution C)
    {G : Phase → Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) :
    iteratedDeriv 2 (fun b => coordinates 0 (Canonical.follow e (scaled b (closingPulse c T z hz)))) 0 =
      ∫ s in 0..T, flightSpeed (T-s)
        (vacuumGradientSecond G (coordinates 2 (freeFlight s (energyData c z)))) := by
  rw [scaled_history_second_variation e hG hGeq hGid]
  simp only [closingPulse, followSecondVariation, zero_add, map_zero, phaseFreeFlight_zero,
    intervalIntegral.integral_same, add_zero]

/-- The closing pulse coefficient in the weighted Taylor theorem is half
the oriented second variation of its first wait. -/
theorem closingPulse_quadratic_coefficient (e : Canonical.Evolution C)
    {G : Phase → Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) :
    ∃ rE : Amp, SmoothEnergy rE ∧
      coordinates 0 rE = (2 : ℝ)⁻¹ • ∫ s in 0..T, flightSpeed (T-s)
        (vacuumGradientSecond G (coordinates 2 (freeFlight s (energyData c z)))) ∧
      ∀ m, ∃ B, ∀ᶠ b in 𝓝 0,
        let u := Canonical.follow e (scaled b (closingPulse c T z hz)) - b ^ 2 • rE
        Canonical.Regular e (scaled b (closingPulse c T z hz)) ∧
        X m u ∧ xNorm m u ≤ B * |b| ^ 3 := by
  let d := closingPulse c T z hz
  obtain ⟨rE, hr, hcoeff, hrem⟩ := scaled_history_return_taylor e d
    (closing_first_variation e d (closingPulse_closing c T z hz))
  refine ⟨rE, hr, ?_, fun m => ?_⟩
  · rw [hcoeff 0, closingPulse_second_variation e hG hGeq hGid]
  · obtain ⟨B, _, hB⟩ := hrem m
    exact ⟨B, hB⟩

/-- Every canonical return wave for a closing history has the computed
second variation as its energy-coordinate coefficient. -/
theorem closing_returnWave_coefficient {x : Realized c} (e : Canonical.Background x)
    {d : History} (hclose : closing c d) {r : Amp} (hr : Canonical.ReturnWave e d r) :
    coordinates 0 (toEnergy c r) = (2 : ℝ)⁻¹ • iteratedDeriv 2
      (fun b : ℝ => coordinates 0 (Canonical.follow e (scaled b d))) 0 := by
  let y (b : ℝ) := Canonical.follow e (scaled b d)
  let F (b : ℝ) := coordinates 0 (y b)
  let p := coordinates 0 (toEnergy c r)
  obtain ⟨ε, hε, _, hy, hy₀⟩ := scaled_history_smooth e d
  have hball : Metric.ball (0 : ℝ) ε ∈ 𝓝 0 := Metric.ball_mem_nhds _ hε
  have hF₀ : F 0 = 0 := (Canonical.SmallBranch.coordinates_congr
    (hy.1 0 (mem_of_mem_nhds hball) 0) (x_zero 0) hy₀).trans (coordinates_zero 0)
  have hFc : ContDiffAt ℝ 3 F 0 :=
    ((hy.2 0 0 (mem_of_mem_nhds hball)).contDiffAt hball).of_le (by simp)
  obtain ⟨_, _, hT⟩ := taylor_quadratic hFc hF₀ (closing_first_variation e d hclose)
  obtain ⟨B, hB⟩ := hr.2.2 0
  have hnorm : ∀ᶠ b in 𝓝[≠] (0 : ℝ), ‖F b - b ^ 2 • p‖ ≤ B * |b| ^ 3 := by
    filter_upwards [hB, (eventually_mem_set.mpr hball).filter_mono nhdsWithin_le_nhds] with b hb hbε
    let u := y b - b ^ 2 • toEnergy c r
    have hu : X 0 u := hb.2.2.1
    have he : coordinates 0 u = F b - b ^ 2 • p := by
      exact (coordinates_sub (hy.1 b hbε 0) (x_smul _ (hr.2.1 0))).trans
        (congrArg (F b - ·) (coordinates_smul _ (hr.2.1 0)))
    rw [← he]
    exact (coordinates_norm_le_xNorm hu).trans
      ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hb.2.2.2)
  have hnorm' : ∀ᶠ b in 𝓝 (0 : ℝ), ‖F b - b ^ 2 • p‖ ≤ B * |b| ^ 3 := by
    have hn := eventually_nhdsWithin_iff.mp hnorm
    filter_upwards [hn] with b hb
    by_cases h : b = 0
    · simp [h, hF₀]
    · exact hb h
  exact tendsto_nhds_unique (quadratic_tendsto hnorm') (quadratic_tendsto hT)

/-- The physical return wave of the two-kick pulse has energy amplitude
given by the quadratic Duhamel integral. -/
theorem closingPulse_returnWave_coefficient {x : Realized c} (e : Canonical.Background x)
    {G : Phase → Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r) :
    coordinates 0 (toEnergy c r) = (2 : ℝ)⁻¹ •
      ∫ s in 0..T, flightSpeed (T-s)
        (vacuumGradientSecond G (coordinates 2 (freeFlight s (energyData c z)))) := by
  rw [closing_returnWave_coefficient e (closingPulse_closing c T z hz) hr,
    closingPulse_second_variation e hG hGeq hGid]

/-- The quadratic coefficient of every actual closing pulse is determined by
the canonical gradient on the first free ray. -/
theorem closingPulse_returnWave_actual_gradient {x : Realized c} (e : Canonical.Background x)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r) :
    coordinates 0 (toEnergy c r) = (2 : ℝ)⁻¹ •
      ∫ s in 0..T, flightSpeed (T-s)
        (iteratedDeriv 2 (fun b : ℝ =>
          coordinates 2 (e.grad (b • freeFlight s (energyData c z)))) 0) := by
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension e
  rw [closingPulse_returnWave_coefficient e hG hGeq hGid T z hz hr]
  have hsrc (s : ℝ) := vacuumGradientSecond_eq_ray e hG hGeq
    (freeFlight_X s (Canonical.CarrierLabels.smoothLabels c z 2))
  simp only [hsrc]

end QG.Scalar.Fields
