import QG.Scalar.Fields.Peierls.WaitFirstVariation
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Flow.ScaleCalculus

/-! Closing cancels the first variation of the actual canonical history. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.TangentBuffer Canonical.BH.RegularFlow Boson
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem freeFlight_add_amp (t : ℝ) (u v : Amp) :
    freeFlight t (u + v) = freeFlight t u + freeFlight t v := by
  funext k i
  simp only [freeFlight, Pi.add_apply, mul_add]

private theorem freeFlight_zero_amp (t : ℝ) : freeFlight t (0 : Amp) = 0 := by
  funext k i
  simp [freeFlight]

private def freeEndpoint (c : Constants) (d : History) : Amp :=
  ((dated d).map (fun a => freeFlight a.2 (energyData c a.1))).sum

private theorem freeEndpoint_smooth (c : Constants) (d : History) :
    SmoothEnergy (freeEndpoint c d) := by
  intro m
  unfold freeEndpoint
  induction dated d with
  | nil => exact x_zero m
  | cons a tail ih =>
    simp only [List.map_cons, List.sum_cons]
    exact x_add (freeFlight_X a.2 (Canonical.CarrierLabels.smoothLabels c a.1 m)) ih

private theorem follow_first_variation {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) (d : History) {U : Set ℝ} (hU : IsOpen U) (h₀ : 0 ∈ U)
    {y : ℝ → Amp} (hy : SmoothFamily y U) (hy₀ : y 0 =ᵐ[volume] 0)
    {v : Amp} (hv : X 2 v) (hd : HasDerivAt (coordinates 2 ∘ y) (coordinates 2 v) 0) :
    HasDerivAt (fun b => coordinates 2 (Canonical.follow e (scaled b d) (y b)))
      (coordinates 2 (freeFlight (duration d) v + freeEndpoint c d)) 0 := by
  induction d generalizing U y v with
  | nil =>
    simpa only [scaled, List.map_nil, Canonical.follow, List.foldl_nil, duration, List.sum_nil,
      freeFlight_zero, freeEndpoint, dated, add_zero, Function.comp_def] using hd
  | cons a tail ih =>
    let k (b : ℝ) := y b + energyData c (b • a.1)
    have hk : SmoothFamily k U := by
      simpa only [k, energyData_smul] using
        smoothFamily_scaled_kick hy (Canonical.CarrierLabels.smoothLabels c a.1)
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
    have hvE : X 2 (energyData c a.1) := Canonical.CarrierLabels.smoothLabels c a.1 2
    have hv₁ : X 2 v₁ := x_add hv hvE
    have hkick : HasDerivAt (coordinates 2 ∘ k) (coordinates 2 v₁) 0 := by
      rw [show coordinates 2 v₁ = coordinates 2 v + coordinates 2 (energyData c a.1)
        from coordinates_add hv hvE]
      have hlinear := (hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 (energyData c a.1))
      refine (hd.add (by simpa only [one_smul] using hlinear)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_mem_set.mpr (hU.mem_nhds h₀)] with b hb
      change coordinates 2 (y b + energyData c (b • a.1)) =
        coordinates 2 (y b) + b • coordinates 2 (energyData c a.1)
      rw [energyData_smul, coordinates_add (hy.1 b hb 2) (x_smul b hvE), coordinates_smul b hvE]
    let z (b : ℝ) := e.flow (k b) a.2
    have hz : SmoothFamily z N.domain := smoothFamily_wait (e := e) N htime
    have hz₀ : z 0 =ᵐ[volume] 0 :=
      ((e.evolution (k 0) δ (hk.1 0 h₀) hsize hδ).2.1 _ (zero_development e hk₀ _) _
        htime).symm
    have hzd := buffered_wait_first e N hδ hsize hk₀ hv₁ hkick htime
    have htail := ih N.openDomain N.centre hz hz₀ (freeFlight_X a.2 hv₁) hzd
    have hfree : freeFlight (duration tail) (freeFlight a.2 v₁) + freeEndpoint c tail =
        freeFlight (duration (a :: tail)) v + freeEndpoint c (a :: tail) := by
      simp only [v₁, duration, List.map_cons, List.sum_cons, freeEndpoint, dated,
        freeFlight_add_amp, freeFlight_add_time, add_assoc]
    rw [hfree] at htail
    simpa only [z, k, scaled, List.map_cons, Canonical.follow, List.foldl_cons] using htail

/-- The first variation from vacuum is the sum of the exactly propagated
linear kicks, in the order-two energy coordinates. -/
theorem scaled_history_first_variation {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) (d : History) :
    HasDerivAt (fun b => coordinates 2 (Canonical.follow e (scaled b d)))
      (coordinates 2 (((dated d).map (fun a => freeFlight a.2 (energyData c a.1))).sum)) 0 := by
  have hy : SmoothFamily (fun _ : ℝ => (0 : Amp)) univ :=
    ⟨fun _ _ => x_zero, fun m => contDiffOn_const⟩
  have hd : HasDerivAt (coordinates 2 ∘ fun _ : ℝ => (0 : Amp)) (coordinates 2 0) 0 := by
    simpa only [Function.comp_def, coordinates_zero] using (hasDerivAt_const (0 : ℝ) (coordinates 2 (0 : Amp)))
  simpa only [freeFlight_zero_amp, zero_add, freeEndpoint] using
    follow_first_variation e d isOpen_univ (mem_univ _) hy EventuallyEq.rfl (x_zero 2) hd

private theorem freeEndpoint_toEnergy (c : Constants) (d : History) :
    freeEndpoint c d =
      toEnergy c (((dated d).map (fun a => freeFlight a.2 (amplitude c.hbar a.1))).sum) := by
  unfold freeEndpoint
  induction dated d with
  | nil =>
    funext k i
    simp [toEnergy, weightedAmp]
  | cons a tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    funext k i
    simp only [energyData, freeFlight, toEnergy, weightedAmp, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul]
    ring

/-- The vanishing free endpoint of a closing history cancels its first
canonical endpoint variation. -/
theorem closing_first_variation {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) (d : History) (hclose : closing c d) :
    deriv (fun b : ℝ => coordinates 0 (Canonical.follow e (scaled b d))) 0 = 0 := by
  have he : freeEndpoint c d =ᵐ[volume] 0 := by
    rw [freeEndpoint_toEnergy]
    filter_upwards [hclose.2] with k hk
    simp [toEnergy, weightedAmp, hk]
  have hfirst := scaled_history_first_variation e d
  change HasDerivAt _ (coordinates 2 (freeEndpoint c d)) 0 at hfirst
  rw [Canonical.SmallBranch.coordinates_congr (freeEndpoint_smooth c d 2) (x_zero 2) he,
    coordinates_zero] at hfirst
  obtain ⟨ε, hε, _, hy, _⟩ := scaled_history_smooth e d
  have hd := (scaleBase.comp scaleBase).hasFDerivAt.comp_hasDerivAt 0 hfirst
  rw [map_zero] at hd
  refine (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [eventually_mem_set.mpr (Metric.ball_mem_nhds (0 : ℝ) hε)] with b hb
  exact (coordinates_lower (m := 0) (hy.1 b hb 1)).trans
    (congrArg scaleBase (coordinates_lower (m := 1) (hy.1 b hb 2)))

/-- Every closing history admits its actual canonical return wave, with
the ordinary and energy-coordinate cubic remainder on the same scale. -/
theorem returnWave_of_closing {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (d : History) (hclose : closing c d) :
    ∃ r, Canonical.ReturnWave e d r :=
  returnWave_of_first_vanishes e d (closing_first_variation e d hclose)

end QG.Scalar.Fields
