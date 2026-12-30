import QG.Scalar.Geometry.Radial.Regularity.RadialRateInterpolation
import QG.Scalar.Geometry.Radial.Regularity.RadialRateZeroStress
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorMomentumRates

/-! Strong time continuity of the same screened affine phase rate at fixed smooth data. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Approximation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private def IsNativeRate (A : Canonical.BH.Continuation g J) (s : ℝ) (w : Amp)
    (N : NativeRateRows) : Prop :=
  (∀ a x, HasDerivAt (fun u => radialAffineScalarRate A s w a u x) (N a sc x) 0) ∧
  (∀ i j x, HasDerivAt (fun u => units.kappa * (radialAffineGenerator A s w u x).momentum i j)
    (N none (tt i j) x) 0) ∧
  (∀ a i j x, HasDerivAt (fun u =>
    partialD (fun y => units.kappa⁻¹ * (radialAffineGenerator A s w u y).metric i j) a x)
    (N (some a) (tt i j) x) 0)

private theorem native_order_seven (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (w : Amp) (hw : SmoothEnergy w) :
    ∃ B ≥ (0 : ℝ), ∃ N : ℝ → NativeRateRows,
      (∀ s ∈ K, IsNativeRate A s w (N s)) ∧
      (∀ s a c, SpatialLpJets 2 7 (N s a c)) ∧
      (∀ s ∈ K, ∀ a c l, l.length ≤ 7 →
        lpNorm (spatialDerivative (N s a c) l) 2 volume ≤ B) := by
  classical
  obtain ⟨B₀,hB₀,hS⟩ := HighScalar.radial_affine_scalar_generator_jet_price A hK 7 (by decide)
  obtain ⟨B₁,hB₁,hM⟩ := HighScalar.radial_affine_tensor_momentum_jet_price A hK 7 (by decide)
  obtain ⟨B₂,hB₂,hG⟩ := HighScalar.radial_affine_tensor_metric_gradient_jet_price A hK
    (m := 7) (by decide)
  choose S hS hSD using fun (s : K) a => hS s s.2 w hw a
  choose M hM hMB hMD using fun (s : K) => hM s s.2 w hw
  choose G hG hGD hGB using fun (s : K) a i j => hG s s.2 w hw a i j
  let X (s : K) (a : Option Axis) (c : ScalarModel.Component) : Function3 :=
    match a,c with
    | a,.inr _ => S s a
    | none,.inl (i,j) => M s (i,j)
    | some k,.inl (i,j) => G s k i j
  let N (s : ℝ) := if hs : s ∈ K then X ⟨s,hs⟩ else 0
  let B := (B₀+B₁+B₂)*xNorm 8 w
  have hB : 0 ≤ B := mul_nonneg (by linarith) (xNorm_nonneg _ _)
  refine ⟨B,hB,N,?_,?_,?_⟩
  · intro s hs
    simp only [N,dite_eq_left hs,IsNativeRate]
    exact ⟨hSD ⟨s,hs⟩, hMD ⟨s,hs⟩, hGD ⟨s,hs⟩⟩
  · intro s a c
    by_cases hs : s ∈ K
    · rw [show N s = X ⟨s,hs⟩ by simp [N,hs]]
      rcases c with ⟨i,j⟩ | ⟨⟩
      · cases a with
        | none => exact hM ⟨s,hs⟩ (i,j)
        | some k => exact hG ⟨s,hs⟩ k i j
      · exact ⟨(hS ⟨s,hs⟩ a).smooth,fun l hl => ((hS ⟨s,hs⟩ a).bound l hl).1⟩
    · rw [show N s = 0 by simp [N,hs]]
      exact SpatialLpJets.zero 2 7
  · intro s hs a c l hl
    rw [show N s = X ⟨s,hs⟩ by simp [N,hs]]
    rcases c with ⟨i,j⟩ | ⟨⟩
    · cases a with
      | none =>
        calc
          _ ≤ B₁ * xNorm 8 w := hMB ⟨s,hs⟩ (i,j) l hl
          _ ≤ B := mul_le_mul_of_nonneg_right (by linarith) (xNorm_nonneg _ _)
      | some k =>
        calc
          _ ≤ B₂ * xNorm 8 w := hGB ⟨s,hs⟩ k i j l hl
          _ ≤ B := mul_le_mul_of_nonneg_right (by linarith) (xNorm_nonneg _ _)
    · calc
        _ ≤ B₀ * xNorm 8 w := ((hS ⟨s,hs⟩ a).bound l hl).2
        _ ≤ B := mul_le_mul_of_nonneg_right (by linarith) (xNorm_nonneg _ _)

/-- The literal screened affine phase rate is strongly time continuous
in the completed order-six norm on every fixed smooth direction. -/
theorem radial_affine_phase_rate_continuousAt (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (F : ℝ → Phase)
    (hF : ∀ᶠ s in 𝓝 t, F s ∈ freeSpace ∧ RadialAffinePhaseRate A s w (F s)) :
    ContinuousAt F t := by
  classical
  let K := Icc (t - 1) (t + 1)
  have hK : IsCompact K := isCompact_Icc
  have hNear : ∀ᶠ s in 𝓝 t, s ∈ K := Icc_mem_nhds (by linarith) (by linarith)
  have ht := Filter.Eventually.self_of_nhds hNear
  obtain ⟨C,_,hDirections⟩ := radial_selected_direction_on_compact A hK
  choose r hr hW using fun s : K => hDirections s s.2 w hw
  let R (s : ℝ) := if hs : s ∈ K then r ⟨s,hs⟩ else r ⟨t,ht⟩
  let D : RateContinuity.LocalDirections A K C t w :=
    ⟨R,hNear.mono fun s hs => by simpa only [R,dite_eq_left hs] using hr ⟨s,hs⟩,
      hNear.mono fun s hs => by simpa only [R,dite_eq_left hs] using hW ⟨s,hs⟩⟩
  obtain ⟨B,hB,N,hRate,hN,hBound⟩ := native_order_seven A hK w hw
  have hZero (a : Option Axis) (c : ScalarModel.Component) : ContinuousLpRepresentativeAt 2 (fun s => N s a c) t := by
    rcases c with ⟨i,j⟩ | ⟨⟩
    · cases a with
      | none =>
        obtain ⟨d,hd⟩ := RateContinuity.tensor_momentum hK D i j
        apply (hd.tangentL2 True.intro).congr
        filter_upwards [hd.derivative,D.date,D.vector,hNear] with s hs hsD hsW hsK
        funext x
        have h := hs x
        change HasDerivAt (fun u => units.kappa * (radialAffineGenerator A
          (D.direction s).t (D.direction s).w u x).momentum i j) (d s x) 0 at h
        rw [hsD,hsW] at h
        exact h.unique ((hRate s hsK).2.1 i j x)
      | some a =>
        obtain ⟨d,hd⟩ := RateContinuity.tensor_metric_gradient hK D a i j
        apply (hd.tangentL2 True.intro).congr
        filter_upwards [hd.derivative,D.date,D.vector,hNear] with s hs hsD hsW hsK
        funext x
        have h := hs x
        change HasDerivAt (fun u => partialD (fun y => units.kappa⁻¹ *
          (radialAffineGenerator A (D.direction s).t (D.direction s).w u y).metric i j) a x)
          (d s x) 0 at h
        rw [hsD,hsW] at h
        exact h.unique ((hRate s hsK).2.2 a i j x)
    · obtain ⟨d,hd⟩ := RateContinuity.scalar hK D a
      apply (hd.tangentL2 True.intro).congr
      filter_upwards [hd.derivative,D.date,D.vector,hNear] with s hs hsD hsW hsK
      funext x
      have h := hs x
      have he (u : ℝ) : HighScalar.scalarRow a (D.direction s) u x =
          radialAffineScalarRate A s w a u x := by
        calc
          _ = radialAffineScalarRate A (D.direction s).t (D.direction s).w a u x := by
            cases a <;> rfl
          _ = _ := by rw [hsD,hsW]
      simp only [he] at h
      exact h.unique ((hRate s hsK).1 a x)
  exact radial_affine_phase_rate_continuousAt_of_native_words A t w F hF N
    (fun s a c => (hN s a c).lower (by decide)) (hNear.mono hRate)
    (fun a c l hl => physical_word_continuousAt_of_one_more (fun s => hN s a c) (hZero a c)
      ⟨B,hB,hNear.mono fun s hs l hl => by
        rw [Lp.norm_toLp,toReal_eLpNorm]
        exact hBound s hs a c l hl⟩ l hl)

end QG.Scalar.Geometry.Dirichlet
