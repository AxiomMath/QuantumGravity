import QG.Canonical.BlackHoles.HighClock
import QG.Scalar.Integration.Operations.RegisteredClockControls
import QG.Spectral.Forms
import QG.Witness.MatrixEntries
import QG.Recognition.Fourier
import QG.Recognition.ScalarLaws

/-! The first moment of the actual high-clock input at the registered speed. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Recognition
open QG.Scalar.Barriers (apertureStep)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

private theorem lineVectorEq (L : Line) {v w : L.H.E}
    (h : L.Y v =ᵐ[volume] L.Y w) : v = w := by
  apply ext_inner_left ℂ
  intro z
  rw [(L.inner z v).2, (L.inner z w).2]
  apply integral_congr_ae
  filter_upwards [h] with u hu
  rw [hu]

private theorem highClock_seed (d : Canonical.BH.HighClock x f J) (j : ℕ) :
    ‖d.y j‖ = 1 ∧
    (∀ᵐ u ∂d.line.X.law (d.y j), |u| / Δ d.s j ≤ 1 / 4) ∧
    (fun u : ℝ => d.line.Y (d.y j) (-u)) =ᵐ[volume] d.line.Y (d.y j) := by
  obtain ⟨_, hEven, _, _, _, _, _, hInitial⟩ := d.initial
  obtain ⟨hNorm, p, C, _, hp, hSeed⟩ := hInitial j
  refine ⟨hNorm, ?_, ?_⟩
  · let A : Set ℝ := {u | |u| / Δ d.s j ≤ 1 / 4}
    have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
    have hFix : d.line.X.P A (d.y j) = d.y j := by
      apply lineVectorEq d.line
      refine (d.line.position A hA _).trans ?_
      filter_upwards [hSeed] with u hu
      by_cases hmem : u ∈ A
      · exact Set.indicator_of_mem hmem _
      · have hu' : 1 / 4 ≤ |u| / Δ d.s j := le_of_not_ge hmem
        rw [Set.indicator_of_notMem hmem, hu, hp.2.2.2.2 _ hu', sub_self, mul_zero, zero_smul]
    have hLaw := projLaw d.line.X hA (d.y j)
    rw [hFix] at hLaw
    change ∀ᵐ u ∂d.line.X.law (d.y j), u ∈ A
    rw [hLaw]
    exact ae_restrict_mem hA
  · have hReflect := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [hReflect.ae_eq_comp hSeed, hSeed] with u hu hu'
    change d.line.Y (d.y j) (-u) = (C * (1 - p (|-u| / Δ d.s j))) • d.w (-u) at hu
    rw [hu, hu', abs_neg, hEven u]

private theorem line_momentum_even (L : Line) (y : L.H.E)
    (hEven : (fun u : ℝ => L.Y y (-u)) =ᵐ[volume] L.Y y) (t : ℝ) :
    ⟪y, L.P.bounded (forward 1 t) y⟫_ℂ = ⟪y, L.P.bounded (forward 1 (-t)) y⟫_ℂ := by
  have hTranslate (s : ℝ) :
      ⟪y, L.P.bounded (forward 1 s) y⟫_ℂ = ∫ u, conj (L.Y y u) * L.Y y (u - s) := by
    rw [(L.inner y _).2]
    apply integral_congr_ae
    filter_upwards [L.momentum s y] with u hu
    rw [hu]
  rw [hTranslate, hTranslate]
  let g : ℝ → ℂ := fun u => conj (L.Y y u) * L.Y y (u - t)
  have hReflect := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hShift := (measurePreserving_sub_right (volume : Measure ℝ) (-t)).quasiMeasurePreserving
  calc
    (∫ u, conj (L.Y y u) * L.Y y (u - t)) = ∫ u, g (-u) :=
      (hReflect.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g).symm
    _ = ∫ u, conj (L.Y y u) * L.Y y (u - (-t)) := by
      apply integral_congr_ae
      filter_upwards [hEven, hShift.ae_eq_comp hEven] with u hu hv
      change L.Y y (-(u - (-t))) = L.Y y (u - (-t)) at hv
      change conj (L.Y y (-u)) * L.Y y (-u - t) =
        conj (L.Y y u) * L.Y y (u - (-t))
      rw [hu, show -u - t = -(u - (-t)) by ring, hv]

private theorem line_momentum_law_even (L : Line) (y : L.H.E)
    (hEven : (fun u : ℝ => L.Y y (-u)) =ᵐ[volume] L.Y y) :
    Measure.map (fun u : ℝ => -u) (L.P.law y) = L.P.law y := by
  let := L.P.finite y
  let := (L.P.law y).isFiniteMeasure_map (fun u : ℝ => -u)
  apply forwardDetermines (by norm_num : 0 < (1 : ℝ))
  intro t
  rw [integral_map measurable_neg.aemeasurable (forwardBB 1 t).1.aestronglyMeasurable]
  have hForward (u : ℝ) : forward 1 t (-u) = forward 1 (-t) u := by
    simp only [forward, mul_neg, neg_mul]
  simp_rw [hForward]
  rw [← boundedDiag L.P (forwardBB 1 (-t)), ← boundedDiag L.P (forwardBB 1 t)]
  exact (line_momentum_even L y hEven t).symm

private theorem smoothTransition_reflect (u : ℝ) :
    Real.smoothTransition (1 - u) = 1 - Real.smoothTransition u := by
  unfold Real.smoothTransition
  rw [show 1 - (1 - u) = u by ring]
  rw [add_comm (expNegInvGlue (1 - u)) (expNegInvGlue u)]
  field_simp [(Real.smoothTransition.pos_denom u).ne']
  ring

private theorem registeredClockSpeed_odd : Function.Odd registeredClockSpeed := by
  intro t
  have hL (u : ℝ) : apertureStep (-2) (-1) u = Real.smoothTransition (u + 2) := by
    unfold apertureStep
    congr 1
    ring
  have hR (u : ℝ) : apertureStep 1 2 u = Real.smoothTransition (u - 1) := by
    unfold apertureStep
    congr 1
    ring
  simp only [registeredClockSpeed, hL, hR]
  rw [show -t + 2 = 1 - (t - 1) by ring, show -t - 1 = 1 - (t + 2) by ring,
    smoothTransition_reflect, smoothTransition_reflect]
  ring

private theorem realSymbolBB {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ u, |g u| ≤ C) : IsBoundedBorel (fun u => (g u : ℂ)) := by
  refine ⟨(Complex.continuous_ofReal.comp hg).measurable, C, fun u => ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hC u

private theorem highClock_momentum_zero (d : Canonical.BH.HighClock x f J) (j : ℕ)
    (hSpeed : d.s.B = registeredClockSpeed) :
    ⟪d.y j, d.line.P.bounded (fun p => (d.s.B p : ℂ)) (d.y j)⟫_ℂ = 0 := by
  let g : ℝ → ℂ := fun p => (d.s.B p : ℂ)
  let μ := d.line.P.law (d.y j)
  have hg : IsBoundedBorel g := by
    have h := (d.s.speed.2.1 0).continuous
    obtain ⟨C, hC⟩ := d.s.speed.1.exists_bound_of_continuous h
    exact realSymbolBB h (by simpa only [Real.norm_eq_abs] using hC)
  have hLaw : Measure.map (fun p : ℝ => -p) μ = μ :=
    line_momentum_law_even d.line (d.y j) (highClock_seed d j).2.2
  have hOdd (p : ℝ) : g (-p) = -g p := by
    simp only [g, hSpeed, registeredClockSpeed_odd p, Complex.ofReal_neg]
  change ⟪d.y j, d.line.P.bounded g (d.y j)⟫_ℂ = 0
  rw [boundedDiag d.line.P hg]
  change (∫ p, g p ∂μ) = 0
  apply CharZero.eq_neg_self_iff.mp
  calc
    (∫ p, g p ∂μ) = ∫ p, g p ∂Measure.map (fun p : ℝ => -p) μ := by rw [hLaw]
    _ = ∫ p, g (-p) ∂μ := integral_map measurable_neg.aemeasurable hg.1.aestronglyMeasurable
    _ = -(∫ p, g p ∂μ) := by simp_rw [hOdd, integral_neg]

private theorem boundedRealAdjoint {H : Hilbert} (S : Spectrum H) {g : ℝ → ℝ}
    (hg : IsBoundedBorel (fun u => (g u : ℂ))) :
    (S.bounded (fun u => (g u : ℂ))).adjoint = S.bounded (fun u => (g u : ℂ)) := by
  rw [boundedAdj S hg]
  congr 1
  funext u
  simp [Pi.star_apply]

private theorem splitPairZero {H K L : Hilbert} (A : Split H K L) (v : H.E) :
    A.pair v 0 = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [A.inner, inner_zero_right, mul_zero]

private theorem highClock_rawMean_of_momentum_zero
    (d : Canonical.BH.HighClock x f J) {j : ℕ} (hj : d.s.floor ≤ j) (v : x.H.E)
    (hMomentum : ⟪d.y j, d.line.P.bounded (fun p => (d.s.B p : ℂ)) (d.y j)⟫_ℂ = 0) :
    let E := Canonical.BH.bandProject d.data j
    let Ce := d.data.C.bounded (fun u => ↑(min (2 * r j) (max (r j / 2) u))) * E
      + r j • (1 - E)
    rawMean (d.block j) ((d.join j).pair v (d.y j)) = (⟪v, Ce v⟫_ℂ).re := by
  intro E Ce
  let A := d.join j
  let y := d.y j
  let z := A.pair v y
  let θ : ℝ → ℝ := fun u => |u| / Δ d.s j
  let ca : ℝ → ℝ := fun u => Real.cos (Real.pi * d.s.b (θ u) / 2)
  let cb : ℝ → ℝ := fun u => Real.sin (Real.pi * d.s.b (θ u) / 2)
  let cq : ℝ → ℝ := fun u => d.s.q (θ u)
  let a₀ := d.line.X.bounded (fun u => (ca u : ℂ))
  let b₀ := d.line.X.bounded (fun u => (cb u : ℂ))
  let q₀ := d.line.X.bounded (fun u => (cq u : ℂ))
  let P := d.line.P.bounded (fun p => (d.s.B p : ℂ))
  let a := A.right.pull a₀
  let b := A.right.pull b₀
  let q := A.right.pull q₀
  let clock := A.right.pull P
  obtain ⟨Q, hQ⟩ := d.clock j hj
  obtain ⟨_, D, _, hGenerator, _⟩ := hQ
  let T := A.left.pull Q
  let H₀ := A.left.pull Ce + clockSpeed d.s j •
    (T * clock + (1 - T) * ((2 : ℝ)⁻¹ • (q * clock + clock * q)))
  let security := D.bounded (fun t => (r j * d.s.clip (t / r j) : ℝ))
  have hOperator : (d.block j).operator = everywhere (a * H₀ * a + b * security * b) :=
    hGenerator

  have hθ : Continuous θ := by unfold θ; fun_prop
  have hbCont := (d.s.trigger.2.2.1 0).continuous.comp hθ
  have hqCont := (d.s.trigger.1.2.1 0).continuous.comp hθ
  have haBB : IsBoundedBorel (fun u => (ca u : ℂ)) :=
    realSymbolBB (by unfold ca; fun_prop) (fun _ => Real.abs_cos_le_one _)
  have hbBB : IsBoundedBorel (fun u => (cb u : ℂ)) :=
    realSymbolBB (by unfold cb; fun_prop) (fun _ => Real.abs_sin_le_one _)
  have hqBB : IsBoundedBorel (fun u => (cq u : ℂ)) := by
    rcases d.s.trigger.1 with ⟨_, _, hmono, hzero, hone⟩
    apply realSymbolBB hqCont
    intro u
    have hLower : 0 ≤ d.s.q (θ u) := by
      rw [← hzero (min 1 (θ u)) (min_le_left _ _)]
      exact hmono (min_le_right _ _)
    have hUpper : d.s.q (θ u) ≤ 1 := by
      rw [← hone (max 2 (θ u)) (le_max_left _ _)]
      exact hmono (le_max_right _ _)
    change |d.s.q (θ u)| ≤ 1
    rwa [abs_of_nonneg hLower]

  obtain ⟨hNorm, hSupport, _⟩ := highClock_seed d j
  have hFlat (u : ℝ) (hu : θ u ≤ 1 / 4) : d.s.b (θ u) = 0 :=
    d.s.trigger.2.2.2.2.1 _ (hu.trans (by norm_num))
  have hQuiet (u : ℝ) (hu : θ u ≤ 1 / 4) : d.s.q (θ u) = 0 :=
    d.s.trigger.1.2.2.2.1 _ (hu.trans (by norm_num))
  have hZero : d.line.X.bounded (0 : ℝ → ℂ) = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (boundedNorm d.line.X (bbConst 0) le_rfl (by simp)) (norm_nonneg _)
  have ha₀ : a₀ y = y := by
    refine (boundedCongr d.line.X haBB bbOne ?_).trans (boundedOne d.line.X y)
    filter_upwards [hSupport] with u hu
    simp [ca, hFlat u hu]
  have hb₀ : b₀ y = 0 := by
    calc
      b₀ y = d.line.X.bounded 0 y := by
        apply boundedCongr d.line.X hbBB (bbConst 0)
        filter_upwards [hSupport] with u hu
        simp [cb, hFlat u hu]
      _ = 0 := by rw [hZero, zero_apply]
  have hq₀ : q₀ y = 0 := by
    calc
      q₀ y = d.line.X.bounded 0 y := by
        apply boundedCongr d.line.X hqBB (bbConst 0)
        filter_upwards [hSupport] with u hu
        simp [cq, hQuiet u hu]
      _ = 0 := by rw [hZero, zero_apply]
  have ha : a z = z := by
    change A.right.pull a₀ (A.pair v y) = z
    rw [A.second, ha₀]
  have hb : b z = 0 := by
    change A.right.pull b₀ (A.pair v y) = 0
    rw [A.second, hb₀, splitPairZero A]
  have hq : q z = 0 := by
    change A.right.pull q₀ (A.pair v y) = 0
    rw [A.second, hq₀, splitPairZero A]
  have haAdj : a.adjoint = a := by
    change (A.right.pull a₀).adjoint = A.right.pull a₀
    rw [← Witness.pullAdjoint A.right.toOperation, boundedRealAdjoint d.line.X haBB]
  have hqAdj : q₀.adjoint = q₀ := boundedRealAdjoint d.line.X hqBB

  have hCentral : ⟪z, A.left.pull Ce z⟫_ℂ = ⟪v, Ce v⟫_ℂ := by
    change ⟪A.pair v y, A.left.pull Ce (A.pair v y)⟫_ℂ = _
    rw [A.first, A.inner, inner_self_eq_norm_sq_to_K, hNorm]
    simp
  have hTrigger : ⟪z, (T * clock) z⟫_ℂ = 0 := by
    change ⟪A.pair v y, A.left.pull Q (A.right.pull P (A.pair v y))⟫_ℂ = 0
    rw [A.second, A.first, A.inner, hMomentum, mul_zero]
  have hQuietInner (w : x.H.E) : ⟪z, A.pair w (q₀ (P y))⟫_ℂ = 0 := by
    change ⟪A.pair v y, A.pair w (q₀ (P y))⟫_ℂ = 0
    rw [A.inner, ← ContinuousLinearMap.adjoint_inner_left, hqAdj, hq₀, inner_zero_left, mul_zero]
  have hClockQ : (clock * q) z = 0 := by
    change clock (q z) = 0
    rw [hq, map_zero]
  have hMixed : ⟪z, ((1 - T) * ((2 : ℝ)⁻¹ • (q * clock + clock * q))) z⟫_ℂ = 0 := by
    change ⟪z, (1 - T) (((2 : ℝ)⁻¹ • (q * clock + clock * q)) z)⟫_ℂ = 0
    rw [smul_apply, add_apply, hClockQ, add_zero, ← Complex.coe_smul, map_smul, inner_smul_right,
      sub_apply, one_apply_eq_self, inner_sub_right]
    have hPair : (q * clock) z = A.pair v (q₀ (P y)) := by
      change A.right.pull q₀ (A.right.pull P (A.pair v y)) = _
      rw [A.second, A.second]
    rw [hPair, A.first, hQuietInner, hQuietInner, sub_self, mul_zero]
  have hCore : ⟪z, H₀ z⟫_ℂ = ⟪v, Ce v⟫_ℂ := by
    change ⟪z, A.left.pull Ce z + clockSpeed d.s j •
      ((T * clock) z + ((1 - T) * ((2 : ℝ)⁻¹ • (q * clock + clock * q))) z)⟫_ℂ = _
    rw [inner_add_right, hCentral, ← Complex.coe_smul (clockSpeed d.s j), inner_smul_right,
      inner_add_right, hTrigger, hMixed]
    simp

  let K := a * H₀ * a + b * security * b
  have hGraph : Graph (d.block j).operator z (K z) := by
    rw [hOperator]
    exact (everywhereGraph K).mpr rfl
  have hEntry : ⟪z, K z⟫_ℂ = ⟪v, Ce v⟫_ℂ := by
    change ⟪z, a (H₀ (a z)) + b (security (b z))⟫_ℂ = _
    simp only [ha, hb, map_zero, add_zero]
    rw [← ContinuousLinearMap.adjoint_inner_left, haAdj, ha, hCore]
  change (∫ e, e ∂(d.block j).law z) = _
  rw [← QG.Spectral.operatorPair hGraph, hEntry]

/-- The raw first moment at an active bin equals the clipped central expectation
on the actual joined input. -/
theorem highClock_rawMean (d : Canonical.BH.HighClock x f J)
    {j : ℕ} (hj : d.s.floor ≤ j) (v : x.H.E) (hSpeed : d.s.B = registeredClockSpeed) :
    let E := Canonical.BH.bandProject d.data j
    let Ce := d.data.C.bounded (fun u => ↑(min (2 * r j) (max (r j / 2) u))) * E
      + r j • (1 - E)
    rawMean (d.block j) ((d.join j).pair v (d.y j)) = (⟪v, Ce v⟫_ℂ).re :=
  highClock_rawMean_of_momentum_zero d hj v (highClock_momentum_zero d j hSpeed)

end QG.Scalar.Integration
