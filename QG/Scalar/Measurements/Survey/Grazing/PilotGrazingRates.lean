import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs

/-! Gradient rates on an order-two jet ball chosen before the size of the chart derivatives. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Filter QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open scoped Classical Topology ContDiff
open QG.Scalar.Laboratory.PilotGrazingDatePairs
open private candidateLine_hasDerivAt candidateLine_local from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs
open private smooth_velocity from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2048

variable {c : Constants}

/-- The weak jet bounds of `gradient_rate_bounds` on a radius supplied in advance. -/
private theorem gradient_rate_bounds_on (F : EinsteinFlow c) {r A M : ℝ}
    (hrG : r ≤ F.gradient.radius) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hUniform : ∀ y, inBall r y → ∀ n ≤ 3,
      ‖iteratedFDeriv ℝ n (physicalRiesz ∘ F.gradient.load) (coordinates 2 y)‖ ≤ A) :
    ∃ B ≥ 0, ∃ D ≥ 0,
    ∀ {y a b d v : Amp}, inBall r y → SmoothEnergy y → xNorm 4 y ≤ M →
      SmoothEnergy a → xNorm 3 a ≤ M → SmoothEnergy b → xNorm 3 b ≤ M →
      SmoothEnergy d → xNorm 3 d ≤ M → SmoothEnergy v →
      SmoothEnergy (gradientRate F y a v) ∧
      SmoothEnergy (gradientSecondRate F y a b d v) ∧
      normAmp (gradientRate F y a v) ≤ B * normAmp v ∧
      normAmp (gradientSecondRate F y a b d v) ≤ 2 * B * normAmp v ∧
      SmoothEnergy (vectorField (gradientRate F y a v)) ∧
      normAmp (vectorField (gradientRate F y a v)) ≤ D * xNorm 1 v := by
  let G := F.gradient
  obtain ⟨B, hB, hZero⟩ := G.jet_word_weak_bound (N := 3) hM hA 0
  obtain ⟨D, hD, hOne⟩ := G.jet_word_weak_bound (N := 3) hM hA 1
  refine ⟨B, hB, (Fintype.card Axis : ℝ) * D, by positivity, ?_⟩
  intro y a b d v hy hys hy4 ha ha3 hb hb3 hd hd3 hv
  have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le hrG⟩
  have hy3 : xNorm 3 y ≤ M := ((lower_X (by decide) (hys 4)).2).trans hy4
  have h2b {u : Amp} (hu : SmoothEnergy u) (hb : xNorm 3 u ≤ M) :
      xNorm 2 u ≤ M := (lower_X (by decide) (hu 3)).2.trans hb
  have hrate (a : Amp) (ha : SmoothEnergy a) (ha3 : xNorm 3 a ≤ M) :
      SmoothEnergy (gradientRate F y a v) ∧ normAmp (gradientRate F y a v) ≤ B * normAmp v := by
    let u : Fin 2 → Amp := ![a,v]
    have hu (i : Fin 2) : SmoothEnergy (u i) := by fin_cases i <;> assumption
    have hu2 (i : Fin 2) (hi : i ≠ 1) : xNorm 2 (u i) ≤ M := by
      fin_cases i
      · exact h2b ha ha3
      · exact (hi rfl).elim
    refine ⟨G.jet_smoothEnergy hyG hys hu, ?_⟩
    have h := hZero (by decide : 2 + 0 ≤ 3) hyG hys hy3 (hUniform y hy) hu 1 hu2 Fin.elim0
    simpa only [PilotGrazingFlightInsertions.gradientRate, u, spatialWord_zero, xNorm_zero_eq_normAmp, Matrix.cons_val_one,
      Matrix.cons_val_zero] using h
  obtain ⟨haSmooth, haBound⟩ := hrate a ha ha3
  obtain ⟨hdSmooth, hdBound⟩ := hrate d hd hd3
  let u : Fin 3 → Amp := ![a,b,v]
  have hu (i : Fin 3) : SmoothEnergy (u i) := by fin_cases i <;> assumption
  have hu2 (i : Fin 3) (hi : i ≠ 2) : xNorm 2 (u i) ≤ M := by
    fin_cases i
    · exact h2b ha ha3
    · exact h2b hb hb3
    · exact (hi rfl).elim
  have habSmooth := G.jet_smoothEnergy hyG hys hu
  have habBound : normAmp (G.jet y u) ≤ B * normAmp v := by
    have h := hZero (by decide : 3 + 0 ≤ 3) hyG hys hy3 (hUniform y hy) hu 2 hu2 Fin.elim0
    have huv : u 2 = v := rfl
    simpa only [huv, spatialWord_zero, xNorm_zero_eq_normAmp] using h
  have hvSmooth := smooth_velocity haSmooth
  refine ⟨haSmooth, fun m => x_add (habSmooth m) (hdSmooth m), haBound, ?_, hvSmooth, ?_⟩
  · calc
      _ ≤ normAmp (G.jet y u) + normAmp (gradientRate F y d v) := by
        simpa only [gradientSecondRate, u, xNorm_zero_eq_normAmp] using
          xNorm_add_le (habSmooth 0) (hdSmooth 0)
      _ ≤ B * normAmp v + B * normAmp v := add_le_add habBound hdBound
      _ = _ := by ring
  · let U : Fin 2 → Amp := ![a,v]
    have hU (i : Fin 2) : SmoothEnergy (U i) := by fin_cases i <;> assumption
    have hU3 (i : Fin 2) (hi : i ≠ 1) : xNorm 3 (U i) ≤ M := by
      fin_cases i
      · exact ha3
      · exact (hi rfl).elim
    have hsp (j : Axis) : xNorm 0 (spatialAxis j (gradientRate F y a v)) ≤ D * xNorm 1 v := by
      have h := hOne (by decide : 2 + 1 ≤ 3) hyG hys hy4 (hUniform y hy) hU 1 hU3
        (Fin.cons j Fin.elim0)
      simpa only [PilotGrazingFlightInsertions.gradientRate, U, spatialWord_cons, spatialWord_zero, Fin.cons_zero,
        xNorm_zero_eq_normAmp, Matrix.cons_val_one, Matrix.cons_val_zero] using h
    rw [← xNorm_zero_eq_normAmp]
    calc
      _ ≤ ∑ j : Axis, xNorm 0 (spatialAxis j (gradientRate F y a v)) :=
        (vectorField_bound_of_spatial 0 (fun j => (spatialAxis_bound 0 j (haSmooth 1)).1)).2
      _ ≤ ∑ _j : Axis, D * xNorm 1 v := Finset.sum_le_sum fun j _ => hsp j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Use the direction reconstruction of `registered_gradient_rates`
after choosing the common ball of physical gradient jets. -/
theorem pilotGrazingRates (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.gradient.radius ∧ ∀ M ≥ (0:ℝ), ∃ B ≥ 0, ∃ V ≥ 0,
      ∀ {z : Param → Amp} {O : Set Param} {D time : ℝ},
      let Y (p : Param × ℝ) := F.flow (z p.1) p.2
      let U := O ×ˢ Ioo (-D) D
      let C := Real.sqrt (Fintype.card Component)
      IsOpen O → Icc 0 time ⊆ Ioo (-D) D →
      (∀ p ∈ U, SmoothEnergy (Y p)) →
      (∀ m, ContDiffOn ℝ 3 (coordinates m ∘ Y) U) →
      (∀ p ∈ U, inBall r (Y p) ∧ xNorm 4 (Y p) ≤ M) →
      (∀ p ∈ U, ∀ a : Param, ‖a‖ = 1 →
        C * ‖fderiv ℝ (coordinates 3 ∘ Y) p (a,0)‖ ≤ M) →
      (∀ p ∈ U, ∀ a b : Param, ‖a‖ = 1 → ‖b‖ = 1 →
        C * ‖fderiv ℝ (fderiv ℝ (coordinates 3 ∘ Y)) p (b,0) (a,0)‖ ≤ M) →
      ∀ a b : Param, ‖a‖ = 1 → ‖b‖ = 1 →
      ∃ Yₐ : SolvedDirection F z O D a, ∃ Yᵦ : SolvedDirection F z O D b,
      ∃ Yₐᵦ : Param × ℝ → Amp,
        (∀ p ∈ O, ∀ q ∈ Ioo (-D) D, HasDerivAt
          (fun h : ℝ => coordinates 2 (Yₐ.value (p + h • b, q))) (coordinates 2 (Yₐᵦ (p, q))) 0) ∧
        ∀ p ∈ O, ∀ q ∈ Icc 0 time, ∀ w, SmoothEnergy w →
          let g := gradientRate F (Y (p,q)) (Yₐ.value (p,q)) w
          let g₂ := gradientSecondRate F (Y (p,q)) (Yᵦ.value (p,q)) (Yₐ.value (p,q)) (Yₐᵦ (p,q)) w
          let vel := vectorField (gradientRate F (Y (p,q)) (Yᵦ.value (p,q)) w)
          SmoothEnergy g ∧ SmoothEnergy g₂ ∧ normAmp g ≤ B * normAmp w ∧
          normAmp g₂ ≤ 2 * B * normAmp w ∧ SmoothEnergy vel ∧ normAmp vel ≤ V * xNorm 1 w := by
  obtain ⟨r, hr, hrF, hUniform⟩ := F.gradient.jet_uniform
  obtain ⟨A, hA, hJet⟩ := hUniform 3
  refine ⟨r, hr, hrF, ?_⟩
  intro M hM
  obtain ⟨B, hB, V, hV, hg⟩ := gradient_rate_bounds_on F hrF hA.le hM hJet
  refine ⟨B, hB, V, hV, ?_⟩
  intro z O D time
  dsimp only
  intro hO htime hY cY hbase hfirst hmixed a b ha hb
  obtain ⟨Yₐ, Yᵦ, Yₐᵦ, hYₐᵦ, hdₐᵦ⟩ := solved_directions_of_joint F hO hY cY a b
  refine ⟨Yₐ, Yᵦ, Yₐᵦ, (fun p hp q hq => hdₐᵦ p hp q hq 2), ?_⟩
  let Y (p : Param × ℝ) := F.flow (z p.1) p.2
  let U := O ×ˢ Ioo (-D) D
  have hU : IsOpen U := hO.prod isOpen_Ioo
  have hline (p v : Param) (q : ℝ) :
      HasDerivAt (fun h : ℝ => (p + h • v, q)) (v,0) 0 :=
    (candidateLine_hasDerivAt p v).prodMk (hasDerivAt_const 0 q)
  have hcoordinate {v : Param} (V : SolvedDirection F z O D v)
      (p : Param) (q : ℝ) (hp : p ∈ O) (hq : q ∈ Ioo (-D) D) :
      coordinates 3 (V.value (p,q)) = fderiv ℝ (coordinates 3 ∘ Y) (p,q) (v,0) := by
    have hmem : (p,q) ∈ U := ⟨hp,hq⟩
    have hd : DifferentiableAt ℝ (coordinates 3 ∘ Y) (p,q) :=
      ((cY 3).differentiableOn (by decide) _ hmem).differentiableAt (hU.mem_nhds hmem)
    have hd' : HasDerivAt (fun h : ℝ => coordinates 3 (Y (p + h • v,q)))
        (fderiv ℝ (coordinates 3 ∘ Y) (p,q) (v,0)) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline p v q) (by simp)
    exact (V.derivative p hp q hq 3).unique hd'
  intro p hp q hq w hw
  have hq' := htime hq
  have hp' : (p,q) ∈ U := ⟨hp,hq'⟩
  have h₁ : xNorm 3 (Yₐ.value (p,q)) ≤ M :=
    (xNorm_le_coordinates (Yₐ.smooth _ hp' 3)).trans (by
      rw [hcoordinate Yₐ p q hp hq']
      exact hfirst _ hp' a ha)
  have h₂ : xNorm 3 (Yᵦ.value (p,q)) ≤ M :=
    (xNorm_le_coordinates (Yᵦ.smooth _ hp' 3)).trans (by
      rw [hcoordinate Yᵦ p q hp hq']
      exact hfirst _ hp' b hb)
  have h₁₂ : xNorm 3 (Yₐᵦ (p,q)) ≤ M := by
    have cD := (cY 3).fderiv_of_isOpen (m := 1) hU (by decide)
    have hd := (cD.differentiableOn one_ne_zero _ hp').differentiableAt (hU.mem_nhds hp')
    have hder := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline p b q) (by simp)).clm_apply
      (hasDerivAt_const (0 : ℝ) (a,0))
    have hder' : HasDerivAt (fun h : ℝ => coordinates 3 (Yₐ.value (p + h • b,q)))
        (fderiv ℝ (fderiv ℝ (coordinates 3 ∘ Y)) (p,q) (b,0) (a,0)) 0 := by
      apply (hder.congr_deriv (by simp [Y])).congr_of_eventuallyEq
      obtain ⟨ρ,hρ,hu⟩ := candidateLine_local hO hp b
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hρ) hρ] with h hh
      exact hcoordinate Yₐ _ q (hu hh) hq'
    exact (xNorm_le_coordinates (hYₐᵦ _ hp' 3)).trans (by
      rw [(hdₐᵦ p hp q hq' 3).unique hder']
      exact hmixed _ hp' a b ha hb)
  have h₁' := Yₐ.smooth _ hp'
  have h₂' := Yᵦ.smooth _ hp'
  have hm := hYₐᵦ _ hp'
  have hr₁ := hg (hbase _ hp').1 (hY _ hp') (hbase _ hp').2 h₁' h₁ h₂' h₂ hm h₁₂ hw
  have hr₂ := hg (hbase _ hp').1 (hY _ hp') (hbase _ hp').2 h₂' h₂ h₁' h₁ hm h₁₂ hw
  exact ⟨hr₁.1, hr₂.2.1, hr₁.2.2.1, hr₂.2.2.2.1, hr₂.2.2.2.2⟩

end QG.Scalar.Measurements.Stations
