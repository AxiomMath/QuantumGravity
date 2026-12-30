import QG.Scalar.Fields.Occupation.GuardSwitch
import QG.Scalar.Integration.ClockLines.RegisteredLineGuardMotion
import QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetryCalculus

/-! Radial motion of the installed sharp and smooth guards and the number rows. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open private lineGuardSectors lineGuard_frequency_isometry lineGuard_rounded_isometry
  lineShellEvent_motion from QG.Scalar.Integration.ClockLines.RegisteredLineGuardMotion

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}

private theorem lineGuard_radial_data (c : Constants) (s : Schedule)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    Guard.B c (R ∘ k) = Guard.B c k ∧
      Guard.square c s (R ∘ k) = Guard.square c s k ∧
      ‖c.length • (∑ i, (R ∘ k) i)‖ = ‖c.length • (∑ i, k i)‖ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Guard.B, sumEnergy, Function.comp_apply, lineGuard_frequency_isometry]
  · unfold Guard.square
    rw [lineGuard_rounded_isometry]
    apply tsum_congr
    intro j
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hLeg : Guard.leg c (R (k i)) = Guard.leg c (k i) :=
      congrArg rounded (lineGuard_frequency_isometry c R (k i))
    have hBand : Guard.band c j (R (k i)) ↔ Guard.band c j (k i) := by
      unfold Guard.band
      rw [hLeg]
    exact if_congr hBand (congrArg (fun t : ℝ => t ^ 2) hLeg) rfl
  · rw [← R.norm_map (c.length • (∑ i, k i)), map_smul, map_sum]
    rfl

private theorem lineShellReal_motion (M : RadialMotion) (A : ShellObservable ℝ)
    (hisom : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) n (k : Shell n), A.value n (R ∘ k) = A.value n k)
    (hbound : ∀ n k, A.value n k ∈ Icc (-1) 1)
    (T : Op x.H) (hwave : ∀ v n, ∀ᵐ k ∂volume,
      x.F.wave n (T v) k = A.value n k • x.F.wave n v k) :
    Function.Commute T (M.act x) := by
  let S := lineGuardSectors x
  let f (t : ℝ) := max (-1) (min 1 t)
  have hf : IsBoundedBorel (fun t => (f t : ℂ)) := by
    refine ⟨(measurable_const.max (measurable_const.min measurable_id)).complex_ofReal, 1, ?_⟩
    intro t
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf_eq (n : ℕ) (k : Shell n) : f (A.value n k) = A.value n k := by
    dsimp only [f]
    rw [min_eq_right (hbound n k).2, max_eq_right (hbound n k).1]
  have heq : T = (A.spectral S).bounded (fun t => (f t : ℂ)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [hwave v n, A.spectral_bounded S hf n v] with k hT hA
    exact hT.trans (hA.trans (congrArg (fun t : ℝ => (t : ℂ) • S.wave n v k)
      (hf_eq n k))).symm
  rw [heq, ← funext (M.realAction_apply x)]
  apply FittedRoundedSymmetry.bounded_real_commutes (M.realAction x) (A.spectral S) _ hf
  intro E hE
  rw [funext (M.realAction_apply x)]
  exact lineShellEvent_motion M (fun n => A.value n ⁻¹' E)
    (fun n => A.measurable n hE) (fun n π k => by rw [mem_preimage, mem_preimage, A.perm])
    (fun R n k => by rw [mem_preimage, mem_preimage, hisom]) _
    (fun v n => A.spectral_event S E hE n v)

/-- The sharp guard inherits the radial motion of its triple selector. -/
theorem lineGuard_sharp_motion (g : Guard.Cut x s J) (M : RadialMotion)
    (hM : ∀ E, MeasurableSet E → Function.Commute (g.M.P E) (M.act x)) :
    Function.Commute g.Pg (M.act x) := by
  let S := lineGuardSectors x
  let A := sharpProjection c s g.base J S
  have hA : Function.Commute A (M.act x) := by
    apply lineShellEvent_motion M (fun n => {k : Shell n | Guard.sharp c s g.base J k})
      (measurable_sharp c s g.base J)
    · intro n π k
      change (guardObservable c s).value n (k ∘ π) ∈ sharpRegion g.base J ↔
        (guardObservable c s).value n k ∈ sharpRegion g.base J
      rw [(guardObservable c s).perm]
    · intro R n k
      obtain ⟨hB, hSquare, hMomentum⟩ := lineGuard_radial_data c s R k
      change Guard.sharp c s g.base J (R ∘ k) ↔ Guard.sharp c s g.base J k
      simp only [Guard.sharp, lineGuard_rounded_isometry, hB, hSquare, hMomentum]
    · exact fun v n => sharpProjection_wave c s g.base J S v n
  have hPg : g.Pg = A * g.M.P (Ici 1) := by
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [g.region.2.2 v n,
      sharpProjection_wave c s g.base J S (g.M.P (Ici 1) v) n] with k hPg hA
    exact hPg.trans hA.symm
  rw [hPg]
  exact hA.comp_left (hM _ measurableSet_Ici)

/-- The smooth guard inherits the radial motion of its triple selector. -/
theorem lineGuard_switch_motion (g : Guard.Cut x s J) (M : RadialMotion)
    (hM : ∀ E, MeasurableSet E → Function.Commute (g.M.P E) (M.act x)) :
    Function.Commute g.guardOp (M.act x) := by
  let S := lineGuardSectors x
  let A := smoothMask c s g.base J g.steps S
  let Z : ShellObservable ℝ := {
    value := fun _ => Guard.smooth c s g.base J g.steps
    measurable := measurable_smooth c s g.base J g.steps
    perm := fun n π k => by
      change smoothSymbol g.base J g.steps ((guardObservable c s).value n (k ∘ π)) =
        smoothSymbol g.base J g.steps ((guardObservable c s).value n k)
      rw [(guardObservable c s).perm] }
  have hA : Function.Commute A (M.act x) := by
    apply lineShellReal_motion M Z
    · intro R n k
      obtain ⟨hB, hSquare, hMomentum⟩ := lineGuard_radial_data c s R k
      change Guard.smooth c s g.base J g.steps (R ∘ k) = Guard.smooth c s g.base J g.steps k
      simp only [Guard.smooth, lineGuard_rounded_isometry, hB, hSquare, hMomentum]
    · intro n k
      obtain ⟨hlo, hhi⟩ := smooth_bounds c s g.base J g.steps k
      exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hlo, hhi⟩
    · exact fun v n => smoothMask_wave c s g.base J g.steps S v n
  let B := tripleSwitch g.steps g.M
  have hB : Function.Commute B (M.act x) := by
    rw [← funext (M.realAction_apply x)]
    apply FittedRoundedSymmetry.bounded_real_commutes _ _ _ (triple_borel g.steps)
    intro E hE
    rw [funext (M.realAction_apply x)]
    exact hM E hE
  have hGuard : g.guardOp = A * B := by
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [g.switches.2.2 v n, smoothMask_wave c s g.base J g.steps S (B v) n]
      with k hG hA
    exact hG.trans hA.symm
  rw [hGuard]
  exact hA.comp_left hB

/-- The canonical first projection adds an invariant number cut to the sharp guard. -/
theorem lineGuard_first_motion (g : Guard.Cut x s J) (P : Op x.H) (hP : Guard.first g P)
    (M : RadialMotion)
    (hM : ∀ E, MeasurableSet E → Function.Commute (g.M.P E) (M.act x)) :
    Function.Commute P (M.act x) := by
  let S := lineGuardSectors x
  let A := numberCountProjection c S
  have hA : Function.Commute A (M.act x) := by
    apply lineShellEvent_motion M (fun n => {k : Shell n | Guard.inCount c k})
    · intro n
      exact measurableSet_le measurable_const
        (measurable_const.mul ((measurable_const.add (measurable_guardA c n)).pow_const 6))
    · intro n π k
      change Guard.inCount c (k ∘ π) ↔ Guard.inCount c k
      have hRound : Guard.A c (k ∘ π) = Guard.A c k := (roundedObservable c).perm n π k
      simp only [Guard.inCount, hRound]
    · intro R n k
      change Guard.inCount c (R ∘ k) ↔ Guard.inCount c k
      simp only [Guard.inCount, lineGuard_rounded_isometry]
    · exact fun v n => numberCountProjection_wave c S n v
  have hEq : P = A * g.Pg := by
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [hP.2.2.2.2 v n, numberCountProjection_wave c S n (g.Pg v)] with k hP hA
    exact hP.trans hA.symm
  rw [hEq]
  exact hA.comp_left (lineGuard_sharp_motion g M hM)

/-- Every installed number row commutes with radial motion. -/
theorem lineGuard_row_motion (g : Guard.Cut x s J) (i : ℕ) (M : RadialMotion) :
    Function.Commute (g.rows i) (M.act x) := by
  let A : ShellObservable ℝ := {
    value := fun _ k => Guard.numberRow c g.steps k i
    measurable := fun n => measurable_numberRow c g.steps n i
    perm := fun n π k => by
      have hRound : Guard.A c (k ∘ π) = Guard.A c k := (roundedObservable c).perm n π k
      simp only [numberRow_eq_profile, hRound] }
  apply lineShellReal_motion M A
  · intro R n k
    change Guard.numberRow c g.steps (R ∘ k) i = Guard.numberRow c g.steps k i
    simp only [numberRow_eq_profile, lineGuard_rounded_isometry]
  · intro n k
    exact abs_le.mp (numberRow_abs_le_one c g.steps k i)
  · exact g.split.1 i

end QG.Scalar.Integration.RegisteredClockBlocks
