import QG.Scalar.Scattering.LowerClock.LowerClockCartesianConjugate

/-! Transfer of the active radial limits through bounded conserving forms in output norm. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private spectatorRestVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_cartesianMeasure lowerClock_cartesianReturnCLM lowerClock_screenedColumns
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_restInputCLM from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private lowerClock_screenedConjugate lowerClock_screenedConjugateDifference
  lowerClock_screenedConjugateDifference_dual lowerClock_restConjugate_tendsto lowerClock_restConjugate
  from QG.Scalar.Scattering.LowerClock.LowerClockRestConjugate

set_option maxHeartbeats 950000

private abbrev LowerClockCartesianL2 (m n : ℕ) := Lp ℂ 2 (lowerClock_cartesianMeasure m n)

private def lowerClock_cartesianRow (c : Constants) (ϑ : Cutoff) (m n : ℕ) (i : Spins (2+m)) :
    lowerClock_screenedColumns m n →L[ℂ] LowerClockCartesianL2 m n :=
  (ContinuousLinearMap.proj i).comp (lowerClock_cartesianReturnCLM c ϑ m n)

private def lowerClock_rawColumn (ϑ : Cutoff) (m n : ℕ) (a : Spins n) (i : Spins (2+m)) :
    x.H.E →L[ℂ] LowerClockCartesianL2 m n :=
  (lowerClock_cartesianRow c ϑ m n i).comp (lowerClock_restInputCLM ϑ m n a)

private def lowerClock_conjugateColumn (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (a : Spins n) (i : Spins (2+m))
    (t : ℝ) : x.H.E →L[ℂ] LowerClockCartesianL2 m n :=
  (lowerClock_cartesianRow c ϑ m n i).comp ((lowerClock_screenedConjugate c ϑ w m n t).comp
    (lowerClock_restInputCLM ϑ m n a))

private def lowerClock_differenceColumn (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (a : Spins n)
    (i : Spins (2+m)) (out : Bool) (t : ℝ) : x.H.E →L[ℂ] LowerClockCartesianL2 m n :=
  (lowerClock_cartesianRow c ϑ m n i).comp ((lowerClock_screenedConjugateDifference c ϑ w m n out t).comp
    (lowerClock_restInputCLM ϑ m n a))

private theorem lowerClock_differenceColumn_apply (ϑ : Cutoff) (w : ℝ) (m n : ℕ)
    (a : Spins n) (i : Spins (2+m)) (out : Bool) (t : ℝ) (u : x.H.E) :
    lowerClock_differenceColumn ϑ w m n a i out t u =
      lowerClock_conjugateColumn ϑ w m n a i t u - (if out then Complex.I else -Complex.I) •
        lowerClock_rawColumn ϑ m n a i u := by
  simp only [lowerClock_differenceColumn, lowerClock_conjugateColumn, lowerClock_rawColumn, comp_apply,
    lowerClock_screenedConjugateDifference, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]

private theorem lowerClock_differenceColumn_strong (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) (m n : ℕ)
    (a : Spins n) (i : Spins (2+m)) (out : Bool) (u : x.H.E) :
    Tendsto (fun t => lowerClock_differenceColumn ϑ w m n a i out t u) (times out) (𝓝 0) := by
  let U := lowerClock_restInputCLM ϑ m n a u
  let D := lowerClock_screenedConjugateDifference c ϑ w m n out
  let R := lowerClock_cartesianRow c ϑ m n i
  have h : Tendsto (fun t => D t U) (times out) (𝓝 0) := by
    apply (Topology.IsInducing.subtypeVal.tendsto_nhds_iff).2
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun t => lowerClock_restConjugate c ϑ w m n t (U.val j) -
      (if out then Complex.I else -Complex.I) • U.val j) _ (𝓝 0)
    simpa only [sub_self] using
      (lowerClock_restConjugate_tendsto c ϑ w hw m n out (U.val j)).sub_const
        ((if out then Complex.I else -Complex.I) • U.val j)
  change Tendsto (⇑R ∘ fun t => D t U) (times out) (𝓝 0)
  have hh := R.continuous.tendsto 0
  rw [map_zero] at hh
  exact hh.comp h

private theorem lowerClock_differenceColumn_dual (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) (m n : ℕ)
    (a : Spins n) (i : Spins (2+m)) (out : Bool) (F : StrongDual ℂ (LowerClockCartesianL2 m n)) :
    Tendsto (fun t => ‖F.comp (lowerClock_differenceColumn (x := x) ϑ w m n a i out t)‖)
      (times out) (𝓝 0) := by
  let U := lowerClock_restInputCLM (x := x) ϑ m n a
  let D := lowerClock_screenedConjugateDifference c ϑ w m n out
  let R := lowerClock_cartesianRow c ϑ m n i
  have h := (lowerClock_screenedConjugateDifference_dual c ϑ w hw m n out (F.comp R)).mul_const ‖U‖
  rw [zero_mul] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h
  change ‖F.comp (R.comp ((D t).comp U))‖ ≤ _
  rw [← comp_assoc, ← comp_assoc]
  exact opNorm_comp_le _ _

/-- Uniform convergence against unit output tests upgrades the two active
column errors to convergence of the complete output vector. -/
theorem lowerClock_tendsto_of_activeForm {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {l : Filter ℝ} (Q : F →L[ℂ] G →L⋆[ℂ] ℂ)
    (V : E →L[ℂ] G) (d : ℝ → F) (D : ℝ → E →L[ℂ] G)
    (u : F) (f : ℝ → E) (hd : Tendsto d l (𝓝 0))
    (hD : ∀ L : StrongDual ℂ G, Tendsto (fun t => ‖L.comp (D t)‖) l (𝓝 0))
    (hentry : ∀ t v, ⟪v, f t⟫_ℂ = (Q u (D t v) - Q (d t) (V v)) / 4) :
    Tendsto f l (𝓝 0) := by
  let L : StrongDual ℂ G := ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).comp (Q u)
  let b (t : ℝ) := (‖L.comp (D t)‖ + ‖Q‖ * ‖d t‖ * ‖V‖) / 4
  have hb (t : ℝ) : 0 ≤ b t := by dsimp only [b]; positivity
  have hb₀ : Tendsto b l (𝓝 0) := by
    simpa only [b, norm_zero, zero_mul, mul_zero, add_zero, zero_div] using
      ((hD L).add (((hd.norm).const_mul ‖Q‖).mul_const ‖V‖)).div_const 4
  have hbound (t : ℝ) (v : E) : ‖⟪v, f t⟫_ℂ‖ ≤ b t * ‖v‖ := by
    have h₁ : ‖Q u (D t v)‖ ≤ ‖L.comp (D t)‖ * ‖v‖ := by
      have h := (L.comp (D t)).le_opNorm v
      change ‖conj (Q u (D t v))‖ ≤ _ at h
      rwa [Complex.norm_conj] at h
    have h₂ : ‖Q (d t) (V v)‖ ≤ ‖Q‖ * ‖d t‖ * (‖V‖ * ‖v‖) :=
      ((Q (d t)).le_opNorm (V v)).trans (mul_le_mul (Q.le_opNorm (d t))
        (V.le_opNorm v) (norm_nonneg _) (by positivity))
    rw [hentry, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    calc
      _ ≤ (‖L.comp (D t)‖ * ‖v‖ + ‖Q‖ * ‖d t‖ * (‖V‖ * ‖v‖)) / 4 :=
        div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (by norm_num)
      _ = _ := by dsimp [b]; ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hb₀
  by_cases hz : f t = 0
  · simpa only [hz, norm_zero] using hb t
  · have h := hbound t (f t)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

end QG.Scalar.Scattering
