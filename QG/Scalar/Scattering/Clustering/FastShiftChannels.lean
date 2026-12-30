import QG.Scalar.Scattering.Collision.Generators.CountAnalytic
import QG.Scalar.Scattering.Clustering.FastShiftMiss
import QG.Scalar.Scattering.Clustering.FastShiftTaylor
import QG.Scalar.Scattering.Clustering.FastTwoScalars
import QG.Scalar.Scattering.Clustering.FastShiftCommute

/-! The two-scalar and three-tensor preparations remain orthogonal through
the shift flow. At first order the former acquires exactly one soft tensor
and the latter only raises occupation. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private spinTensorCount from QG.Scalar.Scattering.PairComparison.PairShiftProject
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private total_energy_nonneg from QG.Scalar.Scattering.Collision.Occupation.PairEnergyPairing

variable {c : Constants} {x : Realized c} {B D r : ℝ}

private theorem fastShift_raise_scalars (x : Realized c)
    (hB : 0 < B) (hb : B ≤ c.mass/2) :
    Commute (fastTwoScalars x) (hardShiftGatedRaising hB hb) :=
  fastShift_raise_commute hB hb _ (fastTwoScalars_star x).2 (fastTwoScalars_spectator x B)

/-- The shift alone gives zero transition amplitude even with independently
chosen free clocks. -/
theorem fastShift_orthogonal (hB : 0 < B) (hb : B ≤ c.mass/2)
    {u v : x.H.E} (hu : fastTwoScalars x u = u) (hv : fastTwoScalars x v = 0)
    (t s : ℝ) :
    let W := delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hb).run 1))
    ⟪W s v, W t u⟫_ℂ = 0 := by
  intro W
  have hp := (fastTwoScalars_star x).2
  have hc := fastShift_flow_commute hB hb _ hp (fastShift_raise_scalars x hB hb) 1
  have commute (a : ℝ) (w : x.H.E) : fastTwoScalars x (W a w) = W a (fastTwoScalars x w) := by
    simp only [W, delayFreeConjugate_apply, fastTwoScalars_free]
    rw [← fastTwoScalars_free x a w]
    exact congrArg (x.F.free (-a)) (DFunLike.congr_fun hc.eq (x.F.free a w))
  have ht : fastTwoScalars x (W t u) = W t u := by rw [commute, hu]
  rw [← ht, ← ContinuousLinearMap.adjoint_inner_left, hp.adjoint_eq, commute, hv,
    map_zero, inner_zero_left]

theorem fastSharp_free {n : ℝ} {u : x.H.E} (hu : x.F.number.P {n} u = u) (t : ℝ) :
    x.F.number.P {n} (x.F.free t u) = x.F.free t u := by
  rw [delay_number_free_commute _ (measurableSet_singleton _), hu]

theorem fastSharp_other {i : ℕ} {u : x.H.E} (hu : x.F.number.P {(i : ℝ)} u = u)
    {n : ℕ} (hn : n ≠ i) : x.F.wave n u =ᵐ[volume] 0 := by
  have h : (n : ℝ) ≠ (i : ℝ) := by exact_mod_cast hn
  change ∀ᵐ k ∂volume, x.F.wave n u k = 0
  simpa only [hu, Set.mem_singleton_iff, ite_eq_right h] using
    x.F.count {(i : ℝ)} (measurableSet_singleton _) n u

theorem fastSharp_finite {i : ℕ} {u : x.H.E} (hu : x.F.number.P {(i : ℝ)} u = u) :
    finiteCount x i u :=
  (finiteCount_iff _ _).mpr fun _ h => fastSharp_other hu h.ne'

private theorem fastShift_unique_tensor {i : Spins 3} (h : spinTensorCount i + 2 = 3)
    {j l : Fin 3} (hj : i j ≠ sc) (hl : i l ≠ sc) : j = l := by
  by_contra hne
  let f (k : Fin 3) := if i k = sc then 0 else (1 : ℕ)
  have hbound : ∑ k ∈ ({j, l} : Finset (Fin 3)), f k ≤ spinTensorCount i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simp [f, hne, hj, hl] at hbound
  omega

theorem fastShift_soft_free (x : Realized c) (t : ℝ) {u : x.H.E}
    (h : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 u k i ≠ 0 →
      ∀ j, i j ≠ sc → ‖c.hbar • k j‖ < r) :
    ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 (x.F.free t u) k i ≠ 0 →
      ∀ j, i j ≠ sc → ‖c.hbar • k j‖ < r := by
  filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar t) 3 u, h] with k hk hs
  intro i hi
  apply hs i
  intro hz
  apply hi
  change x.F.wave 3 (x.F.free t u) k = _ at hk
  rw [hk, Pi.smul_apply, hz, smul_zero]

private theorem fastShift_raised_soft {v : x.H.E}
    (hD : 0 < D) (hr : 2*D * (2*D/c.mass)^4 < r)
    (hmask : fastTwoScalars x v = v) (henergy : boundedEnergy x (2*D) v)
    (hsplit : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 v k i ≠ 0 →
      ∃ l, i l ≠ sc ∧ ‖c.hbar • k l‖ ≤
        (freeTotal c.hbar k).1 * ((freeTotal c.hbar k).1 / c.mass)^4) :
    ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 v k i ≠ 0 →
      ∀ j, i j ≠ sc → ‖c.hbar • k j‖ < r := by
  filter_upwards [hsplit, fastTwoScalars_wave x 3 v,
    (boundedEnergy_iff _ _).mp henergy 3] with k hsoft hproj hcap
  intro i hi j hj
  obtain ⟨l,hl,hl'⟩ := hsoft i hi
  have hcount : spinTensorCount i + 2 = 3 := by
    by_contra hbad
    rw [hmask] at hproj
    exact hi (by simpa only [ite_eq_right hbad] using congrFun hproj i)
  rw [fastShift_unique_tensor hcount hj hl]
  let e := (freeTotal c.hbar k).1
  have hE : e ≤ 2*D := le_of_not_gt fun h => hi (congrFun (hcap h) i)
  have he' : 0 ≤ e := by
    dsimp only [e]
    rw [freeTotal_eq_total]
    exact total_energy_nonneg _
  have hm := (planck_pos c).le
  have hp := pow_le_pow_left₀ (div_nonneg he' hm) (div_le_div_of_nonneg_right hE hm) 4
  exact (hl'.trans (mul_le_mul hE hp (by positivity) (by positivity))).trans_lt hr

/-- Every tensor in the first shifted column is soft. The two scalar
slots are retained by the global species projection. -/
theorem fastShift_scalar_column (p : Packets x) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hD : 0 < D) (hr : 2*D * (2*D/c.mass)^4 < r)
    {u : x.H.E} (hu : x.F.number.P {2} u = u) (he : boundedEnergy x D u)
    (hs : fastTwoScalars x u = u) (t : ℝ) :
    let y := delayFreeConjugate x (hardShiftGatedSkew hB hb) t u
    x.F.number.P {3} y = y ∧
      ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 y k i ≠ 0 →
        ∀ j, i j ≠ sc → ‖c.hbar • k j‖ < r := by
  let v := x.F.free t u
  let R := hardShiftGatedRaising (x := x) hB hb
  have hv : x.F.number.P {((2 : ℕ) : ℝ)} v = v := by
    simpa only [Nat.cast_ofNat] using fastSharp_free hu t
  have hv₂ := fastSharp_finite hv
  have hR : x.F.number.P {3} (R v) = R v := by
    simpa only [show 2 + 1 = (3 : ℕ) from rfl, Nat.cast_ofNat] using
      fastShift_raise_sharp hB hb hv
  have hEq : delayFreeConjugate x (hardShiftGatedSkew hB hb) t u = x.F.free (-t) (R v) := by
    simp only [delayFreeConjugate_apply, hardShiftGatedSkew, sub_apply]
    rw [Fields.rareReturn_hardShift_countTwo_adjoint_zero hB hb hv₂, sub_zero]
  dsimp only
  rw [hEq]
  refine ⟨fastSharp_free hR (-t), fastShift_soft_free x (-t) ?_⟩
  have hsc : fastTwoScalars x v = v := by simp only [v, fastTwoScalars_free, hs]

  have hmask : fastTwoScalars x (R v) = R v := by
    have heq : fastTwoScalars x (R v) = R (fastTwoScalars x v) :=
      DFunLike.congr_fun (fastShift_raise_scalars x hB hb).eq v
    rwa [hsc] at heq
  exact fastShift_raised_soft hD hr hmask
    (Fields.rareReturn_hardShift_gated_boundedEnergy hB hb (lowerClock_free_boundedEnergy t he)).1
    (fastShift_pair_soft p hB hb hv₂)

/-- No emission can have landed in the hard triple on this energy
sublevel. The first shifted column has exact count four. -/
theorem fastShift_tensor_column (p : Packets x) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hD : 0 < D) (hr : 2*D * (2*D/c.mass)^4 < r)
    {v : x.H.E} (hv : x.F.number.P {3} v = v) (he : boundedEnergy x D v)
    (ht : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 v k i ≠ 0 →
      ∀ j, i j ≠ sc ∧ r ≤ ‖c.hbar • k j‖) (s : ℝ) :
    let y := delayFreeConjugate x (hardShiftGatedSkew hB hb) s v
    x.F.number.P {4} y = y := by
  have hv' := fastSharp_free hv s
  have he' : boundedEnergy x (2*D) (x.F.free s v) :=
    boundedEnergy_mono (by linarith) (lowerClock_free_boundedEnergy s he)
  have hzero := fastShift_adjoint_miss p hB hb (by positivity) hr hv' he'
    (fastShift_hard_free x s ht)
  have hcount : x.F.number.P {((3 : ℕ) : ℝ)} (x.F.free s v) = x.F.free s v := by
    simpa only [Nat.cast_ofNat] using hv'
  dsimp only
  simp only [delayFreeConjugate_apply, hardShiftGatedSkew, sub_apply, hzero, sub_zero]
  apply fastSharp_free
  simpa only [show 3 + 1 = (4 : ℕ) from rfl, Nat.cast_ofNat] using
    fastShift_raise_sharp hB hb hcount

end QG.Scalar.Scattering
