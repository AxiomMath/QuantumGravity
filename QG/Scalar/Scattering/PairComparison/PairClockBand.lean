import QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

/-! Exact gate and finite-occupation compression for a pair clock band. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical LogMass
open Canonical.LowerClock (gate cut gateCore gate_finiteCount gate_boundedEnergy
  gate_mul_self gate_isSelfAdjoint cut_eq_gate_of_finiteCount cut_boundedEnergy)

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

open private lowerClock_core_count from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_count from QG.Scalar.Scattering.LowerClock.LowerClockBandCompression
open private lowerClock_cut_residual_wave from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
open private lowerClock_band_lift_zero_right from QG.Scalar.Scattering.LowerClock.LowerClockBandCore
open private lowerClock_originalHigh from QG.Scalar.Scattering.LowerClock.LowerClockBandDomain
open private lowerClock_zeroLift from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum

/-- The represented original lower band is skew, factors through the
physical gate, and sends counts through `N` to the gated counts through `N+1`. -/
theorem pairClock_band (p : Packets x) (A : CollisionData) (ϑ : LogMass.Cutoff)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) {B : ℝ}
    (hB : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹)) (b : ℕ) (R : Op x.H)
    (he : ∀ N (u v : collisionCoreSubmodule x), finiteCount x N u → finiteCount x N v →
      ⟪(v : x.H.E), R u⟫_ℂ =
        LowerClock.band p A ϑ d (2*b+1) N (cut x B N u) (cut x B N v)) :
    R.adjoint = -R ∧ gate x B * R * gate x B = R ∧
      ∀ N u, finiteCount x N u →
        (cut x B (N+1) * R * cut x B (N+1)) u = R u := by
  have hd : DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
    (dense_collisionCore x).denseRange_val
  have hSkew : R.adjoint = -R := by
    apply DFunLike.coe_injective
    apply Continuous.ext_on (dense_collisionCore x) R.adjoint.continuous (-R).continuous
    intro u hu
    apply hd.eq_of_inner_right ℂ
    intro v
    let U : collisionCoreSubmodule x := ⟨u, hu⟩
    let M := max U.property.choose v.property.choose
    have hU : finiteCount x M U := finiteCount_mono (le_max_left _ _) (lowerClock_core_count U)
    have hV : finiteCount x M v := finiteCount_mono (le_max_right _ _) (lowerClock_core_count v)
    change ⟪(v : x.H.E), R.adjoint U⟫_ℂ = ⟪(v : x.H.E), -R U⟫_ℂ
    rw [R.adjoint_inner_right, ← inner_conj_symm (R v) (U : x.H.E), inner_neg_right,
      he M U v hU hV, he M v U hV hU,
      lowerClock_band_skew p A ϑ d _ _ (cut x B M U) (cut x B M v),
      map_neg, Complex.conj_conj]
  have hGate : gate x B * R * gate x B = R := by
    apply DFunLike.coe_injective
    apply Continuous.ext_on (dense_collisionCore x) (gate x B * R * gate x B).continuous R.continuous
    intro u hu
    apply hd.eq_of_inner_right ℂ
    intro v
    let U : collisionCoreSubmodule x := ⟨u, hu⟩
    let M := max U.property.choose v.property.choose
    have hU : finiteCount x M U := finiteCount_mono (le_max_left _ _) (lowerClock_core_count U)
    have hV : finiteCount x M v := finiteCount_mono (le_max_right _ _) (lowerClock_core_count v)
    have hGU : finiteCount x M (gateCore B U) := gate_finiteCount x B hU
    have hGV : finiteCount x M (gateCore B v) := gate_finiteCount x B hV
    have hIdem (w : collisionCoreSubmodule x) : gate x B (gateCore B w) = gate x B w :=
      DFunLike.congr_fun (gate_mul_self x B) (w : x.H.E)
    change ⟪(v : x.H.E), gate x B (R (gate x B U))⟫_ℂ = ⟪(v : x.H.E), R U⟫_ℂ
    rw [← (gate x B).adjoint_inner_left, (gate_isSelfAdjoint x B).adjoint_eq]
    change ⟪(gateCore B v : x.H.E), R (gateCore B U)⟫_ℂ = ⟪(v : x.H.E), R U⟫_ℂ
    rw [he M (gateCore B U) (gateCore B v) hGU hGV, he M U v hU hV,
      cut_eq_gate_of_finiteCount x B hGU, cut_eq_gate_of_finiteCount x B hGV,
      cut_eq_gate_of_finiteCount x B hU, cut_eq_gate_of_finiteCount x B hV, hIdem, hIdem]
  have hRight : R * gate x B = R := by
    calc
      R * gate x B = (gate x B * R * gate x B) * gate x B := by rw [hGate]
      _ = R := by rw [mul_assoc (gate x B * R), gate_mul_self, hGate]
  refine ⟨hSkew, hGate, fun N u hu => ?_⟩
  let Q := cut x B (N+1)
  have hGU := gate_finiteCount x B hu
  let U : collisionCoreSubmodule x :=
    ⟨gate x B u, N, B, gate_boundedEnergy x B u, hGU⟩
  change Q (R (Q u)) = R u
  rw [show Q u = gate x B u from cut_eq_gate_of_finiteCount x B (finiteCount_mono (by omega) hu),
    ← show R (gate x B u) = R u from DFunLike.congr_fun hRight u]
  apply hd.eq_of_inner_right ℂ
  intro v
  change ⟪(v : x.H.E), Q (R U)⟫_ℂ = ⟪(v : x.H.E), R U⟫_ℂ
  have hQ : Q.adjoint = Q := lowerClock_cut_adjoint B (N+1)
  rw [← Q.adjoint_inner_left, hQ]
  symm
  rw [← sub_eq_zero, ← inner_sub_left]
  let V : collisionCoreSubmodule x := v -
    ⟨Q v, N+1, B, cut_boundedEnergy x B (N+1) v, lowerClock_cut_count B (N+1) (v : x.H.E)⟩
  let M := max (N+1) V.property.choose
  have hNM : N+1 ≤ M := le_max_left _ _
  have hU : finiteCount x M U := finiteCount_mono (by omega) hGU
  have hV : finiteCount x M V := finiteCount_mono (le_max_right _ _) (lowerClock_core_count V)
  change ⟪(V : x.H.E), R U⟫_ℂ = 0
  rw [he M U V hU hV]
  unfold LowerClock.band
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun s hs =>
    Finset.sum_eq_zero fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  have ha' : 2 ≤ a-n := by omega
  have hs' : 2 ≤ s-n := by omega
  by_cases haN : N < a
  · have hCount : finiteCount x N (cut x B M U) := by
      rw [cut_eq_gate_of_finiteCount x B hU]
      exact gate_finiteCount x B hGU
    have hZero := (finiteCount_iff N _).mp hCount ((a-n)+n) (by omega)
    exact lowerClock_lifted_zero_left p ha' hs' ϑ
      (w := some (ActiveBands.width d (2*b+1))) (ActiveBands.width_bounds d (2*b+1)) _ n _ _ hZero
      (lowerClock_allBandDomain p d A hA hS hrows ϑ hB (2*b+1) M U V a ha s hs n hn)
  by_cases hsN : s ≤ N+1
  · have hMem : s ∈ Finset.Icc 2 (N+1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, hsN⟩
    have hZero : x.F.wave ((s-n)+n) (cut x B M V) =ᵐ[volume] 0 := by
      rw [Nat.sub_add_cancel (show n ≤ s by omega)]
      exact lowerClock_cut_residual_wave B hNM hMem (v : x.H.E)
    exact lowerClock_band_lift_zero_right p A ϑ d (2*b+1) ha' hs' n _ _ hZero
      (lowerClock_allBandDomain p d A hA hS hrows ϑ hB (2*b+1) M V U s hs a ha n
        (by rwa [min_comm]))
  have hZero : ActiveBands.block d A c (2*b+1) (a-n) (s-n) = 0 := by
    rw [ActiveBands.block_original]
    exact lowerClock_originalHigh A c _ ha' hs' (.inr (by omega))
  exact lowerClock_zeroLift p ϑ (some (ActiveBands.width d (2*b+1))) hZero n _ _

end QG.Scalar.Scattering
