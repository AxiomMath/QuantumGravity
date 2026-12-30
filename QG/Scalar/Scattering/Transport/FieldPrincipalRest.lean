import QG.Scalar.Scattering.Products.FieldClockRotation
import QG.Scalar.Scattering.Transport.FieldLateClock
import QG.Scalar.Scattering.Transport.FieldGuardInverse

/-! Low occupation and scalar cut actions for the principal placement. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel ScalarModel.BH

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

private theorem fieldProjection_low {R : Op x.H} (hR : IsSelfAdjoint R)
    (hLow : ∀ w n, n ≤ 2 → x.F.wave n (R w) =ᵐ[volume] 0)
    (v : x.H.E) (hv : finiteCount x 2 v) : R v = 0 := by
  let P := x.F.number.P (Iic (2 : ℝ))
  have hP (w : x.H.E) : P (R w) = 0 := by
    apply wave_extensionality x.F
    intro n
    have hzWave : x.F.wave n 0 =ᵐ[volume] 0 :=
      Fields.wave_zero ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ n
    refine EventuallyEq.trans ?_ hzWave.symm
    by_cases hn : n ≤ 2
    · have hReal : (n : ℝ) ∈ Iic (2 : ℝ) := mem_Iic.mpr (by exact_mod_cast hn)
      filter_upwards [x.F.count (Iic (2 : ℝ)) measurableSet_Iic n (R w), hLow w n hn]
        with k hk h0
      simpa only [h0, ite_eq_left hReal] using hk
    · have hReal : (n : ℝ) ∉ Iic (2 : ℝ) := by
        change ¬ (n : ℝ) ≤ (2 : ℝ)
        exact_mod_cast hn
      filter_upwards [x.F.count (Iic (2 : ℝ)) measurableSet_Iic n (R w)] with k hk
      simpa only [Pi.zero_apply, ite_eq_right hReal] using hk
  have hSelf : P.adjoint = P := (x.F.number.symm _ measurableSet_Iic).adjoint_eq
  have hvP : P v = v := hv
  apply ext_inner_right ℂ
  intro w
  calc
    ⟪R v, w⟫_ℂ = ⟪v, R w⟫_ℂ := by
      rw [← R.adjoint_inner_left, hR.adjoint_eq]
    _ = ⟪P v, R w⟫_ℂ := by rw [hvP]
    _ = ⟪v, P (R w)⟫_ℂ := by rw [← P.adjoint_inner_left, hSelf]
    _ = ⟪(0 : x.H.E), w⟫_ℂ := by rw [hP, inner_zero_right, inner_zero_left]

private theorem fieldGuard_low {s : Schedule} (g : Guard.Cut x s J) (v : x.H.E) (hv : finiteCount x 2 v) :
    g.Pg v = 0 := by
  classical
  obtain ⟨A, hA⟩ := fieldGuardInverse g 2
  obtain ⟨μ, _, hSelector⟩ := g.separated.2
  refine fieldProjection_low g.region.1 ?_ v hv
  intro w n hn
  obtain ⟨hCount, y, hy, hGate⟩ := hA w
  obtain ⟨z, hz, hWave⟩ := hSelector 2 (A w) hCount
  have hzy := QG.Spectral.graphUnique hz hy
  have : IsEmpty (Fin 3 ↪ Fin n) := ⟨fun a => by
    have hc : 3 ≤ n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a a.injective
    omega⟩
  have hyZero : x.F.wave n y =ᵐ[volume] 0 := by
    filter_upwards [hWave n] with k hk
    funext l
    have hs := hk l
    rw [hzy] at hs
    simp only [Guard.triples, Finset.univ_eq_empty, Finset.sum_empty, zero_div, mul_zero] at hs
    exact hs.unique hasSum_zero
  have hGateZero := (hGate n hn).symm.trans hyZero
  filter_upwards [g.region.2.2 w n, hGateZero] with k hk h0
  rw [hk, h0]
  split <;> rfl

/-- Exterior identity fixes the first three occupation sectors when the
auxiliary operator vanishes on them. -/
theorem fieldPrincipalLow (d : QG.Canonical.BH.HighClock x f J) (R : Op x.H)
    (hrest : ∀ v, d.data.guard.Pg v = 0 → R v = 0 → f.placement v = v)
    (hLow : ∀ v, finiteCount x 2 v → R v = 0) :
    ∀ v, finiteCount x 2 v → f.placement v = v :=
  fun v hv => hrest v (fieldGuard_low d.data.guard v hv) (hLow v hv)

/-- The principal displacement and the full clock range inherit the cut
action from the guard and the auxiliary projection. -/
theorem fieldPrincipalRest (d : QG.Canonical.BH.HighClock x f J) (R : Op x.H)
    (hR : Body.project R) (hGR : d.data.guard.Pg * R = 0)
    (hrest : ∀ v, d.data.guard.Pg v = 0 → R v = 0 → f.placement v = v)
    (hGuardCut : FieldCutAction x d.data.guard.Pg) (hReserveCut : FieldCutAction x R)
    (hPut : ∀ j ≥ d.s.floor, ∀ v, R (d.put j v) = d.put j v) :
    FieldCutAction x (unitaryOp f.placement - 1) ∧
      FieldCutAction x (fieldClockRange d).starProjection := by
  let G := d.data.guard.Pg
  change G * R = 0 at hGR
  have hG : Body.project G := ⟨d.data.guard.region.1, d.data.guard.region.2.1⟩
  have hRG : R * G = 0 := by
    simpa only [star_mul, hG.1.star_eq, hR.1.star_eq, star_zero] using congrArg star hGR
  have hGsum : G * (G + R) = G := by rw [mul_add, hG.2, hGR, add_zero]
  have hRsum : R * (G + R) = R := by rw [mul_add, hRG, hR.2, zero_add]
  constructor
  · apply FieldCutAction.of_rest f.placement (hG.1.add hR.1) (hGuardCut.add hReserveCut)
    intro v
    apply hrest
    · rw [map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun hGsum v).symm
    · rw [map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun hRsum v).symm
  · have hRange : fieldClockRange d ≤ (R - 1).ker := by
      unfold fieldClockRange
      apply Submodule.topologicalClosure_minimal _ _ (R - 1).isClosed_ker
      refine iSup_le fun j u hu => ?_
      obtain ⟨v, rfl⟩ := hu
      change R (d.put j v) - d.put j v = 0
      exact sub_eq_zero.mpr (hPut j j.property v)
    have hFix : R * (fieldClockRange d).starProjection = (fieldClockRange d).starProjection := by
      apply ContinuousLinearMap.ext
      intro v
      have h := hRange ((fieldClockRange d).starProjection_apply_mem v)
      change R ((fieldClockRange d).starProjection v) - (fieldClockRange d).starProjection v = 0 at h
      exact sub_eq_zero.mp h
    exact hFix ▸ hReserveCut.mul (fieldClockRange d).starProjection

end QG.Scalar.Scattering
