import QG.Scalar.Scattering.Radial.RadialCorePower
import QG.Scalar.Scattering.LowerClock.LowerAngularClip
import QG.Scalar.Scattering.Radial.RadialCollisionJump

/-! A linear one-step count bound propagates clipped number powers along the pair flow. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Recognition QG.Spectral

open private lowerClip_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerAngularClip

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem pairCountClip_orthogonal {n j : ℕ} {v q : x.H.E}
    (hj : n < j) (hq : finiteCount x n q) : ⟪(radialNumber x).P {j} v, q⟫_ℂ = 0 := by
  let F := radialNumber x
  let P := F.P {j}
  have hcut : F.P (Iic n) q = q := by rwa [radialNumber_P_Iic]
  have hdis : ({j} : Set ℕ) ∩ Iic n = ∅ := by
    ext k
    simp only [mem_inter_iff, mem_singleton_iff, mem_Iic, mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hk⟩
    exact hj.not_ge hk
  have hzero : P q = 0 := by
    rw [← hcut, ← mul_apply_eq_comp]
    change (F.P {j} * F.P (Iic n)) q = 0
    rw [← F.inter _ _ (measurableSet_singleton _) measurableSet_Iic, hdis]
    exact (lawZero F MeasurableSet.empty q).mp measure_empty
  have hP : P.adjoint = P := (F.symm _ (measurableSet_singleton _)).adjoint_eq
  change ⟪P v, q⟫_ℂ = 0
  rw [← hP, P.adjoint_inner_left, hzero, inner_zero_right]

/-- A Stone generator with one-step count growth and a linear bound on its
collision core propagates each clipped number power uniformly in the clip. -/
theorem pairCountClip (G : BoundedInteraction.Group x.H) {S : Spectrum x.H}
    (hS : Stone S G.U) (hc : IsGraphCore S.operator (collisionCore x))
    (hdom : collisionCore x ⊆ S.operator.domain) {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ n (u : collisionCoreSubmodule x), finiteCount x n u → ∀ y,
      HasDerivAt (fun t => G.U t u) y 0 →
        finiteCount x (n + 1) y ∧ ‖y‖ ≤ C * ((n : ℝ) + 1) * ‖(u : x.H.E)‖)
    (s : ℝ) (r : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ L v,
      ‖radialClip (radialNumber x) 0 L r (G.U s v)‖ ≤
        K * ‖radialClip (radialNumber x) 0 L r v‖ := by
  let F := radialNumber x
  have hSym {u v y z : x.H.E} (hy : Graph S.operator u y) (hz : Graph S.operator v z) :
      ⟪y,v⟫_ℂ = ⟪u,z⟫_ℂ := by
    have h := realSymmetric S measurable_id ⟨u, hy.choose⟩ ⟨v, hz.choose⟩
    change ⟪S.operator ⟨u, hy.choose⟩, v⟫_ℂ = ⟪u, S.operator ⟨v, hz.choose⟩⟫_ℂ at h
    rwa [hy.choose_spec, hz.choose_spec] at h
  have hStep (n : ℕ) (u : collisionCoreSubmodule x) (hu : finiteCount x n u)
      {y : x.H.E} (hy : Graph S.operator u y) :
      finiteCount x (n + 1) y ∧ ‖y‖ ≤ C * ((n : ℝ) + 1) * ‖(u : x.H.E)‖ := by
    obtain ⟨hcount, hnorm⟩ := hstep n u hu (Complex.I • y) ((hS.2 _ _).mpr hy)
    change x.F.number.P (Iic ((n + 1 : ℕ) : ℝ)) (Complex.I • y) = Complex.I • y at hcount
    rw [map_smul, smul_right_inj Complex.I_ne_zero] at hcount
    refine ⟨hcount, ?_⟩
    simpa only [norm_smul, Complex.norm_I, one_mul] using hnorm
  have hSlice {v : x.H.E} (hv : v ∈ collisionCore x) (i : ℕ) :
      F.P {i} v ∈ collisionCore x ∧ finiteCount x i (F.P {i} v) := by
    obtain ⟨_, E, hE, _⟩ := hv
    obtain ⟨hEnergy, hCount⟩ := radialNumber_singleton_support x i hE
    exact ⟨⟨i, E, hEnergy, hCount⟩, hCount⟩
  let D := C * Real.exp 1
  have hD : 0 ≤ D := mul_nonneg hC (Real.exp_nonneg _)
  have hEntry {v w : x.H.E} (hv : v ∈ collisionCore x) (hw : w ∈ collisionCore x)
      (i j : ℕ) (q : x.H.E) (hq : Graph S.operator (F.P {i} v) q) :
      ‖⟪F.P {j} w, q⟫_ℂ‖ ≤ D * ((1 + max 0 i : ℕ) : ℝ) * Real.exp (-|(i : ℝ) - j|) *
        ‖F.P {i} v‖ * ‖F.P {j} w‖ := by
    obtain ⟨hqN, hqNorm⟩ := hStep i ⟨F.P {i} v, (hSlice hv i).1⟩ (hSlice hv i).2 hq
    by_cases hAbove : i + 1 < j
    · rw [pairCountClip_orthogonal hAbove hqN, norm_zero]
      positivity
    by_cases hBelow : j + 1 < i
    · let z := S.operator ⟨F.P {j} w, hdom (hSlice hw j).1⟩
      have hz : Graph S.operator (F.P {j} w) z := ⟨_, rfl⟩
      have hzN := (hStep j ⟨F.P {j} w, (hSlice hw j).1⟩ (hSlice hw j).2 hz).1
      rw [← inner_conj_symm (𝕜 := ℂ) (F.P {j} w) q, hSym hq hz,
        pairCountClip_orthogonal hBelow hzN, map_zero, norm_zero]
      positivity
    have hij : |(i : ℝ) - j| ≤ 1 := by
      have h₁ : (j : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast (Nat.le_of_not_gt hAbove)
      have h₂ : (i : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (Nat.le_of_not_gt hBelow)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hExp : 1 ≤ Real.exp 1 * Real.exp (-|(i : ℝ) - j|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc
      _ ≤ ‖F.P {j} w‖ * ‖q‖ := norm_inner_le_norm _ _
      _ ≤ ‖F.P {j} w‖ * (C * ((i : ℝ) + 1) * ‖F.P {i} v‖) :=
        mul_le_mul_of_nonneg_left hqNorm (norm_nonneg _)
      _ ≤ (‖F.P {j} w‖ * (C * ((i : ℝ) + 1) * ‖F.P {i} v‖)) *
          (Real.exp 1 * Real.exp (-|(i : ℝ) - j|)) := le_mul_of_one_le_right (by positivity) hExp
      _ = _ := by simp only [D, Nat.zero_max, Nat.cast_add, Nat.cast_one]; ring
  obtain ⟨J, hJ, hcomm⟩ := radialClip_commutator r
  refine ⟨Real.exp (J * D * |s|), Real.exp_nonneg _, fun L v => ?_⟩
  let W := radialClip F 0 L r
  refine radialCore_norm_le G hS hc W (mul_nonneg hJ hD) ?_ s v
  intro u hu y hy
  obtain ⟨N, E, hE, hN⟩ := hu
  have huCore : u ∈ collisionCore x := ⟨N, E, hE, hN⟩
  let w := W u
  have hwN : finiteCount x N w := lowerClip_finiteCount L r hN
  have hw : w ∈ collisionCore x := ⟨N, E, lowerClip_boundedEnergy L r hE, hwN⟩
  have huCut : F.P (Iic N) u = u := by rwa [radialNumber_P_Iic]
  have hwCut : F.P (Iic N) w = w := by rwa [radialNumber_P_Iic]
  let a := (-Complex.I) • y
  have haI : Complex.I • a = y := by simp [a, smul_smul, Complex.I_mul_I]
  have ha : Graph S.operator u a := (hS.2 u a).mp (haI.symm ▸ hy)
  let z := S.operator ⟨w, hdom hw⟩
  have hz : Graph S.operator w z := ⟨_, rfl⟩
  have herr := hcomm F 0 L S.operator D hD u w a z N N huCut hwCut
    (fun i => hdom (hSlice huCore i).1) (fun i j _ => hEntry huCore hw i j) ha hz
  have him : (⟪w,z⟫_ℂ).im = 0 := by
    have he := congrArg Complex.im ((inner_conj_symm (𝕜 := ℂ) z w).trans (hSym hz hz))
    rw [Complex.conj_im] at he
    linarith
  have hzero : (Complex.I * ⟪w,z⟫_ℂ).re = 0 := by simp [Complex.mul_re, him]
  have hAdj : W.adjoint = W := (radialClip_selfAdjoint F 0 L r).adjoint_eq
  have hform : (⟪W u,W y⟫_ℂ).re = (Complex.I * (⟪W w,a⟫_ℂ - ⟪w,z⟫_ℂ)).re := by
    rw [← haI, map_smul, inner_smul_right, ← W.adjoint_inner_left, hAdj,
      mul_sub, Complex.sub_re, hzero, sub_zero]
  rw [hform]
  calc
    _ ≤ ‖Complex.I * (⟪W w,a⟫_ℂ - ⟪w,z⟫_ℂ)‖ := Complex.abs_re_le_norm _
    _ = ‖⟪W w,a⟫_ℂ - ⟪w,z⟫_ℂ‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ _ := herr.trans_eq (by simp only [w, W, pow_two, mul_assoc])

end QG.Scalar.Scattering
