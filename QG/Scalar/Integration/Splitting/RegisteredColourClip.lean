import QG.Scalar.Scattering.PairComparison.PairCountClip
import QG.Scalar.Scattering.RadialRegistration
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
import QG.Spectral.Continuous

/-! A uniform clipped number bound for the registered colour evolution. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private pairCountClip_orthogonal from QG.Scalar.Scattering.PairComparison.PairCountClip
open private lowerClip_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerAngularClip
open private stone_add from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false

/-- A linear one-step count bound propagates clipped number powers on the
full completed Hilbert space. The constant is uniform in the Stone
spectrum, evolution, and upper clip. -/
theorem colourStone_radialClip_uniform (c : Constants) {C : ℝ} (hC : 0 ≤ C)
    (r : ℕ) (t : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ (G : Spectrum completedHilbert)
      (U : ℝ → Unitary completedHilbert completedHilbert),
      Stone G U →
      IsGraphCore G.operator (collisionCore (base c)) →
      (∀ (n : ℕ) (v : completedHilbert.E), v ∈ collisionCore (base c) →
        finiteCount (base c) n v → ∃ y, Graph G.operator v y ∧
          finiteCount (base c) (n + 1) y ∧ ‖y‖ ≤ C * ((n : ℝ) + 1) * ‖v‖) →
      ∀ L v, ‖radialClip (radialNumber (base c)) 0 L r (U t v)‖ ≤
        K * ‖radialClip (radialNumber (base c)) 0 L r v‖ := by
  obtain ⟨J, hJ, hcomm⟩ := radialClip_commutator r
  let D := C * Real.exp 1
  have hD : 0 ≤ D := mul_nonneg hC (Real.exp_nonneg _)
  have hJD : 0 ≤ J * D := mul_nonneg hJ hD
  refine ⟨Real.exp (J * D * |t|), Real.one_le_exp (mul_nonneg hJD (abs_nonneg t)), ?_⟩
  intro G U hStone hCore hStep
  let x := base c
  let F : Spectral completedHilbert ℕ := radialNumber x
  let flow : BoundedInteraction.Group completedHilbert :=
    { U := U
      add := stone_add hStone
      continuous := fun v => by
        simp_rw [hStone.1]
        exact continuousBoundedOrbit G v (f := Recognition.wave)
          (by unfold Function.uncurry Recognition.wave; fun_prop)
          zero_le_one (fun s e => (waveNorm s e).le) }
  have hSym {u v y z : completedHilbert.E} (hy : Graph G.operator u y)
      (hz : Graph G.operator v z) : ⟪y,v⟫_ℂ = ⟪u,z⟫_ℂ := by
    have h := realSymmetric G measurable_id ⟨u, hy.choose⟩ ⟨v, hz.choose⟩
    change ⟪G.operator ⟨u, hy.choose⟩, v⟫_ℂ = ⟪u, G.operator ⟨v, hz.choose⟩⟫_ℂ at h
    rwa [hy.choose_spec, hz.choose_spec] at h
  have hSlice {v : completedHilbert.E} (hv : v ∈ collisionCore x) (i : ℕ) :
      F.P {i} v ∈ collisionCore x ∧ finiteCount x i (F.P {i} v) := by
    obtain ⟨_, E, hE, _⟩ := hv
    obtain ⟨hEnergy, hCount⟩ := radialNumber_singleton_support x i hE
    exact ⟨⟨i, E, hEnergy, hCount⟩, hCount⟩
  have hEntry {v w : completedHilbert.E} (hv : v ∈ collisionCore x)
      (hw : w ∈ collisionCore x) (i j : ℕ) (q : completedHilbert.E)
      (hq : Graph G.operator (F.P {i} v) q) :
      ‖⟪F.P {j} w, q⟫_ℂ‖ ≤ D * ((1 + max 0 i : ℕ) : ℝ) * Real.exp (-|(i : ℝ) - j|) *
        ‖F.P {i} v‖ * ‖F.P {j} w‖ := by
    obtain ⟨q', hq', hqN, hqNorm⟩ := hStep i (F.P {i} v) (hSlice hv i).1 (hSlice hv i).2
    rw [graphUnique hq' hq] at hqN hqNorm
    by_cases hAbove : i + 1 < j
    · have hzero : ⟪F.P {j} w, q⟫_ℂ = 0 := pairCountClip_orthogonal hAbove hqN
      rw [hzero, norm_zero]
      positivity
    by_cases hBelow : j + 1 < i
    · obtain ⟨z, hz, hzN, _⟩ := hStep j (F.P {j} w) (hSlice hw j).1 (hSlice hw j).2
      have hzero : ⟪F.P {i} v, z⟫_ℂ = 0 := pairCountClip_orthogonal hBelow hzN
      rw [← inner_conj_symm (𝕜 := ℂ) (F.P {j} w) q, hSym hq hz, hzero, map_zero, norm_zero]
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
  intro L v
  let W : Op completedHilbert := radialClip F 0 L r
  refine radialCore_norm_le flow hStone hCore W hJD ?_ t v
  intro u hu y hy
  obtain ⟨N, E, hE, hN⟩ := hu
  have huCore : u ∈ collisionCore x := ⟨N, E, hE, hN⟩
  let w := W u
  have hwN : finiteCount x N w := lowerClip_finiteCount L r hN
  have hw : w ∈ collisionCore x := ⟨N, E, lowerClip_boundedEnergy L r hE, hwN⟩
  have huCut : F.P (Iic N) u = u := by rwa [radialNumber_P_Iic]
  have hwCut : F.P (Iic N) w = w := by rwa [radialNumber_P_Iic]
  obtain ⟨a, ha, _, _⟩ := hStep N u huCore hN
  have haI : Complex.I • a = y := ((hStone.2 u a).mpr ha).unique hy
  obtain ⟨z, hz, _, _⟩ := hStep N w hw hwN
  have hdom (i : ℕ) : F.P {i} u ∈ G.operator.domain := by
    obtain ⟨q, hq, _, _⟩ := hStep i (F.P {i} u) (hSlice huCore i).1 (hSlice huCore i).2
    exact hq.choose
  have herr := hcomm F 0 L G.operator D hD u w a z N N huCut hwCut
    hdom (fun i j _ => hEntry huCore hw i j) ha hz
  have him : (⟪w,z⟫_ℂ).im = 0 := by
    have he := congrArg Complex.im ((inner_conj_symm (𝕜 := ℂ) z w).trans (hSym hz hz))
    rw [Complex.conj_im] at he
    linarith only [he]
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

end QG.Scalar.Integration.RegisteredSplitting
