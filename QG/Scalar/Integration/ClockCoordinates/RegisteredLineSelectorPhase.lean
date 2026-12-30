import QG.Scalar.Fields.Occupation.TripleSeries
import QG.Scalar.Scattering.Products.PoleSingleTest
import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Spectral.Forms

/-! Invariance of the finite-occupation selector mean under scalar sign and spatial translation. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Recognition
open Scattering (RadialMotion)
open private Scattering.fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}

private theorem lineSelector_phase_mean (g : Guard.Cut x s J) (M : RadialMotion)
    (phase : (n : ℕ) → Fields.GuardData → Spins n → ℂ)
    (hWave : ∀ (u : x.H.E) (n : ℕ), ∀ᵐ k ∂volume, ∀ σ : Spins n,
      x.F.wave n (M.act x u) k σ =
        phase n ((Fields.guardObservable c s).value n k) σ * x.F.wave n u k σ)
    (hScalar : ∀ z : ℂ, (M.scalar z).re = z.re)
    (N : ℕ) (v : x.H.E) (hN : x.F.number.P (Set.Iic (N : ℝ)) v = v) :
    rawMean g.M (M.act x v) = rawMean g.M v := by
  obtain ⟨μ, _, hRows⟩ := g.separated.2
  obtain ⟨y, hGraph, hSum⟩ := hRows N v hN
  obtain ⟨y', hGraph', hSum'⟩ := hRows N (M.act x v) (M.count (x := x) (N := N) hN)
  have hOutput : y' = M.act x y := by
    apply Scattering.wave_extensionality x.F
    intro n
    let m (k : Shell n) (σ : Spins n) := phase n ((Fields.guardObservable c s).value n k) σ
    have hv : x.F.wave n (M.act x v) =ᵐ[volume] fun k σ => m k σ * x.F.wave n v k σ :=
      (hWave v n).mono fun _ hk => funext hk
    have hTriples : ∀ᵐ k ∂volume, ∀ (j : ℕ) (σ : Spins n),
        Guard.triples c μ j (x.F.wave n (M.act x v)) k σ =
          m k σ * Guard.triples c μ j (x.F.wave n v) k σ := by
      apply ae_all_iff.mpr
      intro j
      filter_upwards [Fields.guardTriples_congr_ae c μ j hv] with k hk σ
      exact (congrFun hk σ).trans
        (Fields.guardJointTriples_mul c s (fun d _ _ => phase n d) μ j (x.F.wave n v) k σ)
    filter_upwards [hSum n, hSum' n, hTriples, hWave y n] with k hk hk' ht hy
    funext σ
    rw [hy σ]
    apply (hk' σ).unique
    refine ((hk σ).mul_left (m k σ)).congr_fun ?_
    intro j
    simp only [ht j σ, mul_left_comm]
  calc
    rawMean g.M (M.act x v) = (⟪M.act x v,y'⟫_ℂ).re :=
      (QG.Spectral.operatorPair hGraph').symm
    _ = (⟪v,y⟫_ℂ).re := by rw [hOutput, M.inner_act, hScalar]
    _ = rawMean g.M v := QG.Spectral.operatorPair hGraph

/-- Scalar sign preserves the selector mean on a finite occupation cut. -/
theorem lineSelector_sign_mean (g : Guard.Cut x s J) (N : ℕ) (v : x.H.E)
    (hN : x.F.number.P (Set.Iic (N : ℝ)) v = v) :
    rawMean g.M (RadialMotion.sign.act x v) = rawMean g.M v :=
  lineSelector_phase_mean g .sign (fun _ _ σ => QG.Scalar.Binding.RowSign.weight σ)
    (fun u n => QG.Scalar.Binding.RowSign.wave_sign x.θ.boundary.symmetry n u) (fun _ => rfl) N v hN

/-- Spatial translation preserves the selector mean on a finite occupation cut. -/
theorem lineSelector_spatial_mean (g : Guard.Cut x s J) (Y : Space3) (N : ℕ) (v : x.H.E)
    (hN : x.F.number.P (Set.Iic (N : ℝ)) v = v) :
    rawMean g.M ((RadialMotion.spatial Y).act x v) = rawMean g.M v := by
  let phase (d : Fields.GuardData) : ℂ :=
    character c.hbar (0, Y) (0, (c.hbar / c.length) • d.2.2.1)
  refine lineSelector_phase_mean g (.spatial Y) (fun _ d _ => phase d) ?_ (fun _ => rfl) N v hN
  intro u n
  have hLength : c.length ≠ 0 := (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)).ne'
  have hPhase (k : Shell n) :
      character c.hbar (0, Y) (freeTotal c.hbar k) =
        phase ((Fields.guardObservable c s).value n k) := by
    change character c.hbar (0, Y) (freeTotal c.hbar k) =
      character c.hbar (0, Y) (0, (c.hbar / c.length) • (c.length • (∑ i, k i)))
    simp only [character, zero_mul]
    rw [freeTotal_space, ← Finset.smul_sum, smul_smul, div_mul_cancel₀ _ hLength]
  filter_upwards [Scattering.fock_charge_bounded_wave x.F (charBB c.hbar (0, Y)) u n]
    with k hk σ
  change x.F.wave n (x.F.charge.bounded (character c.hbar (0, Y)) u) k σ = _
  rw [hk, Pi.smul_apply, smul_eq_mul, hPhase]

end QG.Scalar.Integration.RegisteredClockBlocks
