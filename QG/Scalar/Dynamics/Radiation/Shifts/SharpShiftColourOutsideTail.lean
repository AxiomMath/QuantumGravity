import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActive

/-! Exponential propagation on every whole-block band, with no vacuum condition. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private colour_band_vacuum_of_wave from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActive

variable {H : Hilbert} {c : Constants}

/-- The fixed exponential price applies to either a whole-block band or
its complement and uses the original finite forms and their two limits. -/
theorem sharp_colour_whole_band_exp {n : ℕ} (C : WickVertexCubeFamily n)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows n c) (hd : 25 ≤ w.d)
    (hcap : ∀ j, w.cap j ≤ 2*⌊((2 : ℝ)^(w.d+j))^2*(w.J j)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (U : Fin 2 → ℕ → ℕ → Op H) (W : Fin 2 → ℕ → ℝ → Unitary H H)
    (V : Fin 2 → ℝ → Unitary H H) :
    let r (j : ℕ) := (2 : ℝ)^(w.d+j)
    let ℓ (j : ℕ) := wickVertexDyadicStageLength (w.J j)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    (∀ i j n x y, ⟪x, U i j n y⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (w.I n) S (w.cap n) (w.F n) (D j) x y) →
    (∀ i M (t : ℝ) (v : H.E),
      let T (j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
      Tendsto (fun j => NormedSpace.exp (((t : ℂ)*Complex.I) • T j) v) atTop (𝓝 (W i M t v))) →
    (∀ i (v : H.E), TendstoUniformly (fun M t => W i M (-t/c.hbar) v) (fun t => V i t v) atTop) →
    ∃ θ > (0 : ℝ), ∃ q > (0 : ℝ), ∀ (i : Fin 2) (t : ℝ), |t| ≤ 1 →
      ∀ (B : Set ℝ) (hB : MeasurableSet B),
        (∀ j : ℕ, Nat.sqrt (w.d+j) % 2 = i.val →
          wickVertexDyadic_annulus (r j) (ℓ j) ⊆ {k | ‖k‖ ∈ B} ∨
          Disjoint (wickVertexDyadic_annulus (r j) (ℓ j)) {k | ‖k‖ ∈ B}) →
        let E := impulseActiveEnergy S c.hbar (hB.preimage continuous_norm.measurable)
        ∀ (a b : ℝ), 0 ≤ b → ∀ v : H.E, E.P (Iic a) v = v →
          ‖E.P (Ioi b) (V i t v)‖ ≤ Real.exp (θ*(a-q*b)) * ‖v‖ := by
  intro r ℓ D hU hW hV
  obtain ⟨M,hM,hPrice⟩ := rareReturn_closing_colour_uniform_price w hd hcap
  obtain ⟨Q,hQ,hTail⟩ := colour_active_tail (H := H) C R hρ hρ₀ hρ₁ w
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  let θ := 1/(4*w.C₁)
  let q := Real.exp (-(1/c.hbar*(Q*M)))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  refine ⟨θ,hθ,q,Real.exp_pos _,?_⟩
  intro i t ht B hB hSplit E a b hb v hv
  have hEmpty : ((relativeEntry_countBandNumber {k : Space3 | ‖k‖ ∈ (∅ : Set ℝ)}
      (MeasurableSet.empty.preimage continuous_norm.measurable)).spectral S).P (Iio 1) v = v :=
    colour_band_vacuum_of_wave S (MeasurableSet.empty.preimage continuous_norm.measurable) v
      fun m => ae_of_all _ fun _ hk => by simp at hk
  have hStep : 2*θ*(2*w.C₁/(2 : ℝ)^((0 : ℕ)*0)) ≤ 1 := by
    apply le_of_eq
    simp only [θ, zero_mul, pow_zero, div_one]
    field_simp
    norm_num
  have h := hTail S i 0 hB (Bad := ∅) MeasurableSet.empty (fun _ => False)
    (U i) (W i) (V i) hSplit
    (fun _ _ hr => hr.elim) (fun _ _ _ => by simp) (fun _ _ _ _ => Nat.zero_le _)
    (hU i) (hW i) (hV i) hM.le (fun j _ _ => hPrice j)
    (b := b) hθ.le hStep t v hEmpty hv
  have ht' : |t/c.hbar| ≤ 1/c.hbar := by
    rw [abs_div, abs_of_pos c.quantum]
    exact div_le_div_of_nonneg_right ht c.quantum.le
  have hq : q ≤ Real.exp (-(|t/c.hbar| * (Q*M))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht' (mul_nonneg hQ hM.le)))
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hθ.le) hb
  rw [mul_sub, ← mul_assoc θ q b]
  exact sub_le_sub_left hs _

theorem colour_exp_ratio_rapid {θ q α β : ℝ} (hθ : 0 < θ) (hq : 0 < q)
    (hαβ : α < β) (hβ : 0 < β) (N : ℕ) :
    ∀ᶠ d : ℝ in atTop, Real.exp (θ*(d^α-q*d^β)) ≤ 1/d^N := by
  let κ := θ*q/2
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hDecay := (tendsto_rpow_atTop hβ).eventually
    (isLittleO_exp_neg_mul_rpow_atTop hκ (-(N : ℝ)/β)).eventuallyLE
  have hRate := (tendsto_rpow_atTop (sub_pos.mpr hαβ)).eventually_ge_atTop (2/q)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRate, hDecay] with d hd hRate hDecay
  have hdα : 0 < d^α := Real.rpow_pos_of_pos hd _
  have hdβ : 0 < d^β := Real.rpow_pos_of_pos hd _
  have hSmall : d^α ≤ q/2*d^β := by
    have hh : 2/q ≤ d^(β-α) := hRate
    rw [Real.rpow_sub hd] at hh
    have hh' := (le_div_iff₀ hdα).mp hh
    have hh'' := mul_le_mul_of_nonneg_left hh' (show 0 ≤ q/2 by positivity)
    calc
      _ = (q/2)*((2/q)*d^α) := by field_simp
      _ ≤ _ := hh''
  have hBound : ‖Real.exp (-κ*d^β)‖ ≤ ‖(d^β)^(-(N : ℝ)/β)‖ := hDecay
  rw [← Real.rpow_mul hd.le, show β*(-(N : ℝ)/β) = -(N : ℝ) by field_simp,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hd.le _),
    Real.rpow_neg hd.le, Real.rpow_natCast, ← one_div] at hBound
  refine (Real.exp_le_exp.mpr ?_).trans hBound
  have hh := mul_le_mul_of_nonneg_left hSmall hθ.le
  dsimp only [κ]
  linarith only [hh]

end QG.Scalar.Dynamics.Radiation
