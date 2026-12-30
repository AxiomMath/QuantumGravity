import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedWeight
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerCarry

/-! Reduction of the dressed first-kick lower defect to the order-zero radial gain. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical LogMass QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem outgoing_dressed_power_price {h L R η κ p : ℝ}
    (hh : 0 < h) (hL : 0 < L) (hR : 0 < R) :
    (h*(h*L/(R*L^η))^(-1+κ))^p =
      h^(κ*p) * R^((1-κ)*p) * L^((η-1)*(1-κ)*p) := by
  let q := -1+κ
  have hRL : 0 < R*L^η := mul_pos hR (Real.rpow_pos_of_pos hL _)
  have hH : h*h^q = h^κ := by
    calc
      _ = h^(1 : ℝ)*h^q := by rw [Real.rpow_one]
      _ = h^κ := by rw [← Real.rpow_add hh, show 1+q = κ by dsimp only [q]; ring]
  have hBase : h*(h*L/(R*L^η))^q = h^κ * R^(1-κ) * L^((η-1)*(1-κ)) := by
    calc
      _ = h*(h^q * L^q/(R^q*L^(η*q))) := by
        rw [Real.div_rpow (mul_nonneg hh.le hL.le) hRL.le,
          Real.mul_rpow hh.le hL.le, Real.mul_rpow hR.le (Real.rpow_nonneg hL.le _),
          ← Real.rpow_mul hL.le]
      _ = (h*h^q)*(R^q)⁻¹*(L^q/L^(η*q)) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hR q),
          ne_of_gt (Real.rpow_pos_of_pos hL (η*q))]
      _ = _ := by
        rw [hH, ← Real.rpow_neg hR.le, ← Real.rpow_sub hL,
          show -q = 1-κ by dsimp only [q]; ring,
          show q-η*q = (η-1)*(1-κ) by dsimp only [q]; ring]
  change (h*(h*L/(R*L^η))^q)^p = _
  rw [hBase, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hh.le, ← Real.rpow_mul hR.le, ← Real.rpow_mul hL.le]

/-- The arbitrary capped first-kick orbit takes the strict lower piece
of the registered radial gain at the desired Hilbert clock rate.
The hypothesis on the raw defect is the order-zero projection of
the arbitrary-input lower gain on the very same installed radial map. -/
theorem rareReturn_outgoing_dressed_lower_gain {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hd : 25 ≤ windows.d) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {pack : Packets x} {collision : CollisionData} {factors : Factors x}
    (radial : RadialProduct.Data pack collision factors)
    (hEdge : 0 < c.mass*radial.M.B)
    (Z O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    {d dMax b₀ η κ loss ε K : ℝ} (hdMax : d ≤ dMax) (hb₀ : b₀ < c.mass*radial.M.B)
    (hη : 0 < η) (hη₁ : η < 1/2) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (hExponent : 3-ε ≤ (1-η)*(1-κ)*(3-loss)) (hK : 0 ≤ K)
    (hPrefix : ∀ v, boundedEnergy x dMax v →
      factors.placement (factors.binding (factors.clockRotation.symm
        (factors.occupied (factors.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v)
    (hGain : ∀ {v y : x.H.E}, x.F.energy.P (Iio (c.mass*radial.M.B)) v = v →
      Graph (((markedEnergyOccupation c.hbar).spectral S).mult
        (fun q => ((q.1^(3-loss)/(1+q.2)^(3 : ℕ) : ℝ) : ℂ))) v y →
      let T := coarseFreeEnergy x (c.mass*radial.M.B/32)
      ‖radial.low.apply.symm (T (radial.low.apply v)) - T v‖ ≤ K*‖y‖)
    (A : Shear c) {f : Amp} (hf : Annular f) :
    ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
      ∀ b t : ℝ, ∀ w : x.H.E, x.F.energy.P (Iic (R*L^η)) w = w →
        let E := x.F.energy
        let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
          factors.binding).trans factors.placement)
        let u := rareReturnOutgoingFirstKickFrame A S f L b w
        let v := E.P (Iic b₀) (O (Z (P (E.P (Iic d) (x.F.free t u)))))
        let T := coarseFreeEnergy x (c.mass*radial.M.B/32)
        let k := radial.low.apply.symm (T (radial.low.apply v)) - T v
        let Hₚ : Spectrum x.H := (Witness.carriedPVM factors.radial.symm E).spectral
        Graph E.operator v (T v) ∧ Graph Hₚ.operator v (T v + k) ∧
          ‖k‖ ≤ K*c.hbar^(κ*(3-loss))*L^(-3+ε)*R^3*‖w‖ := by
  let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
    factors.binding).trans factors.placement)
  have hP : ∀ v, boundedEnergy x dMax v → P v = v := hPrefix
  have hWeight := rareReturn_outgoing_dressed_first_kick_weight C ramp windows hd S hF Z P O hZ
    hdMax hb₀ hη hη₁ hκ hκ₁ hP hOuter A hf
  filter_upwards [eventually_ge_atTop (1 : ℝ), hWeight] with L hL hWeight
  intro R hR hRupper b t w hw E P' u v T k Hₚ
  obtain ⟨hCap,_,hMarked⟩ := hWeight R hR hRupper b t w hw
  have hp : 0 ≤ 3-loss := by linarith
  obtain ⟨y,hy,hyn⟩ := hMarked hp 3 (by norm_num; linarith)
  obtain ⟨hFree,hRadial,_⟩ := rareReturn_closing_radial_lower_column radial hEdge hCap
  refine ⟨hFree,hRadial,(hGain hCap hy).trans ?_⟩
  have hPrice : (c.hbar*(c.hbar*L/(R*L^η))^(-1+κ))^(3-loss) ≤
      c.hbar^(κ*(3-loss))*L^(-3+ε)*R^3 := by
    rw [outgoing_dressed_power_price c.quantum (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hR)]
    have hRexp : (1-κ)*(3-loss) ≤ (3 : ℝ) := calc
      _ ≤ 1*(3-loss) := mul_le_mul_of_nonneg_right (by linarith) hp
      _ ≤ _ := by linarith
    have hRpow : R^((1-κ)*(3-loss)) ≤ R^(3 : ℕ) := by
      rw [← Real.rpow_natCast]
      simpa only [Nat.cast_ofNat] using Real.rpow_le_rpow_of_exponent_le hR hRexp
    have hLpow : L^((η-1)*(1-κ)*(3-loss)) ≤ L^(-3+ε) := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      nlinarith only [hExponent]
    calc
      _ ≤ c.hbar^(κ*(3-loss))*R^3*L^(-3+ε) := by
        have hH := Real.rpow_nonneg c.quantum.le (κ*(3-loss))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hRpow hH) hLpow
          (Real.rpow_nonneg (zero_lt_one.trans_le hL).le _) (mul_nonneg hH (by positivity))
      _ = _ := by ring
  calc
    _ ≤ K*((c.hbar*(c.hbar*L/(R*L^η))^(-1+κ))^(3-loss)*‖w‖) :=
      mul_le_mul_of_nonneg_left hyn hK
    _ ≤ K*(c.hbar^(κ*(3-loss))*L^(-3+ε)*R^3*‖w‖) := by gcongr
    _ = _ := by ring

end QG.Scalar.Fields
