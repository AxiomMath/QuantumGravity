import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergySmall
import QG.Scalar.Fields.Operators.FreeFlightDerivative

/-! Raw energy insertion and signed free-clock comparison on the same band. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private softFlight_low from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

/-- The raw energy insertion pays the same cubic band radius on both displaced ranges. -/
theorem softEnergy_radial_band (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ {ξ : ℝ}, 0 < ξ → ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(91/100 : ℝ) →
      ∀ {v : x.H.E}, boundedEnergy x R v →
      let z := S.scaling L (S.displacement (L • toAmp c y) v)
      ∃ u e, Graph x.F.energy.operator z u ∧
        Graph x.F.energy.operator (f.radial z) (f.radial u + e) ∧
        ‖e‖ ≤ L^(-3+ξ) * R^3 * ‖v‖ := by
  obtain ⟨ε,hε,hRapid⟩ := softEnergy_radial_smooth R₀ S hF
    (hLower (1/2) (by norm_num) (by norm_num)) hUpper hOrder
  refine ⟨ε,hε,?_⟩
  intro M hM ξ hξ
  let θ := min ξ 1
  let loss := θ/4
  let η := min (θ/24) (1/100)
  have hθ : 0 < θ := lt_min hξ one_pos
  have hθ₁ : θ ≤ 1 := min_le_right ..
  have hθξ : θ ≤ ξ := min_le_left ..
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₁ : η ≤ 1/100 := min_le_right ..
  have hη₂ : η ≤ θ/24 := min_le_left ..
  have hLoss : 0 < loss := by dsimp only [loss]; positivity
  have hLoss₁ : loss < 1 := by dsimp only [loss]; linarith
  have hExponent : (-1+2*η)*(3-loss) ≤ -3+ξ/2 := by
    have hProduct := mul_nonneg hη.le hLoss.le
    dsimp only [loss] at *
    linarith
  obtain ⟨A,hA,hRapid⟩ := hRapid M hM hη 3
  obtain ⟨B,hB,hLocal⟩ := softEnergy_radial_small R₀ S hF hControl hLower hUpper
    hOrder M hM hη hη₁ hLoss hLoss₁ 3
  filter_upwards [eventually_ge_atTop (1:ℝ), hRapid, hLocal,
    (tendsto_rpow_atTop (by positivity : 0 < ξ/2)).eventually_ge_atTop (max A (2*B))]
    with L hL hRapid hLocal hAbsorb
  intro y hy hY ha hStage R hR hRTop v hv z
  let d := 1+L^2*normAmp y^2
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_le_one.trans hR
  have hR₃ : 1 ≤ R^3 := one_le_pow₀ hR
  have hTail : L^(-(3:ℝ)) ≤ L^(-3+ξ/2)*R^3 :=
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) hR₃)
  have hPay {C : ℝ} (hC : C ≤ L^(ξ/2)) :
      C*(L^(-3+ξ/2)*R^3)*‖v‖ ≤ L^(-3+ξ)*R^3*‖v‖ := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
      (norm_nonneg _)).trans_eq ?_
    rw [← mul_assoc (L^(ξ/2)), ← Real.rpow_add hL₀, show ξ/2+(-3+ξ/2) = -3+ξ by ring]
  by_cases hd : d ≤ R*L^η
  · obtain ⟨u,e,hu,he,hDefect⟩ := hLocal hy hY ha hR hRTop hd hv
    have hLeg : (R*L^(-1+2*η))^(3-loss) ≤ L^(-3+ξ/2)*R^3 := by
      rw [Real.mul_rpow hR₀ (by positivity), ← Real.rpow_mul hL₀.le,
        mul_comm (L^(-3+ξ/2)), ← Real.rpow_natCast R 3]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hR (by
        simpa only [Nat.cast_ofNat] using sub_le_self (3:ℝ) hLoss.le))
        (Real.rpow_le_rpow_of_exponent_le hL hExponent) (by positivity) (by positivity)
    refine ⟨u,e,hu,he,hDefect.trans ?_⟩
    calc
      _ ≤ B*((L^(-3+ξ/2)*R^3)+(L^(-3+ξ/2)*R^3))*‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hLeg hTail) hB)
          (norm_nonneg _)
      _ = (2*B)*(L^(-3+ξ/2)*R^3)*‖v‖ := by ring
      _ ≤ _ := hPay ((le_max_right _ _).trans hAbsorb)
  · have hd' := lt_of_not_ge hd
    have hBig : L^η < d := (le_mul_of_one_le_left (by positivity) hR).trans_lt hd'
    have hCap : R ≤ d*L^(-η) := by
      rw [Real.rpow_neg hL₀.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).mpr hd'.le
    obtain ⟨u,e,hu,he,hDefect⟩ := hRapid hy hY ha hStage hBig
      (boundedEnergy_mono (le_min hCap hRTop) hv)
    refine ⟨u,e,hu,he,hDefect.trans ?_⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTail hA)
      (norm_nonneg _)).trans (hPay ((le_max_left _ _).trans hAbsorb))

private theorem softEnergy_weight_flight (t : ℝ) (g : Amp) (w : Space3 → ℝ) :
    weightedAmp (freeFlight t g) w = freeFlight t (weightedAmp g w) := by
  funext k i
  simp only [weightedAmp, Pi.smul_apply, freeFlight, Complex.real_smul]
  ring

/-- The stage test and the input band persist along every signed free orbit. -/
theorem softEnergy_moving_clock (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ {ξ : ℝ}, 0 < ξ → ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(91/100 : ℝ) →
      ∀ {v : x.H.E}, boundedEnergy x R v → ∀ T : ℝ,
      ‖softMovingClock f S L T (L • toAmp c y) v - x.F.free T v‖ ≤
        (|T|/c.hbar) * L^(-2+ξ) * R^3 * ‖v‖ := by
  obtain ⟨ε,hε,hEnergy⟩ := softEnergy_radial_band R₀ S hF hControl hLower hUpper hOrder
  refine ⟨ε,hε,?_⟩
  intro M hM ξ hξ
  filter_upwards [eventually_ge_atTop (1:ℝ), hEnergy M hM hξ] with L hL hEnergy
  intro y hy hY ha hStage R hR hRTop v hv T
  let g := L • toAmp c y
  let z := S.scaling L (S.displacement g v)
  have hL₀ := zero_lt_one.trans_le hL
  have hg : Amplitude g := line_valid ha L
  have hX (t : ℝ) (m : ℕ) : xNorm m (freeFlight t y) = xNorm m y := by
    simp only [xNorm, xWeight, softEnergy_weight_flight, normAmp_flight]
  obtain ⟨u,_,hu,_,_⟩ := hEnergy hy hY ha hStage hR hRTop hv
  rw [softMovingClock_sub_free_norm f S hF hL₀ T hg]
  change ‖x.F.free (L*T) (f.radial z) - f.radial (x.F.free (L*T) z)‖ ≤ _
  have hCommutator := softFlight_low f.radial hu (L*T) (M := L^(-3+ξ)*R^3*‖v‖) (by
    intro s _
    let t := T*s
    let v' := x.F.free t v
    let y' := freeFlight t y
    have hy' : SmoothEnergy y' := fun m => freeFlight_X t (hy m)
    have hY' (m : ℕ) : xNorm m y' ≤ M m := (hX t m).trans_le (hY m)
    have hStage' : xNorm 1 y' ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε := by
      simpa only [y', hX] using hStage
    have hAmp : toAmp c y' = freeFlight t (toAmp c y) := softEnergy_weight_flight t y _
    have ha' : Amplitude (toAmp c y') := hAmp.symm ▸ freeFlight_valid t ha
    have hLabel : L • toAmp c y' = freeFlight t g := by
      rw [hAmp]
      funext k i
      simp only [g, Pi.smul_apply, freeFlight, Complex.real_smul]
      ring
    have hOrbit : x.F.free ((L*T)*s) z = S.scaling L (S.displacement (L • toAmp c y') v') := by
      rw [show (L*T)*s = L*t by dsimp only [t]; ring]
      dsimp only [z,v']
      rw [hF, S.free_scaling c.quantum hL₀, S.free_displacement c.quantum t hg, hLabel]
    obtain ⟨w,e,hw,he,heN⟩ := hEnergy hy' hY' ha' hStage' hR hRTop
      (response_free_boundedEnergy t hv)
    rw [← hOrbit] at hw he
    have hTransport := boundedPreserves freqMeas (forwardBB c.hbar ((L*T)*s)) hu
    rw [graphUnique hw hTransport] at he
    have hvN : ‖v'‖ = ‖v‖ := (lowerClock_freeUnitary x t).norm_map v
    exact ⟨e,he,heN.trans_eq (by rw [hvN])⟩)
  refine hCommutator.trans_eq ?_
  rw [abs_mul, abs_of_pos hL₀]
  have hScale : L * L^(-3+ξ) = L^(-2+ξ) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀, show 1+(-3+ξ) = -2+ξ by ring]
  calc
    _ = (|T|/c.hbar)*(L*L^(-3+ξ))*R^3*‖v‖ := by ring
    _ = _ := by rw [hScale]

end QG.Scalar.Dynamics.Radiation
