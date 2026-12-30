import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerCompensated

/-! The conditional lower radial carry with the undifferentiated budget. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

/-- The actual inverse closing displacement has the same comoving norm as
the displacement in the first kick. The flight and the sign are exact. -/
theorem rareReturn_closing_inverse_label {f : Amp} (hf : Amplitude f)
    {δ M L : ℝ} (hL : 0 < L) (hBand : ∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0)
    (b T : ℝ) :
    let α := (-((L*b : ℝ) : ℂ)) • freeFlight T f
    Amplitude α ∧ (∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → α k = 0) ∧
      normAmp α = normAmp (((L*b : ℝ) : ℂ) • f) ∧
      dilate L α = -((b : ℂ) • freeFlight (L*T) (L • dilate L f)) := by
  intro α
  have hα : Amplitude α := amplitude_smul _ (freeFlight_valid _ hf)
  refine ⟨hα, ae_of_all _ (fun k hk => ?_), ?_, ?_⟩
  · funext i
    change (-((L*b : ℝ) : ℂ)) * freeFlight T f k i = 0
    rw [freeFlight, congrFun (hBand k hk) i]
    simp
  · rw [← ampLp_norm hα, show α = _ from rfl, ampLp_smul _ (freeFlight_valid _ hf),
      ← ampLp_norm (amplitude_smul (((L*b : ℝ) : ℂ)) hf), ampLp_smul _ hf,
      norm_smul, norm_smul, norm_neg, ampLp_norm (freeFlight_valid T hf), ampLp_norm hf,
      normAmp_flight]
  · have hFlight : freeFlight (L*T) ((L : ℂ) • dilate L f) =
        (L : ℂ) • freeFlight (L*T) (dilate L f) := by
      funext k i
      simp only [freeFlight, Pi.smul_apply, smul_eq_mul]
      ring
    change dilate L ((-((L*b : ℝ) : ℂ)) • freeFlight T f) =
      -((b : ℂ) • freeFlight (L*T) ((L : ℂ) • dilate L f))
    rw [dilate_smul_amp, hFlight, flight_dilate hL, Complex.ofReal_mul,
      smul_smul, mul_comm (b : ℂ), neg_smul]

variable {c : Constants} {x : Realized c}
variable {pack : Packets x} {A : CollisionData} {factors : Factors x}

/-- Rejoin the exact signed opening contribution before estimating the
installed clock defect. The registered free comparison kills vacuum. -/
theorem rareReturn_closing_clock_full_input
    (hAssigned : Assigned x factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (shear : Shear c) (B : WhiteBasis) (g : Amp) (L t b : ℝ) (opening : x.H.E) :
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let Δ (v : x.H.E) := D (x.F.free t (U v) - U (x.F.free t v))
    let u := shear.W S B ((b : ℂ) • g) S.vac
    let r := u - S.vac - (b : ℂ) • opening
    Δ r + (b : ℂ) • Δ opening = Δ u := by
  intro U D Δ u r
  have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum, hF]; rfl
  have hU : U S.vac = S.vac := by
    change x.energyMap (x.J S.vac) = S.vac
    have hP := (factors.symmetries factors.particle (by simp)).1
    have hR := (factors.symmetries factors.radial (by simp)).1
    rw [← ho, fieldMap_preserves_vacuum hAssigned, hAssigned.1,
      show x.o = x.F.o from x.Q.vacuum, LinearIsometryEquiv.trans_apply,
      factors.particle.symm_apply_eq.mpr hP.symm, hR]
  have hVac : x.F.free t S.vac = S.vac := by
    rw [← translations_time x.F, ← ho, show x.o = x.F.o from x.Q.vacuum]
    exact vacuum_character x.F (-t,0)
  have hΔ : Δ S.vac = 0 := by simp only [Δ,hU,hVac,sub_self,map_zero]
  have hRejoin : Δ r = Δ u - Δ S.vac - (b : ℂ) • Δ opening := by
    simp only [Δ,r,map_sub,map_smul,smul_sub]
    abel
  rw [hRejoin,hΔ,sub_zero,sub_add_cancel]

/-- Apply the generator gain to the exact lower column before its forward radial map. The
homogeneous graphs of the mapped column enter the checked inverse carry with a single
undifferentiated budget. -/
theorem rareReturn_closing_kicked_lower_after_carry
    (R : RadialProduct.Data pack A factors) (hB : 0 < c.mass * R.M.B)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {m j ℓ : ℕ}
    {K K₁ K₂ : ℝ} (hK : 0 ≤ K) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hInv : ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      let U := x.J.trans x.energyMap
      Graph ((S.fock (L*c.hbar)).energy.power j) v z →
        (S.fock (L*c.hbar)).energy.graphBound m (U.symm v) (K*‖z‖))
    (hForward : ∀ i ≤ j, ∀ {v z : x.H.E},
      x.F.energy.P (Iio (c.mass*R.M.B)) v = v →
      Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) v z →
      ∃ w, Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) (factors.radial v) w ∧
        ‖w‖ ≤ K₂*‖z‖)
    {δ M loss η : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (hη : 0 < η)
    (hGain : ∀ {v : x.H.E}, x.F.energy.P (Iio (c.mass*R.M.B)) v = v →
      let Y := R.low.apply
      let T := coarseFreeEnergy x (c.mass*R.M.B/32)
      let k := Y.symm (T (Y v)) - T v
      ∀ i ≤ j, ∀ {u : x.H.E},
        Graph (((markedEnergyOccupation c.hbar).spectral S).mult
          (fun q => ((q.1^((i : ℝ)+3-loss)/(1+q.2)^ℓ : ℝ) : ℂ))) v u →
        ∃ z, Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) k z ∧ ‖z‖ ≤ K₁*‖u‖) :
    ∃ C ≥ (0 : ℝ), ∀ {L G : ℝ}, 1 ≤ L → 0 ≤ G → ∀ {α : Amp}, Amplitude α →
      (∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → α k = 0) →
      ∀ (a : ℝ) {v : x.H.E},
        let E := x.F.energy
        let B := c.mass*R.M.B
        let Y := R.low.apply
        let T := coarseFreeEnergy x (B/32)
        let y := T v
        let k := Y.symm (T (Y v)) - y
        let Hₚ : Spectrum x.H := (Witness.carriedPVM factors.radial.symm E).spectral
        let D := (x.F.scaling L).symm
        let U := x.J.trans x.energyMap
        let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (dilate L α))).trans D)
        E.P (Iio B) v = v →
        (∀ i ≤ j, ∃ u, Graph (((markedEnergyOccupation c.hbar).spectral S).mult
          (fun q => ((q.1^((i : ℝ)+3-loss)/(1+q.2)^ℓ : ℝ) : ℂ))) v u ∧
          (1+(normAmp α)^2)^m*‖u‖ ≤ G*(c.hbar*L^(-1+η))^((i : ℝ)+3-loss)) →
        Graph E.operator v y ∧
          Graph Hₚ.operator v (y+k) ∧
          E.graphBound m (Q (D (x.F.free a (factors.radial k))))
            (C*G*L^(-3+loss+η*((j : ℝ)+3))) := by
  obtain ⟨C,hC,hCarry⟩ := rareReturn_closing_radial_lower_after_carry R hB S hF hK hInv hδ hM
  let M₀ := (max 1 c.hbar)^((j : ℝ)+3)
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  refine ⟨C*(K₂*K₁*M₀), by positivity, ?_⟩
  intro L G hL hG α hα hBand a v E B Y T y k Hₚ D U Q hv hMom
  let s := -3+loss+η*((j : ℝ)+3)
  let W := (1+(normAmp α)^2)^m
  let price := K₂*K₁*M₀*G*L^s
  have hL₀ := zero_lt_one.trans_le hL
  have hW : 0 < W := by dsimp [W]; positivity
  have hPrice : 0 ≤ price := by dsimp [price]; positivity
  obtain ⟨_,_,hk⟩ := rareReturn_closing_radial_lower_column R hB hv
  have hP (i : ℕ) (hi : i ≤ j) :
      (c.hbar*L^(-1+η))^((i : ℝ)+3-loss) ≤ M₀*L^s/L^i := by
    let r := (i : ℝ)+3-loss
    have hr : 0 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hij : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi
    have hq : r ≤ (j : ℝ)+3 := by dsimp [r]; linarith
    have hH : c.hbar^r ≤ M₀ := (Real.rpow_le_rpow c.quantum.le (le_max_right _ _) hr).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hq)
    have hexp : (-1+η)*r ≤ s-(i : ℝ) := by
      have hq' := mul_le_mul_of_nonneg_left hq hη.le
      dsimp [s,r] at *
      linarith only [hq']
    change (c.hbar*L^(-1+η))^r ≤ _
    rw [Real.mul_rpow c.quantum.le (Real.rpow_nonneg hL₀.le _), ← Real.rpow_mul hL₀.le]
    calc
      _ ≤ M₀*L^(s-(i : ℝ)) := mul_le_mul hH
        (Real.rpow_le_rpow_of_exponent_le hL hexp) (Real.rpow_nonneg hL₀.le _) hM₀
      _ = _ := by rw [Real.rpow_sub hL₀,Real.rpow_natCast,mul_div_assoc]
  have hOut (i : ℕ) (hi : i ≤ j) :
      ∃ w, Graph (E.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) (factors.radial k) w ∧
        ‖w‖ ≤ (price/W)/L^i := by
    obtain ⟨u,hu,huN⟩ := hMom i hi
    obtain ⟨z,hz,hzN⟩ := hGain hv i hi hu
    obtain ⟨w,hw,hwN⟩ := hForward i hi hk hz
    refine ⟨w,hw,?_⟩
    have huN' : ‖u‖ ≤ G*(M₀*L^s/L^i)/W := by
      apply (le_div_iff₀ hW).mpr
      rw [mul_comm]
      exact huN.trans (mul_le_mul_of_nonneg_left (hP i hi) hG)
    calc
      _ ≤ K₂*(K₁*‖u‖) := hwN.trans (mul_le_mul_of_nonneg_left hzN hK₂)
      _ ≤ K₂*(K₁*(G*(M₀*L^s/L^i)/W)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huN' hK₁) hK₂
      _ = _ := by dsimp only [price]; field_simp
  obtain ⟨hy,hfit,z,hz,hzN⟩ := hCarry hL hα hBand a hPrice hv hOut
  refine ⟨hy,hfit,z,hz,?_⟩
  exact hzN.trans_eq (by dsimp only [price,s]; ring)


/-- On the exact signed orbit, the large-strength lower radial source has
the undifferentiated carried graph budget, conditional on the installed
lower gain and the two radial propagation interfaces. -/
theorem rareReturn_closing_compensated_lower_budget {N : ℕ}
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hd : 25 ≤ windows.d)
    (hcap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (R : RadialProduct.Data pack A factors) (hB : 0 < c.mass*R.M.B)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z P O : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) (shear : Shear c)
    {δ M J η loss : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hη : 0 < η) (hη₁ : η < 1) (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    {d dMax b₀ : ℝ} (hd₀ : 0 ≤ d) (hdMax : d ≤ dMax)
    (hb₀ : 0 ≤ b₀) (hEdge : b₀ < c.mass*R.M.B)
    (hPrefix : ∀ v, (S.fock c.hbar).energy.P (Iic dMax) v = v → P v = v)
    (hOuter : ∀ v, (S.fock c.hbar).energy.P (Iic b₀) v = v → O v = v)
    {m j ℓ : ℕ} (hℓ : j+3+m ≤ ℓ)
    {K K₁ K₂ : ℝ} (hK : 0 ≤ K) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hInv : ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      let U := x.J.trans x.energyMap
      Graph ((S.fock (L*c.hbar)).energy.power j) v z →
        (S.fock (L*c.hbar)).energy.graphBound m (U.symm v) (K*‖z‖))
    (hForward : ∀ i ≤ j, ∀ {v z : x.H.E},
      x.F.energy.P (Iio (c.mass*R.M.B)) v = v →
      Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) v z →
      ∃ w, Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) (factors.radial v) w ∧
        ‖w‖ ≤ K₂*‖z‖)
    (hGain : ∀ {v : x.H.E}, x.F.energy.P (Iio (c.mass*R.M.B)) v = v →
      let Y := R.low.apply
      let T := coarseFreeEnergy x (c.mass*R.M.B/32)
      let k := Y.symm (T (Y v)) - T v
      ∀ i ≤ j, ∀ {u : x.H.E},
        Graph (((markedEnergyOccupation c.hbar).spectral S).mult
          (fun q => ((q.1^((i : ℝ)+3-loss)/(1+q.2)^ℓ : ℝ) : ℂ))) v u →
        ∃ z, Graph (x.F.energy.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) k z ∧ ‖z‖ ≤ K₁*‖u‖) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
      ∀ (B₀ : WhiteBasis) {f : Amp}, Amplitude f →
      (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ J →
      let g := L • dilate L f
      ∀ {opening : x.H.E},
      HasDerivAt (fun b : ℝ => shear.W S B₀ ((b : ℂ) • g) S.vac) opening 0 →
      ∀ (b T σ : ℝ), L*b^2 ≤ 1 →
        let E := x.F.energy
        let t := L*T
        let u := shear.W S B₀ ((b : ℂ) • g) S.vac
        let v := E.P (Iic b₀) (O (Z (P (E.P (Iic d) (x.F.free (t*σ) u)))))
        let y := coarseFreeEnergy x (c.mass*R.M.B/32) v
        let Y := R.low.apply
        let k := Y.symm (coarseFreeEnergy x (c.mass*R.M.B/32) (Y v)) - y
        let Hₚ : Spectrum x.H := (Witness.carriedPVM factors.radial.symm E).spectral
        let D := (x.F.scaling L).symm
        let U := x.J.trans x.energyMap
        let q := freeFlight t g
        let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (-((b : ℂ) • q)))).trans D)
        Graph E.operator v y ∧ Graph Hₚ.operator v (y+k) ∧
          E.graphBound m (Q (D (x.F.free (t-t*σ) (factors.radial k))))
            (G L*L^(-3+loss+η*((j : ℝ)+3))) := by
  obtain ⟨G,hG,hG₀,hDressed⟩ := rareReturn_closing_dressed_kicked_weight C ramp hρ hρ₀ hρ₁
    windows hd hcap S Z P O hZ shear hδ hM hJ hη hη₁ hd₀ hdMax hb₀ hEdge hPrefix hOuter m
  obtain ⟨C₀,hC₀,hCarry⟩ := rareReturn_closing_kicked_lower_after_carry
    R hB S hF hK hK₁ hK₂ hInv hForward hδ hM hLoss hLoss₁ hη hGain
  refine ⟨fun L => C₀*G L, radialSubpower_mul (radialSubpower_const C₀) hG,
    fun L => mul_nonneg hC₀ (hG₀ L), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hDressed] with L hL hDressed
  intro B₀ f hf hBand hfN g opening hOpen b T σ hb E t u v y Y k Hₚ D U q Q
  let α := (-((L*b : ℝ) : ℂ)) • freeFlight T f
  obtain ⟨hα,hαBand,hαNorm,hαLabel⟩ :=
    rareReturn_closing_inverse_label hf (zero_lt_one.trans_le hL) hBand b T
  obtain ⟨hv,_,hMom⟩ := hDressed B₀ hf hBand hfN hOpen b T σ hb
  have hEq : v = (S.fock c.hbar).energy.P (Iic b₀)
      (O (Z (P ((S.fock c.hbar).energy.P (Iic d) ((S.fock c.hbar).free (L*T*σ) u))))) := by
    dsimp only [v,E,t]
    rw [hF]
  have hv' : E.P (Iio (c.mass*R.M.B)) v = v := by
    dsimp only [E]
    rw [hF,hEq]
    exact hv
  have hPaid : ∀ i ≤ j, ∃ u', Graph (((markedEnergyOccupation c.hbar).spectral S).mult
      (fun a => ((a.1^((i : ℝ)+3-loss)/(1+a.2)^ℓ : ℝ) : ℂ))) v u' ∧
      (1+(normAmp α)^2)^m*‖u'‖ ≤ G L*(c.hbar*L^(-1+η))^((i : ℝ)+3-loss) := by
    intro i hi
    have hp : 0 ≤ (i : ℝ)+3-loss := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hi
    have hℓ' : (j : ℝ)+3+(m : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hCut : (i : ℝ)+3-loss+(m : ℝ) ≤ ℓ := by linarith
    rw [hEq,hαNorm]
    exact hMom hp ℓ hCut
  have h := hCarry hL (hG₀ L) hα hαBand (t-t*σ) hv' hPaid
  change dilate L α = -((b : ℂ) • q) at hαLabel
  have hQ : Q = unitaryOp (((U.trans D).symm.trans (S.displacement (dilate L α))).trans D) := by
    dsimp only [Q]
    rw [hαLabel]
  rw [hQ]
  exact h

end QG.Scalar.Fields
