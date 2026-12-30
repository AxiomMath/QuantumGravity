import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSignedIntegral
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedLowerGain
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

/-! The weighted signed lower radial contribution on the bounded-count first kick. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Scattering Witness QG.Spectral QG.Approximation
open RadialRegistration
open private outgoing_dressed_power_price from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedLowerGain
open private closingClock_free_scaled_energy_graph from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerCarry
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
open private closing_lower_cap_erases from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerCompensated
open private opening_cut_free_commutes from QG.Scalar.Fields.Returns.Closing.RareReturnClosingOpeningWait

variable {c : Constants} {x : Realized c} {factors : Factors x}
variable {pack : Packets x} {collision : CollisionData}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Pay all homogeneous powers of the lower radial commutator before
undoing dilation. The graph price on the returned primitive keeps the
incident dyad exponent and the signed duration. -/
theorem rareReturn_outgoing_low_radial_signed_price {N : ℕ}
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (windows : SplittingWindows N c) (hStart : 25 ≤ windows.d)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z P O : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) (radial : RadialProduct.Data pack collision factors)
    {d dMax b₀ η κ loss ε : ℝ} (hdMax : d ≤ dMax) (hb₀ : b₀ < c.mass*radial.M.B)
    (hη : 0 < η) (hη₁ : η < 1/2) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hLoss : 0 < loss) (hLoss₁ : loss < 1) (m : ℕ)
    (hExponent : (m : ℝ)+3-ε ≤ (1-η)*(1-κ)*((m : ℝ)+3-loss))
    (hPrefix : ∀ v, boundedEnergy x dMax v → P v = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v)
    (hGain : AppliedLowerGain radial S loss m (m+3))
    (A : Shear c) {f : Amp} (hf : Annular f) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
      ∀ b T : ℝ, ∀ w : x.H.E, x.F.energy.P (Iic (R*L^η)) w = w →
        let u := rareReturnOutgoingFirstKickFrame A S f L b w
        let t := L*T
        let source := closingLowerRadialSource radial Z P O d b₀ L t u
        x.F.energy.graphBound m
          (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source (t*σ)))
          (K * (|T|/c.hbar) * L^(-2+ε)*R^(m+3)*‖w‖) := by
  obtain ⟨K₁,K₂,hK₁,hK₂,hForward,hGain⟩ := hGain
  let rate := (1-η)*(1-κ)
  let B := (max 1 c.hbar)^((m : ℝ)+3)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let K₀ := K₂*K₁*B
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hRate₁ : rate ≤ 1 := by
    dsimp only [rate]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (show η ≤ 1 by linarith))
      (show 1-κ ≤ 1 by linarith)).trans (by linarith)
  have hRate : 0 ≤ rate := mul_nonneg (by linarith) (by linarith)
  refine ⟨2^m*K₀,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    rareReturn_outgoing_dressed_first_kick_weight C ramp windows hStart S hF Z P O hZ
      hdMax hb₀ hη hη₁ hκ hκ₁ hPrefix hOuter A hf] with L hL hFrame
  intro R hR hRup b T w hw u t source
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_lt_one.trans_le hR
  let price := K₀*L^(-3+ε)*R^(m+3)*‖w‖
  have hprice : 0 ≤ price := by dsimp only [price]; positivity
  have hPoint (σ : ℝ) : x.F.energy.graphBound m (source (t*σ)) ((2 : ℝ)^m*price) := by
    let E := x.F.energy
    let edge := c.mass*radial.M.B
    let a := t*σ
    let v := E.P (Iic b₀) (O (Z (P (E.P (Iic d) (x.F.free a u)))))
    let k := closingLowerRadialDefect radial Z P O d b₀ u a
    obtain ⟨hv,_,hMarked⟩ := hFrame R hR hRup b a w hw
    obtain ⟨_,_,hk⟩ := rareReturn_closing_radial_lower_column radial radial.low.shifts.small.1 hv
    have hMom (i : ℕ) (hi : i ≤ m) :
        ∃ z, Graph (E.mult (fun e : ℝ => ((e^i : ℝ) : ℂ))) (factors.radial k) z ∧
          ‖z‖ ≤ price/L^i := by
      let p := (i : ℝ)+3-loss
      have hip : (i : ℝ) ≤ m := by exact_mod_cast hi
      have hp : 0 ≤ p := by dsimp only [p]; linarith [Nat.cast_nonneg (α := ℝ) i]
      have hpM : p ≤ (m : ℝ)+3 := by dsimp only [p]; linarith
      have hpI : p ≤ (m+3 : ℕ) := by push_cast; exact hpM
      obtain ⟨y,hy,hyN⟩ := hMarked hp (m+3) hpI
      obtain ⟨z,hz,hzN⟩ := hGain hv i hi hy
      obtain ⟨g,hg,hgN⟩ := hForward i hi hk hz
      refine ⟨g,hg,hgN.trans ((mul_le_mul_of_nonneg_left hzN hK₂).trans ?_)⟩
      have hEnergy : c.hbar^(κ*p) ≤ B := by
        have hκp : 0 ≤ κ*p := mul_nonneg hκ.le hp
        have hExp : κ*p ≤ (m : ℝ)+3 := (mul_le_of_le_one_left hp hκ₁.le).trans hpM
        exact (Real.rpow_le_rpow c.quantum.le (le_max_right _ _) hκp).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hExp)
      have hRadius : R^((1-κ)*p) ≤ R^(m+3 : ℕ) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hR
        push_cast
        exact (mul_le_of_le_one_left hp (by linarith)).trans hpM
      have hExp : (η-1)*(1-κ)*p ≤ -3+ε-(i : ℝ) := by
        have hCompare := mul_nonneg (sub_nonneg.mpr hRate₁) (sub_nonneg.mpr hip)
        change (m : ℝ)+3-ε ≤ rate*((m : ℝ)+3-loss) at hExponent
        calc
          _ = -rate*p := by dsimp only [rate]; ring
          _ ≤ _ := by dsimp only [p] at *; nlinarith only [hCompare,hExponent]
      have hScale : (c.hbar*(c.hbar*L/(R*L^η))^(-1+κ))^p ≤
          B*L^(-3+ε-(i : ℝ))*R^(m+3 : ℕ) := by
        rw [outgoing_dressed_power_price c.quantum hL₀ hR₀]
        calc
          _ ≤ B*R^(m+3 : ℕ)*L^(-3+ε-(i : ℝ)) :=
            mul_le_mul (mul_le_mul hEnergy hRadius (Real.rpow_nonneg hR₀.le _) hB)
              (Real.rpow_le_rpow_of_exponent_le hL hExp)
              (Real.rpow_nonneg hL₀.le _) (by positivity)
          _ = _ := by ring
      calc
        K₂*(K₁*‖y‖) ≤ K₂*(K₁*((c.hbar*(c.hbar*L/(R*L^η))^(-1+κ))^p*‖w‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyN hK₁) hK₂
        _ ≤ K₂*(K₁*((B*L^(-3+ε-(i : ℝ))*R^(m+3 : ℕ))*‖w‖)) := by gcongr
        _ = price/L^i := by
          rw [Real.rpow_sub hL₀,Real.rpow_natCast]
          dsimp only [price,K₀]
          ring
    obtain ⟨g,hg,hgN⟩ := rareReturn_closing_scaled_graph_of_homogeneous S hF m hL₀ hMom
    have hFree := closingClock_free_scaled_energy_graph S hF hL₀ m (t-a) hg
    have hScaled := (rareReturn_ordered_scaledGraph S c hL₀ m _ _).mp hFree
    have hNorm : ‖(S.scaling L).symm (x.F.free (t-a) g)‖ = ‖g‖ := by
      rw [LinearIsometryEquiv.norm_map, QG.Scalar.Scattering.free_norm]
    refine ⟨(S.scaling L).symm (x.F.free (t-a) g), ?_, hNorm.trans_le hgN⟩
    change Graph (x.F.energy.power m) ((x.F.scaling L).symm
      (x.F.free (t-a) (factors.radial k))) _
    have hDil : x.F.scaling L = S.scaling L := by rw [hF]; rfl
    rw [hDil]
    rw [← hF] at hScaled
    exact hScaled
  have hSource : Continuous source := rareReturn_closing_lower_source_continuous radial Z P O d b₀ L t u
  have hWeight : 0 ≤ (2 : ℝ)^m*price := mul_nonneg (by positivity) hprice
  obtain ⟨z,hz,hzN⟩ := rareReturn_closing_signed_source_graph x.F.energy m t 1
    hSource hWeight (fun σ _ => by rw [one_apply_eq_self]; exact hPoint σ)
  rw [← rareReturn_closing_source_integral_signed t source, one_apply_eq_self] at hz
  refine ⟨z,hz,hzN.trans_eq ?_⟩
  dsimp only [price,t]
  rw [abs_mul, abs_of_pos hL₀]
  have hScale : L*L^(-3+ε) = L^(-2+ε) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀,show (1 : ℝ)+(-3+ε) = -2+ε by ring]
  rw [show L*|T|/c.hbar*((2 : ℝ)^m*(K₀*L^(-3+ε)*R^(m+3)*‖w‖)) =
    2^m*K₀*(|T|/c.hbar)*(L*L^(-3+ε))*R^(m+3)*‖w‖ by ring, hScale]


private theorem outgoing_lower_radial_source_of_fixes
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (radial : RadialProduct.Data pack collision factors) (Z P O : Unitary x.H x.H)
    {d dMax b₀ : ℝ} (hd : d ≤ dMax)
    (hPrefix : ∀ v, boundedEnergy x dMax v → P v = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v)
    (u : x.H.E) (L t s : ℝ) :
    closingLowerRadialSource radial Z P O d b₀ L t u s =
      let E := x.F.energy
      let v := E.P (Iic b₀) (Z (E.P (Iic d) (x.F.free s u)))
      let G := coarseFreeEnergy x (c.mass*radial.M.B/32)
      let Y := radial.low.apply
      (x.F.scaling L).symm (x.F.free (t-s) (factors.radial (Y.symm (G (Y v)) - G v))) := by
  have hCut (w : x.H.E) : boundedEnergy x d (x.F.energy.P (Iic d) w) :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb x.F.energy le_rfl).1 w
  have hO (w : x.H.E) : x.F.energy.P (Iic b₀) (O w) = x.F.energy.P (Iic b₀) w := by
    rw [hF]
    apply closing_lower_cap_erases S c.hbar O b₀
    intro v hv
    apply hOuter
    change x.F.energy.P (Iic b₀) v = v
    rwa [hF]
  simp only [closingLowerRadialSource, closingLowerRadialDefect]
  rw [hPrefix _ (boundedEnergy_mono hd (hCut _)), hO]

private theorem outgoing_lower_price_exponents (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧
      (m : ℝ)+3-ε ≤ (1-η)*(1-η)*((m : ℝ)+3-η) := by
  let a : ℝ := (m : ℝ)+3
  have ha : 3 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg m)
  let η := min (1/4 : ℝ) (ε/(4*a))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη₄ : η ≤ 1/4 := min_le_left _ _
  have hPaid : η*(4*a) ≤ ε :=
    (le_div_iff₀ (by linarith : 0 < 4*a)).mp (min_le_right _ _)
  have hFactor : 2*a+1 ≤ 4*a := by linarith
  have hFirst : a-ε ≤ a-(2*a+1)*η := by
    have h := (mul_le_mul_of_nonneg_right hFactor hη.le).trans
      (by simpa only [mul_comm (4*a) η] using hPaid)
    linarith
  refine ⟨η, hη, by linarith, hFirst.trans ?_⟩
  change a-(2*a+1)*η ≤ (1-η)*(1-η)*(a-η)
  calc
    _ ≤ a-(2*a+1)*η + η^2*(a+2-η) :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by linarith))
    _ = _ := by ring

private theorem outgoing_low_radial_price_of_applied_gain {N : ℕ}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (radial : RadialProduct.Data pack collision factors)
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (windows : SplittingWindows N c) (hStart : 25 ≤ windows.d)
    (Z P O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    (A : Shear c) {f : Amp} (hf : Annular f) (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hGain : ∀ {η : ℝ}, 0 < η → η < 1 → AppliedLowerGain radial S η m (m+3)) :
    ∃ η > (0 : ℝ), η < 1/2 ∧ ∀ {d dMax b₀ : ℝ}, d ≤ dMax → b₀ < c.mass*radial.M.B →
      (∀ v, boundedEnergy x dMax v → P v = v) →
      (∀ v, boundedEnergy x b₀ v → O v = v) →
      ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
        ∀ b T : ℝ, ∀ w : x.H.E, x.F.energy.P (Iic (R*L^η)) w = w →
          let u := rareReturnOutgoingFirstKickFrame A S f L b w
          let t := L*T
          let v (σ : ℝ) := x.F.energy.P (Iic b₀) (Z (x.F.free (t*σ) (x.F.energy.P (Iic d) u)))
          let G := coarseFreeEnergy x (c.mass*radial.M.B/32)
          let Y := radial.low.apply
          let source (σ : ℝ) := (x.F.scaling L).symm (x.F.free (t-t*σ)
            (factors.radial (Y.symm (G (Y (v σ))) - G (v σ))))
          x.F.energy.graphBound m
            (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ))
            (K * (|T|/c.hbar) * L^(-2+ε)*R^(m+3)*‖w‖) := by
  obtain ⟨η,hη,hη₁,hExp⟩ := outgoing_lower_price_exponents m hε
  refine ⟨η,hη,hη₁,?_⟩
  intro d dMax b₀ hd hb₀ hPrefix hOuter
  have hη' : η < 1 := hη₁.trans (by norm_num)
  obtain ⟨K,hK,hPrice⟩ := rareReturn_outgoing_low_radial_signed_price C ramp windows hStart
    S hF Z P O hZ radial hd hb₀ hη hη₁ hη hη' hη hη' m hExp hPrefix hOuter (hGain hη hη') A hf
  refine ⟨K,hK,?_⟩
  filter_upwards [hPrice] with L hPrice
  intro R hR hRup b T w hw u t v G Y source
  have hSource : ∀ σ, closingLowerRadialSource radial Z P O d b₀ L t u (t*σ) = source σ := by
    intro σ
    rw [outgoing_lower_radial_source_of_fixes S hF radial Z P O
      hd hPrefix hOuter]
    simp only [opening_cut_free_commutes (x := x) d (t*σ) u]
    rfl
  have hPrice' := hPrice R hR hRup b T w hw
  change x.F.energy.graphBound m
    (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • closingLowerRadialSource radial Z P O d b₀ L t u (t*σ))) _ at hPrice'
  simpa only [hSource] using hPrice'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- The selected radial product supplies the lower signed source price
at each fixed ordinary graph order, after choosing a positive input-cap
allowance for the requested scale loss. -/
theorem rareReturn_outgoing_registered_low_radial_price {N : ℕ}
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c)) (hRadial : F.radial = factor selection.core rb)
    {axes : WeightedAxes} {orders : ℕ → ℕ} (plan : CutPlan F.finalLaws axes orders)
    (o : OperatingData completedHilbert)
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (windows : SplittingWindows N c) (hStart : 25 ≤ windows.d)
    (Z O : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation C ramp ρ completedSectors Z)
    (A : Shear c) {f : Amp} (hf : Annular f) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors : Factors x := QG.Scalar.Integration.registeredFactors F plan ops
    let radial := rareReturnRegisteredRadial selection rb F hRadial plan o
    let P : Unitary x.H x.H := ((((factors.emission.trans factors.occupied).trans
      factors.clockRotation.symm).trans factors.binding).trans factors.placement)
    let Z₀ : Unitary x.H x.H := Z
    let O₀ : Unitary x.H x.H := O
    ∃ η > (0 : ℝ), η < 1/2 ∧ ∀ {d dMax b₀ : ℝ}, d ≤ dMax → b₀ < c.mass*radial.M.B →
      (∀ v, boundedEnergy x dMax v → P v = v) →
      (∀ v, boundedEnergy x b₀ v → O₀ v = v) →
      ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
        ∀ b T : ℝ, ∀ w : x.H.E, x.F.energy.P (Iic (R*L^η)) w = w →
          let u := rareReturnOutgoingFirstKickFrame A completedSectors f L b w
          let t := L*T
          let v (σ : ℝ) := x.F.energy.P (Iic b₀) (Z₀ (x.F.free (t*σ) (x.F.energy.P (Iic d) u)))
          let G := coarseFreeEnergy x (c.mass*radial.M.B/32)
          let Y := radial.low.apply
          let source (σ : ℝ) := (x.F.scaling L).symm (x.F.free (t-t*σ)
            (factors.radial (Y.symm (G (Y (v σ))) - G (v σ))))
          x.F.energy.graphBound m
            (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ))
            (K * (|T|/c.hbar) * L^(-2+ε)*R^(m+3)*‖w‖) := by
  intro ops x factors radial P Z₀ O₀
  have hGain (η : ℝ) (hη : 0 < η) (hη' : η < 1) :
      AppliedLowerGain radial completedSectors η m (m+3) :=
    (rareReturn_registered_radial_lowerGain selection rb F hRadial plan o).2.2 hη hη' m (m+3)
  exact outgoing_low_radial_price_of_applied_gain (x := x) (factors := factors)
    completedSectors rfl radial C ramp windows hStart Z₀ P O₀ hZ A hf m hε (fun hη hη' => hGain _ hη hη')

end QG.Scalar.Dynamics.Radiation
