import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInstalledSplit
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingCappedFrameGraph

/-! The signed installed generator on the arbitrary-incident first-kick orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral

open private closing_splitting_graphs
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullOuter
open private closing_clock_free_graph_orbit closing_clock_carry_continuous closing_clock_free_continuous
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
open private closing_energy_column
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private opening_cut_free_commutes
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingOpeningWait
open private positivePower_of_upper_support
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

variable {c : Constants} {x : Realized c} {factors : Factors x}

/-- On the signed orbit of an arbitrary capped first kick, the
dressed low radial gain and rapid strict output leakage leave only
the applied high-incident generator defect and the signed primitive
for the exact regular trial. -/
theorem rareReturn_outgoing_signed_generator_from_high {N : ℕ}
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hw : 25 ≤ windows.d)
    (hcap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z O : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) (hReg : factors.regular = Z.trans O)
    (hA : Assigned x factors) (hO : GraphControl x.F.energy O)
    (hRadial : GraphControl x.F.energy factors.radial)
    {pack : Packets x} {collision : CollisionData} (radial : RadialProduct.Data pack collision factors)
    {b₀ dMax : ℝ} (hb₀ : 0 < b₀) (hMax : 0 < dMax) (hEdge : b₀ < c.mass*radial.M.B)
    (hPrefix : ∀ v, boundedEnergy x dMax v →
      factors.placement (factors.binding (factors.clockRotation.symm
        (factors.occupied (factors.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v)
    (A : Shear c) {f : Amp} (hf : Annular f)
    {η κ loss ε₀ ε K : ℝ} (hη : 0 < η) (hη₁ : η < 1/2)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (hExponent : 3-ε₀ ≤ (1-η)*(1-κ)*(3-loss)) (hε : 0 < ε) (hSlack : ε₀ < ε)
    (hK : 0 ≤ K)
    (hGain : ∀ {v y : x.H.E}, x.F.energy.P (Iio (c.mass*radial.M.B)) v = v →
      Graph (((markedEnergyOccupation c.hbar).spectral S).mult
        (fun q => ((q.1^(3-loss)/(1+q.2)^(3 : ℕ) : ℝ) : ℂ))) v y →
      let T := coarseFreeEnergy x (c.mass*radial.M.B/32)
      ‖radial.low.apply.symm (T (radial.low.apply v)) - T v‖ ≤ K*‖y‖) :
    ∃ d > (0 : ℝ), d < b₀ ∧ d ≤ dMax ∧
      ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
        ∀ b T : ℝ, ∀ w : x.H.E, x.F.energy.P (Iic (R*L^η)) w = w →
          let E := x.F.energy
          let U := x.J.trans x.energyMap
          let D := (x.F.scaling L).symm
          let t := L*T
          let u := rareReturnOutgoingFirstKickFrame A S f L b w
          let price := L^(-3+ε)*R^3*‖w‖
          ∃ y, Graph E.operator u y ∧ ∃ yZ : ℝ → x.H.E,
            Continuous yZ ∧
            (∀ σ, Graph E.operator (Z (E.P (Iic d) (x.F.free (t*σ) u))) (yZ σ)) ∧
            let trial (σ : ℝ) := x.energyMap.symm (factors.radial
              (O (yZ σ-Z (E.P (Iic d) (x.F.free (t*σ) y)))))
            let source (σ : ℝ) := D (x.F.free (t-t*σ) (x.energyMap (trial σ)))
            Continuous source ∧
            ((∀ σ ∈ Icc (0 : ℝ) 1, ∃ eI,
              Graph E.operator (U (E.P (Ioi d) (x.F.free (t*σ) u)))
                (U (E.P (Ioi d) (x.F.free (t*σ) y)) + eI) ∧ ‖eI‖ ≤ price/3) →
              ∀ σ ∈ Icc (0 : ℝ) 1, ∃ e,
                Graph x.D.energy.operator (x.J (x.F.free (t*σ) u))
                  (x.J (x.F.free (t*σ) y) + trial σ + e) ∧ ‖e‖ ≤ price) := by
  let E := x.F.energy
  let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
    factors.binding).trans factors.placement)
  obtain ⟨d, hd, hdb, hdMax, hLeak⟩ :=
    rareReturn_outgoing_dressed_low_incident_leakage C ramp hρ hρ₀ hρ₁ windows hw hcap
      S hF Z P O hZ hO hb₀ hMax hPrefix hOuter A hf hη hη₁
  have hEdge₀ := hb₀.trans hEdge
  obtain ⟨hZGraph, _⟩ := closing_splitting_graphs C ramp hρ hρ₀ hρ₁ windows hw hcap S hF Z hZ
  obtain ⟨n, B, hB, hJoin⟩ := rareReturn_outgoing_installed_graph_split radial hA Z O hReg
    hZGraph hO hRadial hd.le hEdge₀ hEdge
    (fun v hv => hPrefix v (boundedEnergy_mono hdMax hv)) hOuter
  obtain ⟨K₁, hK₁, hLeak⟩ := hLeak (Nat.cast_nonneg n) 4
  obtain ⟨m, hOrbit⟩ := closing_clock_free_graph_orbit Z hZGraph
  have hLower := rareReturn_outgoing_dressed_lower_gain C ramp windows hw S hF radial hEdge₀ Z O hZ
    hdMax hEdge hη hη₁ hκ hκ₁ hLoss hLoss₁ hExponent hK hPrefix hOuter hGain A hf
  let K₀ := K*c.hbar^(κ*(3-loss))
  refine ⟨d, hd, hdb, hdMax, ?_⟩
  filter_upwards [hLower, hLeak, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hSlack)).eventually_ge_atTop (3*K₀),
    eventually_ge_atTop (3*B*K₁)] with L hLower hLeak hL hLarge₀ hLarge₁
  intro R hR hRup b T w hw E' U D t u price
  have hL₀ := zero_lt_one.trans_le hL
  have hCap : 0 ≤ R*L^η := by positivity
  obtain ⟨z, hz⟩ := rareReturn_outgoing_capped_frame_graph A S hF hf hL₀ hCap b 1 hw
  obtain ⟨y, hy, _⟩ := closing_energy_column (freeOrbit x.F c.quantum).positive
    (p := 0) le_rfl (by simpa only [Nat.cast_one, zero_add] using hz)
  let Q := E.P (Iic d)
  obtain ⟨z₀, hz₀, _⟩ := positivePower_of_upper_support E
    (freeOrbit x.F c.quantum).positive (Nat.cast_nonneg m) hd.le (v := Q u) (by
      change ∀ᵐ e ∂E.law (E.P (Iic d) u), e ∈ Iic d
      rw [projLaw E measurableSet_Iic]
      exact ae_restrict_mem measurableSet_Iic)
  obtain ⟨yZ, hyZCont, hyZ⟩ := hOrbit t hz₀
  have hyZ' (σ : ℝ) : Graph E.operator (Z (Q (x.F.free (t*σ) u))) (yZ σ) := by
    rw [opening_cut_free_commutes]
    exact hyZ σ
  let trial (σ : ℝ) := x.energyMap.symm (factors.radial
    (O (yZ σ - Z (Q (x.F.free (t*σ) y)))))
  have hTrial : Continuous trial := by
    have hFly := (closing_clock_free_continuous y).comp
      (show Continuous (fun σ : ℝ => t*σ) by fun_prop)
    exact x.energyMap.symm.continuous.comp
      (factors.radial.continuous.comp (O.continuous.comp
        (hyZCont.sub (Z.continuous.comp (Q.continuous.comp hFly)))))
  refine ⟨y, hy, yZ, hyZCont, hyZ', closing_clock_carry_continuous L t hTrial, ?_⟩
  intro hHigh σ hσ
  have hyF : Graph E.operator (x.F.free (t*σ) u) (x.F.free (t*σ) y) :=
    boundedPreserves freqMeas (forwardBB c.hbar (t*σ)) hy
  obtain ⟨eI, heI, heIN⟩ := hHigh σ hσ
  obtain ⟨wO, hwO, hwON⟩ := (hLeak R hR hRup b (t*σ) w hw).1
  obtain ⟨_, hRad, hkN⟩ := hLower R hR hRup b (t*σ) w hw
  have hFixDate : P (Q (x.F.free (t*σ) u)) = Q (x.F.free (t*σ) u) := by
    apply hPrefix _ (boundedEnergy_mono hdMax ?_)
    exact DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (le_refl (a := d))).1 _
  dsimp only [P, Q, E, u] at hFixDate
  rw [hFixDate] at hRad hkN
  obtain ⟨zZ, e, hzZ, he, heN⟩ := hJoin hyF heI hwO hRad
  rw [graphUnique hzZ (hyZ' σ)] at he
  refine ⟨e, he, heN.trans ?_⟩
  have hRadPrice : K₀*L^(-3+ε₀)*R^3*‖w‖ ≤ price/3 := by
    have he₀ : L^(ε-ε₀)*L^(-3+ε₀) = L^(-3+ε) := by
      rw [← Real.rpow_add hL₀]
      congr 1
      ring
    have he₁ := mul_le_mul_of_nonneg_right hLarge₀ (Real.rpow_nonneg hL₀.le (-3+ε₀))
    rw [he₀] at he₁
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he₁ (by positivity)) (norm_nonneg _))
  have hOutPrice : B*(K₁/L^4*‖w‖) ≤ price/3 := by
    have hPower : L^(-(3 : ℝ)) ≤ L^(-3+ε) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    calc
      _ = ((3*B*K₁)/L^4)*‖w‖ := by ring
      _ ≤ (L/L^4)*‖w‖ := by gcongr
      _ = L^(-(3 : ℝ))*‖w‖ := by
        have hThree : L^(3 : ℝ) = L^(3 : ℕ) := by
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast L 3
        rw [Real.rpow_neg hL₀.le, hThree, show L^4 = L*L^3 by ring]
        field_simp
      _ ≤ _ := by
        have hR₃ : 1 ≤ R^3 := one_le_pow₀ hR
        dsimp only [price]
        exact mul_le_mul_of_nonneg_right
          (hPower.trans (le_mul_of_one_le_right (Real.rpow_nonneg hL₀.le _) hR₃)) (norm_nonneg _)
  change _ ≤ K₀*L^(-3+ε₀)*R^3*‖w‖ at hkN
  have hRemainder := add_le_add (add_le_add (hkN.trans hRadPrice) heIN)
    ((mul_le_mul_of_nonneg_left hwON hB.le).trans hOutPrice)
  exact hRemainder.trans_eq (by ring)

end QG.Scalar.Fields
