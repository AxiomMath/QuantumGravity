import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerCompensatedCarry
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalStrengthIntegral

/-! The signed integral of the compensated lower radial source. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open private closing_clock_free_continuous from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
open private response_uniform_cuts_graph from QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison
open private strength_cut_norm_le from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalStrengthIntegral

variable {c : Constants} {x : Realized c}
variable {pack : Packets x} {A : CollisionData} {factors : Factors x}

/-- Reparameterize the installed normalized primitive by the original
signed time, including its zero-duration case. -/
theorem rareReturn_closing_source_integral_signed (t : ℝ) (source : ℝ → x.H.E) :
    (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source (t*σ))) =
      ∫ s in (0 : ℝ)..t, (-1/c.hbar) • (Complex.I • source s) := by
  let F (s : ℝ) := (-1/c.hbar) • (Complex.I • source s)
  have hEq (σ : ℝ) : (-t/c.hbar) • (Complex.I • source (t*σ)) = t • F (t*σ) := by
    dsimp only [F]
    rw [smul_smul, show -t/c.hbar = t*(-1/c.hbar) by ring]
  simp_rw [hEq]
  rw [intervalIntegral.integral_smul]
  simpa only [mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) F t

/-- Integrate a continuous lower source in the maximal carried graph
using its uniform pointwise graph bound. Only bounded cut operators
need to commute with the vector integral. -/
theorem rareReturn_closing_signed_source_graph (E : Spectrum x.H) (p t : ℝ)
    (Q : Op x.H) {source : ℝ → x.H.E} (hSource : Continuous source)
    {K : ℝ} (hK : 0 ≤ K)
    (hPoint : ∀ σ ∈ Icc (0 : ℝ) 1, E.graphBound p (Q (source (t*σ))) K) :
    E.graphBound p (Q (∫ s in (0 : ℝ)..t, (-1/c.hbar) • (Complex.I • source s)))
      (|t|/c.hbar*K) := by
  rw [← rareReturn_closing_source_integral_signed t source]
  have hPrice : 0 ≤ |t|/c.hbar*K := mul_nonneg (div_nonneg (abs_nonneg _) c.quantum.le) hK
  apply response_uniform_cuts_graph E (powerMeas p) _ hPrice
  intro n
  let B := E.bounded (cut (powerSymbol p) n)
  let F (σ : ℝ) := (-t/c.hbar) • (Complex.I • source (t*σ))
  have hF : Continuous F := ((hSource.comp (continuous_const.mul continuous_id)).const_smul
    Complex.I).const_smul _
  change ‖(B.comp Q) (∫ σ in (0 : ℝ)..1, F σ)‖ ≤ |t|/c.hbar*K
  rw [← (B.comp Q).intervalIntegral_comp_comm (hF.intervalIntegrable 0 1)]
  have hNorm (σ : ℝ) (hσ : σ ∈ Ι (0 : ℝ) 1) : ‖(B.comp Q) (F σ)‖ ≤ |t|/c.hbar*K := by
    rw [uIoc_of_le zero_le_one] at hσ
    obtain ⟨z,hz,hzN⟩ := hPoint σ (Ioc_subset_Icc_self hσ)
    dsimp only [F, ContinuousLinearMap.comp_apply]
    rw [map_real_smul Q Q.continuous, map_real_smul B B.continuous,
      map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos c.quantum, norm_smul, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left ((strength_cut_norm_le (k := n) hz).trans hzN)
      (div_nonneg (abs_nonneg _) c.quantum.le)
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hNorm

/-- The exact lower radial defect on the physical first-kick orbit, with
the same incident and outgoing energy caps as the pointwise budget. -/
def closingLowerRadialDefect (R : RadialProduct.Data pack A factors)
    (Z P O : Unitary x.H x.H) (d b₀ : ℝ) (u : x.H.E) (s : ℝ) : x.H.E :=
  let E := x.F.energy
  let v := E.P (Iic b₀) (O (Z (P (E.P (Iic d) (x.F.free s u)))))
  let T := coarseFreeEnergy x (c.mass*R.M.B/32)
  let Y := R.low.apply
  Y.symm (T (Y v)) - T v

/-- The lower radial source in the installed comparison after the remaining
signed free wait and inverse dilation, before the inverse closing map. -/
def closingLowerRadialSource (R : RadialProduct.Data pack A factors)
    (Z P O : Unitary x.H x.H) (d b₀ L t : ℝ) (u : x.H.E) (s : ℝ) : x.H.E :=
  (x.F.scaling L).symm (x.F.free (t-s) (factors.radial (closingLowerRadialDefect R Z P O d b₀ u s)))

theorem rareReturn_closing_lower_source_continuous (R : RadialProduct.Data pack A factors)
    (Z P O : Unitary x.H x.H) (d b₀ L t : ℝ) (u : x.H.E) :
    Continuous (closingLowerRadialSource R Z P O d b₀ L t u) := by
  let E := x.F.energy
  let v (s : ℝ) := E.P (Iic b₀) (O (Z (P (E.P (Iic d) (x.F.free s u)))))
  let T := coarseFreeEnergy x (c.mass*R.M.B/32)
  let Y := R.low.apply
  have hv : Continuous v := (E.P (Iic b₀)).continuous.comp
    (O.continuous.comp (Z.continuous.comp (P.continuous.comp
      ((E.P (Iic d)).continuous.comp (closing_clock_free_continuous u)))))
  have hk : Continuous (closingLowerRadialDefect R Z P O d b₀ u) :=
    (Y.symm.continuous.comp (T.continuous.comp (Y.continuous.comp hv))).sub (T.continuous.comp hv)
  apply (x.F.scaling L).symm.continuous.comp
  simp_rw [← translations_time x.F]
  apply Recognition.continuousAction
  · intro w
    simp_rw [translations_time x.F]
    exact (closing_clock_free_continuous w).comp (continuous_const.sub continuous_id)
  · exact factors.radial.continuous.comp hk

/-- The actual lower contribution to the installed closing primitive.
Its carried norm has the pointwise loss exponent and the one power of
length coming from the original signed interval. -/
theorem rareReturn_closing_compensated_lower_signed_integral {N : ℕ}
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
        ∀ (b T : ℝ), L*b^2 ≤ 1 →
          let t := L*T
          let u := shear.W S B₀ ((b : ℂ) • g) S.vac
          let source := closingLowerRadialSource R Z P O d b₀ L t u
          let prim := ∫ s in (0 : ℝ)..t, (-1/c.hbar) • (Complex.I • source s)
          let D := (x.F.scaling L).symm
          let U := x.J.trans x.energyMap
          let q := freeFlight t g
          let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (-((b : ℂ) • q)))).trans D)
          (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source (t*σ))) = prim ∧
          x.F.energy.graphBound m (Q prim)
            (G L*(|T|/c.hbar)*L^(-2+loss+η*((j : ℝ)+3))) := by
  obtain ⟨G,hG,hG₀,hPoint⟩ := rareReturn_closing_compensated_lower_budget
    C ramp hρ hρ₀ hρ₁ windows hd hcap R hB S hF Z P O hZ shear hδ hM hJ hη hη₁ hLoss hLoss₁
    hd₀ hdMax hb₀ hEdge hPrefix hOuter hℓ hK hK₁ hK₂ hInv hForward hGain
  refine ⟨G,hG,hG₀,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hPoint] with L hL hPoint
  intro B₀ f hf hBand hfN g opening hOpen b T hb t u source prim D U q Q
  refine ⟨rareReturn_closing_source_integral_signed t source, ?_⟩
  let r := -3+loss+η*((j : ℝ)+3)
  have hL₀ := zero_lt_one.trans_le hL
  have hSource : Continuous source := rareReturn_closing_lower_source_continuous R Z P O d b₀ L t u
  have hPrice : 0 ≤ G L*L^r := mul_nonneg (hG₀ L) (Real.rpow_nonneg hL₀.le _)
  obtain ⟨z,hz,hzN⟩ := rareReturn_closing_signed_source_graph x.F.energy m t Q
    hSource hPrice (fun σ _ => (hPoint B₀ hf hBand hfN hOpen b T σ hb).2.2)
  refine ⟨z,hz,hzN.trans_eq ?_⟩
  have hAbs : |t| = L*|T| := by dsimp only [t]; rw [abs_mul, abs_of_pos hL₀]
  have hPower : L*L^r = L^(1+r) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀]
  calc
    _ = G L*(|T|/c.hbar)*(L*L^r) := by rw [hAbs]; ring
    _ = _ := by rw [hPower, show 1+r = -2+loss+η*((j : ℝ)+3) by dsimp [r]; ring]

/-- Insert the lower source into the installed generator comparison. The
other trial enters in the original representation, and the lower primitive
is the signed physical integral from zero to the final time. -/
theorem rareReturn_closing_wait_installed_with_lower
    (R : RadialProduct.Data pack A factors) (Z P O : Unitary x.H x.H) (d b₀ L t p : ℝ)
    {u u' : x.H.E} (hu : Graph x.F.energy.operator u u')
    (Q : Op x.H) {K : ℝ} (hK : 0 ≤ K) (other : ℝ → x.H.E) :
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let carry (σ : ℝ) (v : x.H.E) := D (x.F.free (t-t*σ) (x.energyMap v))
    let source (σ : ℝ) := carry σ (other σ)
    let lower := closingLowerRadialSource R Z P O d b₀ L t u
    let trial (σ : ℝ) := other σ + x.energyMap.symm
      (factors.radial (closingLowerRadialDefect R Z P O d b₀ u (t*σ)))
    Continuous source →
    (∀ σ ∈ Icc (0 : ℝ) 1, ∃ e,
      Graph x.D.energy.operator (x.J (x.F.free (t*σ) u))
        (x.J (x.F.free (t*σ) u') + trial σ + e) ∧
      x.F.energy.graphBound p (Q (carry σ e)) K) →
    x.F.energy.graphBound p
      (Q (D (x.F.free t (U u) - U (x.F.free t u)) -
        ((∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ)) +
         ∫ s in (0 : ℝ)..t, (-1/c.hbar) • (Complex.I • lower s))))
      (|t|/c.hbar*K) := by
  intro U D carry source lower trial hSource hLocal
  have hLower : Continuous (fun σ => lower (t*σ)) :=
    (rareReturn_closing_lower_source_continuous R Z P O d b₀ L t u).comp
      (continuous_const.mul continuous_id)
  have hSum (σ : ℝ) : carry σ (trial σ) = source σ + lower (t*σ) := by
    simp only [carry, trial, source, lower, closingLowerRadialSource, D, map_add,
      LinearIsometryEquiv.apply_symm_apply]
  have hTrial : Continuous fun σ => carry σ (trial σ) := by
    simp_rw [hSum]
    exact hSource.add hLower
  have hIntegral :
      (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • carry σ (trial σ))) =
        (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ)) +
          ∫ s in (0 : ℝ)..t, (-1/c.hbar) • (Complex.I • lower s) := by
    simp_rw [hSum, smul_add]
    have hOtherInt : IntervalIntegrable (fun σ => (-t/c.hbar) • (Complex.I • source σ)) volume 0 1 :=
      ((hSource.const_smul Complex.I).const_smul (-t/c.hbar)).intervalIntegrable 0 1
    have hLowerInt : IntervalIntegrable (fun σ => (-t/c.hbar) • (Complex.I • lower (t*σ))) volume 0 1 :=
      ((hLower.const_smul Complex.I).const_smul (-t/c.hbar)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hOtherInt hLowerInt, rareReturn_closing_source_integral_signed t lower]
  have h := rareReturn_closing_wait_installed_graph x.F.energy L t p hu Q hK trial hTrial hLocal
  change x.F.energy.graphBound p
      (Q (D (x.F.free t (U u) - U (x.F.free t u)) -
        ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • carry σ (trial σ)))) (|t|/c.hbar*K) at h
  rwa [hIntegral] at h

end QG.Scalar.Fields
