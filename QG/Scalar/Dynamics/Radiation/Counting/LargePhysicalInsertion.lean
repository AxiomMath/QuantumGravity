import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalGradient
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointLower
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointSpatial

/-! Time-coordinate graph prices after the fitted particle identification. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c}

private theorem insertion_power_graph_add {H : Hilbert} (E : Spectrum H) (m : ℕ)
    {f d zf zd : H.E} (hf : Graph (E.power m) f zf) (hd : Graph (E.power m) d zd) :
    Graph (E.power m) (f+d) (zf+zd) :=
  graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hf) (graphMem.mp hd))

/-- The free gradient gives the same normalized time label as the
one-particle energy multiplier on the normalized displacement. -/
theorem fittedTimeInsertion_free_gradient_label (c : Constants) (b : ℝ) (y : Amp) :
    weightAmp (fun k => at4 (quantum c k) 0) (toAmp c ((b ^ 2)⁻¹ • y)) =
      (b ^ 2)⁻¹ • toEnergy c y := by
  funext k
  let ω := c.hbar * ‖k‖
  change ω • ((Real.sqrt ω)⁻¹ • ((b ^ 2)⁻¹ • y k)) = (b ^ 2)⁻¹ • (Real.sqrt ω • y k)
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  have hω : 0 ≤ ω := mul_nonneg c.quantum.le (norm_nonneg _)
  have hMul : ω * (Real.sqrt ω)⁻¹ = Real.sqrt ω := by
    by_cases h : Real.sqrt ω = 0
    · rw [h, inv_zero, mul_zero]
    · calc
        _ = (Real.sqrt ω)^2 * (Real.sqrt ω)⁻¹ := congrArg (· * (Real.sqrt ω)⁻¹) (Real.sq_sqrt hω).symm
        _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ h, mul_one]
  rw [hMul, mul_comm]

/-- Lower expansion at a free fitted endpoint. This applies also when
the amplitude lies in the upper count range and the endpoint is free.
The input comparison is the raw particle H_p−E graph on this column. -/
theorem fittedTimeInsertion_lower_installed_price
    (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (m : ℕ) :
    ∃ B > (0 : ℝ), ∀ {L b : ℝ}, 0 < L → b ≠ 0 → ∀ (y : Amp),
      Amplitude y → SmoothEnergy ((b ^ 2)⁻¹ • y) →
      let g := toAmp c ((b ^ 2)⁻¹ • y)
      let p := fun k => at4 (quantum c k) 0
      let s := L * b ^ 2
      let C : Four := L • ((normAmp y)^2, flux y)
      let U := (S.displacement (s • g)).trans (S.scaling L)
      let I := F.radial
      let J := (U.trans I).trans x.energyMap.symm
      let E := (S.fock c.hbar).energy
      Amplitude g → Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g) →
      Amplitude (weightAmp p g) → Amplitude (weightAmp p (weightAmp (labelWeight 1) g)) →
      Amplitude (weightAmp (labelWeight (m+1)) (weightAmp p g)) →
      ∀ (A : OneDateLadder S (weightAmp p g)) {v z : x.H.E} {raw : ℝ},
        Graph (E.power ((m+1 : ℕ) : ℝ)) v z →
        (∀ {e : x.H.E}, Graph x.F.energy.operator (U v) (U e) → ∃ err,
          Graph x.F.energy.operator (I (U v)) (I (U (e + err))) ∧ E.graphBound m err raw) →
        let T (q : Four) := (b ^ 2)⁻¹ • (q - C)
        let K := B * normAmp (weightAmp (labelWeight (m+1)) (weightAmp p g))
        let D := s⁻¹ * ‖z‖ + (b ^ 2)⁻¹ * raw
        ∃ a f za zf zd : x.H.E,
          Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) 0).operator
            (J v) (J a) ∧ Graph A.Y.operator v f ∧
          Graph (E.power m) a za ∧ ‖za‖ ≤ K * ‖z‖ + D ∧
          Graph (E.power m) f zf ∧ ‖zf‖ ≤ K * ‖z‖ ∧
          Graph (E.power m) (a-f) zd ∧ ‖zd‖ ≤ D := by
  obtain ⟨B,hB,hField⟩ := free_vertical_graph_price S c.quantum m
  refine ⟨B,hB,?_⟩
  intro L b hL hb y hy hu g p s C U I J E hg hgω hgq hgq₁ hgW A v z raw hz hCompare T K D
  have hs : 0 < s := mul_pos hL (sq_pos_of_ne_zero hb)
  have hOrder : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  obtain ⟨z₁,hz₁,_⟩ := powerMono (S.energyScale c.quantum).nonnegative hOrder hz
  obtain ⟨f,zf,hf,hzf,hzfN⟩ := hField hgq hgW A hz
  obtain ⟨q,zq,hq,hzq,hzqN⟩ := free_coordinate_graph_price S c.quantum m 0 hz
  obtain ⟨err,⟨ze,hze,hzeN⟩,ha⟩ := fittedEndpoint_lower_time_installed F S hF hL hb y hy hu
    m raw hg hgω hgq hgq₁ A hz₁ hf hq (fun h => hCompare h)
  let d := (↑s⁻¹ : ℂ) • q + err
  let zd := (↑s⁻¹ : ℂ) • zq + ze
  have hScaled : Graph (E.power m) ((↑s⁻¹ : ℂ) • q) ((↑s⁻¹ : ℂ) • zq) :=
    graphMem.mpr ((E.power m).graph.smul_mem _ (graphMem.mp hzq))
  have hD : Graph (E.power m) d zd := insertion_power_graph_add E m hScaled hze
  have hDN : ‖zd‖ ≤ D := by
    calc
      _ ≤ s⁻¹ * ‖zq‖ + ‖ze‖ := by
        simpa only [zd, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
          using norm_add_le ((↑s⁻¹ : ℂ) • zq) ze
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hzqN (inv_nonneg.mpr hs.le)) hzeN
  refine ⟨f+d,f,zf+zd,zf,zd,?_,hf,insertion_power_graph_add E m hzf hD,?_,hzf,hzfN,?_,hDN⟩
  · simpa only [d, add_assoc] using ha
  · exact (norm_add_le ..).trans (add_le_add hzfN hDN)
  · rwa [add_sub_cancel_left]

/-- Upper expansion through the first vertical field. The physical
particle input is the raw graph with scalar L F_L(y), first field at
the unscaled gradient label, and the graph remainder on this column. -/
theorem fittedTimeInsertion_upper_installed_price
    (F : Factors x) (S : Sectors x.H) (m : ℕ) :
    ∃ B > (0 : ℝ), ∀ {L b : ℝ}, b ≠ 0 → ∀ (y grad : Amp) (fitted : ℝ),
      let g := toAmp c ((b ^ 2)⁻¹ • y)
      let label := (b ^ 2)⁻¹ • toEnergy c grad
      let s := L * b ^ 2
      let C : Four := L • (fitted, flux y)
      let U := (S.displacement (s • g)).trans (S.scaling L)
      let I := F.radial
      let J := (U.trans I).trans x.energyMap.symm
      let E := (S.fock c.hbar).energy
      X (m+2) ((b ^ 2)⁻¹ • grad) →
      ∀ (A : OneDateLadder S label) (Araw : OneDateLadder S (toEnergy c grad)) {v z : x.H.E} {raw : ℝ},
        Graph (E.power ((m+1 : ℕ) : ℝ)) v z →
        (∀ {q : x.H.E}, Graph Araw.Y.operator v q → ∃ err,
          Graph x.F.energy.operator (I (U v)) (I (U (C.1 • v + q + err))) ∧ E.graphBound m err raw) →
        let T (q : Four) := (b ^ 2)⁻¹ • (q - C)
        let K := B * xNorm (m+2) ((b ^ 2)⁻¹ • grad)
        let D := (b ^ 2)⁻¹ * raw
        ∃ a f za zf zd : x.H.E,
          Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) 0).operator
            (J v) (J a) ∧ Graph A.Y.operator v f ∧
          Graph (E.power m) a za ∧ ‖za‖ ≤ K * ‖z‖ + D ∧
          Graph (E.power m) f zf ∧ ‖zf‖ ≤ K * ‖z‖ ∧
          Graph (E.power m) (a-f) zd ∧ ‖zd‖ ≤ D := by
  obtain ⟨B,hB,hField⟩ := free_vertical_gradient_graph_price S c m
  refine ⟨B,hB,?_⟩
  intro L b hb y grad fitted g label s C U I J E hGrad A Araw v z raw hz hCompare T K D
  obtain ⟨f,zf,hf,hzf,hzfN⟩ := hField b hGrad A hz
  have hScale : b ^ 2 • label = toEnergy c grad := smul_inv_smul₀ (pow_ne_zero 2 hb) _
  have hVertical : Stone Araw.Y (fun t : ℝ => S.displacement (t • (b ^ 2 • (Complex.I • label)))) := by
    simpa only [smul_comm (b ^ 2) Complex.I, hScale] using Araw.vertical
  have hFirst := ordinary_graph_real_smul S (b ^ 2) A.vertical hVertical hf
  obtain ⟨err,hEnergy,⟨ze,hze,hzeN⟩⟩ := hCompare hFirst
  have hPhys : Graph x.D.energy.operator (J v) (J (C.1 • v + b ^ 2 • f + err)) := by
    have hOperator : x.F.energy.operator = x.F.energy.mult Recognition.freq := rfl
    apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
    simpa only [hOperator, J, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] using hEnergy
  let d := (b ^ 2)⁻¹ • err
  let zd := (b ^ 2)⁻¹ • ze
  have hD : Graph (E.power m) d zd := graphMem.mpr
    ((E.power m).graph.smul_mem (↑((b ^ 2)⁻¹) : ℂ) (graphMem.mp hze))
  have hDN : ‖zd‖ ≤ D := by
    dsimp only [zd, D]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hzeN (inv_nonneg.mpr (sq_nonneg _))
  have ha := fitted_energy_coordinate_graph b C hPhys
  have hNorm : (b ^ 2)⁻¹ • (J (C.1 • v + b ^ 2 • f + err) - C.1 • J v) = J (f+d) := by
    have hCancel : (b ^ 2)⁻¹ • (C.1 • v + b ^ 2 • f + err - C.1 • v) = f+d := by
      rw [show C.1 • v + b ^ 2 • f + err - C.1 • v = b ^ 2 • f + err by abel,
        smul_add, inv_smul_smul₀ (pow_ne_zero 2 hb)]
    simpa only [← Complex.coe_smul, map_add, map_sub, map_smul] using congrArg J hCancel
  rw [hNorm] at ha
  refine ⟨f+d,f,zf+zd,zf,zd,ha,hf,insertion_power_graph_add E m hzf hD,?_,hzf,hzfN,?_,hDN⟩
  · exact (norm_add_le ..).trans (add_le_add hzfN hDN)
  · rwa [add_sub_cancel_left]

end QG.Scalar.Dynamics.Radiation
