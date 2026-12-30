import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEnergy
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalSpatial
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Lower-clock time insertion after the installed radial identification. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory
open private chargeCoordinateGraph from QG.Scalar.Dynamics.Radiation.Counting.LargeChargeProducts
open private normAmp_real_smul amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

private theorem lower_energy_graph_of_coordinate {c : Constants} {x : Realized c}
    {b : ℝ} (hb : b ≠ 0) (C : Four) {v w : x.H.E}
    (h : let T (p : Four) := (b ^ 2)⁻¹ • (p - C)
      Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) 0).operator v w) :
    Graph x.D.energy.operator v (b ^ 2 • w + C.1 • v) := by
  let T (p : Four) := (b ^ 2)⁻¹ • (p - C)
  have hT : Measurable T := by dsimp [T]; fun_prop
  let f (p : Four) : ℂ := (((b ^ 2)⁻¹ * (p.1 - C.1) : ℝ) : ℂ)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hSpec : Graph (x.C.charge.mult f) v w := (chargeCoordinateGraph x.C.charge hT 0 _ _).mp h
  have hMul := graphSmul hf hSpec (↑(b ^ 2) : ℂ)
  have hAdd := graphAdd (hf.const_smul (↑(b ^ 2) : ℂ)) measurable_const hMul
    (graphConst x.C.charge v (C.1 : ℂ))
  have hSymbol : (↑(b ^ 2) : ℂ) • f + (fun _ => (C.1 : ℂ)) = fun p => (p.1 : ℂ) := by
    funext p
    change (↑(b ^ 2) : ℂ) * ↑((b ^ 2)⁻¹ * (p.1 - C.1)) + (C.1 : ℂ) = (p.1 : ℂ)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hb), one_mul, sub_add_cancel]
  rw [hSymbol, ← jointEnergy x.C] at hAdd
  exact hAdd

/-- The free fitted centre has an exact coherent time scalar. In the
installed particle coordinates, a graph error for H_p minus E becomes
the same error divided by b² in the physical time insertion. -/
theorem fittedEndpoint_lower_time_installed {c : Constants} {x : Realized c} (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {L b : ℝ} (hL : 0 < L) (hb : b ≠ 0)
    (y : Amp) (hy : Amplitude y) (hu : SmoothEnergy ((b ^ 2)⁻¹ • y))
    (m : ℕ) (raw : ℝ) :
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
    ∀ (A : OneDateLadder S (weightAmp p g)) {v z f q : x.H.E},
      Graph (E.power 1) v z → Graph A.Y.operator v f →
      Graph ((S.fock c.hbar).charge.mult fun k => (at4 k 0 : ℂ)) v q →
      (∀ {e : x.H.E}, Graph x.F.energy.operator (U v) (U e) → ∃ err,
        Graph x.F.energy.operator (I (U v)) (I (U (e + err))) ∧ E.graphBound m err raw) →
      let T (p : Four) := (b ^ 2)⁻¹ • (p - C)
      ∃ err : x.H.E, E.graphBound m err ((b ^ 2)⁻¹ * raw) ∧
        Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) 0).operator
          (J v) (J (f + ((s⁻¹ : ℝ) : ℂ) • q + err)) := by
  intro g p s C U I J E hg hgω hgq hgq₁ A v z f q hv hf hq hCompare T
  let J₀ := U.trans x.energyMap.symm
  let w := f + ((s⁻¹ : ℝ) : ℂ) • q
  have he : SmoothEnergy (toEnergy c g) := by
    intro k
    exact amplitude_of_ae_eq (hu k) ((toEnergy_toAmp c ((b ^ 2)⁻¹ • y)).symm.mono
      fun k hk => by simp only [g, xWeight, weightedAmp, hk])
  have hδ : s * (pairAmp g (weightAmp p g)).re - (b ^ 2)⁻¹ * at4 C 0 = 0 := by
    rw [freeClock_charge_center hg he, meanCharge_toAmp_endpoint c (line_valid hy _)]
    change (L * b ^ 2) * (normAmp ((b ^ 2)⁻¹ • y)) ^ 2 - (b ^ 2)⁻¹ * (L * (normAmp y) ^ 2) = 0
    rw [normAmp_real_smul _ hy, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    field_simp
    ring
  have hOrd : Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) 0).operator
      (J₀ v) (J₀ w) := by
    have h := freeClock_fitted_coordinate S hF 0 hL hb C hg hgω hgq hgq₁ A hv hf hq
    change Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) 0).operator
      (J₀ v) (J₀ (w + ((s * (pairAmp g (weightAmp p g)).re - (b ^ 2)⁻¹ * at4 C 0 : ℝ) : ℂ) • v)) at h
    simpa only [hδ, Complex.ofReal_zero, zero_smul, add_zero] using h
  let e := b ^ 2 • w + C.1 • v
  have hOperator : x.F.energy.operator = x.F.energy.mult Recognition.freq := rfl
  have hFree : Graph x.F.energy.operator (U v) (U e) := by
    have hEq : b ^ 2 • J₀ w + C.1 • J₀ v = J₀ e := by
      simp only [e, ← Complex.coe_smul, map_add, map_smul]
    have h := lower_energy_graph_of_coordinate hb C hOrd
    rw [hEq] at h
    have ht := (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mp h
    simpa only [hOperator, J₀, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply] using ht
  obtain ⟨err,hPhys,⟨d,hd,hdN⟩⟩ := hCompare hFree
  have hgPhys : Graph x.D.energy.operator (J v) (J (e + err)) := by
    apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
    simpa only [hOperator, J, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply] using hPhys
  refine ⟨(b ^ 2)⁻¹ • err, ⟨(b ^ 2)⁻¹ • d, ?_, ?_⟩, ?_⟩
  · exact graphMem.mpr ((E.power m).graph.smul_mem (↑((b ^ 2)⁻¹) : ℂ) (graphMem.mp hd))
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hdN (inv_nonneg.mpr (sq_nonneg _))
  · have h := fitted_energy_coordinate_graph b C hgPhys
    have hw : (b ^ 2)⁻¹ • (J (e + err) - C.1 • J v) = J (w + (b ^ 2)⁻¹ • err) := by
      have hCancel : (b ^ 2)⁻¹ • (e + err - C.1 • v) = w + (b ^ 2)⁻¹ • err := by
        rw [show e + err - C.1 • v = b ^ 2 • w + err by dsimp [e]; abel,
          smul_add, inv_smul_smul₀ (pow_ne_zero 2 hb)]
      simpa only [← Complex.coe_smul, map_add, map_sub, map_smul] using congrArg J hCancel
    rwa [hw] at h

/-- A raw L⁻³ error with subpower losses remains L⁻² with subpower losses
after division by b² on the diverging-count range. -/
theorem fittedEndpoint_lower_time_error_rate {l : Filter ℕ} {L b raw : ℕ → ℝ}
    (hL : Tendsto L l atTop) (hs : Tendsto (countScale L b) l atTop)
    (hRaw : subpower l L raw (-3)) :
    subpower l L (fun n => (b n ^ 2)⁻¹ * raw n) (-2) := by
  intro ε hε
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ)),
    hs.eventually (eventually_ge_atTop 1),hRaw ε hε] with n hLn hsn hRaw
  have hb : 0 < b n ^ 2 := by
    by_contra! h
    have hz := le_antisymm h (sq_nonneg (b n))
    rw [countScale, hz, mul_zero] at hsn
    exact zero_lt_one.not_ge hsn
  have hInv : (b n ^ 2)⁻¹ ≤ L n := by
    rw [← one_div]
    exact (div_le_iff₀ hb).mpr hsn
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hb.le)]
  calc
    _ ≤ L n * (L n) ^ (-3 + ε) := mul_le_mul hInv hRaw (abs_nonneg _) hLn.le
    _ = (L n) ^ (-2 + ε) := by
      nth_rw 1 [← Real.rpow_one (L n)]
      rw [← Real.rpow_add hLn, show 1+(-3+ε) = -2+ε by ring]

end QG.Scalar.Dynamics.Radiation
