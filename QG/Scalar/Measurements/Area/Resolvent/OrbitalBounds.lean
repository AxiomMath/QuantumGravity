import QG.Scalar.Measurements.Area.Resolvent.Orbital
import QG.Scalar.Measurements.Area.Resolvent.OrbitalDerivative
import QG.Scalar.Measurements.Area.Resolvent.WeylBudget

/-! Half-energy of the full angular modular orbit on the marked screen. -/

noncomputable section

open Filter MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Area.Cone
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private orbitCoordinates modeOrbitLabel modeOrbitLabel_norm_sq orbitModeCountable
  from QG.Scalar.Measurements.Area.Resolvent.Orbital
open private synth rep synth_energy_ae rep_pair from QG.Scalar.Measurements.Area.Traces.Modes
open private dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private energyGraph energyGraph_closed energyGraph_amplitude from QG.Scalar.Measurements.Area.Focusing.FlatConeSynthesis
open private norm_congr from QG.Scalar.Geometry.Flow.Composition
open private areaOrbit_band from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit

local instance : Countable ModeIndex := orbitModeCountable

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

private theorem coordinate_norm_sq (v : AreaScreenCoordinates) : ‖v‖^2 = ∑' j, ‖v j‖^2 := by
  simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v

private theorem screen_rep_norm (v : dialScreen) : normAmp (rep v) = ‖v‖ := by
  have hv : (⟪v,v⟫_ℂ).re = ‖v‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [normAmp, rep_pair, hv, Real.sqrt_sq (norm_nonneg _)]

private theorem screenEnergy_from_coordinates (v z : AreaScreenCoordinates)
    (hz : ∀ j, (z j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p =>
      (Real.sqrt (c.hbar*p.val) : ℂ) * v j p) (b : ℝ) :
    let E := areaEnclosureScreenCoordinates b
    Amplitude (toEnergy c (rep (E.symm v))) ∧
      normAmp (toEnergy c (rep (E.symm v))) = ‖z‖ := by
  intro E
  let A : AreaScreenCoordinates →L[ℂ] RealFrameAmbient :=
    dialScreen.subtypeL.comp E.symm.toLinearIsometry.toContinuousLinearMap
  have hsum (q : AreaScreenCoordinates) : HasSum
      (fun j => (synth b j (q j) : RealFrameAmbient)) (A q) :=
    (lp.hasSum_single ENNReal.ofNat_ne_top q).mapL A
  have hGraph : (A v,A z) ∈ energyGraph c := by
    apply (energyGraph_closed c).mem_of_tendsto ((hsum v).prodMk_nhds (hsum z))
    apply Eventually.of_forall
    intro s
    have hm (j : ModeIndex) : ((synth b j (v j) : RealFrameAmbient),
        (synth b j (z j) : RealFrameAmbient)) ∈ energyGraph c :=
      ⟨(dialScreen_valid (synth b j (v j))).2, synth_energy_ae c b j (v j) (z j) (hz j)⟩
    let F (j : ModeIndex) := ((synth b j (v j) : RealFrameAmbient),
        (synth b j (z j) : RealFrameAmbient))
    have hs : (∑ j ∈ s, F j) ∈ energyGraph c :=
      Submodule.sum_mem (energyGraph c) fun j (_ : j ∈ s) => hm j
    have hsumPair : (∑ j ∈ s, F j) = (∑ j ∈ s, (F j).1, ∑ j ∈ s, (F j).2) := by
      apply Prod.ext
      · exact Prod.fst_sum
      · exact Prod.snd_sum
    rwa [hsumPair] at hs
  have hnorm : normAmp (toEnergy c (rep (E.symm v))) = normAmp (rep (E.symm z)) :=
    norm_congr hGraph.2.symm
  exact ⟨(energyGraph_amplitude hGraph).2, hnorm.trans ((screen_rep_norm _).trans (E.symm.norm_map _))⟩

private theorem physicalOrbit_norm_eq (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) (i : Option (Bool × ℝ)) :
    normAmp (physicalOrbit B t hY i) = normAmp (physicalOrbit B t hY none) := by
  simp only [physicalOrbit, screen_rep_norm, orbitScreen, LinearIsometryEquiv.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coordinate_norm_sq, coordinate_norm_sq]
  apply tsum_congr
  intro j
  exact (modeOrbitLabel_norm_sq B t hY i j).trans (modeOrbitLabel_norm_sq B t hY none j).symm

/-- Both orbital labels lie in the physical half-energy domain. Their
bare norm is constant and the half-energy norm grows at most exponentially. -/
theorem physicalOrbit_bounds (B : FlatInverse e H I) (t : ℝ) {Y : Profile}
    (hY : smoothList Y I.range) (side : Bool) :
    OrbitBounds c (fun r => physicalOrbit B t hY (some (side,r))) := by
  obtain ⟨R,hR⟩ := modeLogitTest_uniform_support hY
  let Q (j : ModeIndex) := (2*(j.degree : ℝ)+1)^2 * ∫ u, (deriv (modeLogitTest hY j).1 u)^2
  let C := 2 * Real.exp R / (I.B-I.A)
  have hC : 0 < C := by dsimp [C]; positivity [sub_pos.mpr (areaOrbit_band I)]
  have hQ (j : ModeIndex) : 0 ≤ Q j := by dsimp [Q]; positivity
  have hsum : Summable Q := by
    simpa only [Q, iteratedDeriv_one] using modeLogitTest_angular_derivative_summable hY 1
  let g (r : ℝ) := physicalOrbit B t hY (some (side,r))
  let K := Real.sqrt (C * ∑' j, Q j)
  have hK₀ : 0 ≤ C * ∑' j, Q j := mul_nonneg hC.le (tsum_nonneg hQ)
  have hEnergy (r : ℝ) : Amplitude (toEnergy c (g r)) ∧
      normAmp (toEnergy c (g r)) ≤ K * Real.exp (Real.pi*|r|) := by
    let i : Option (Bool × ℝ) := some (side,r)
    choose z hz hzn using fun j : ModeIndex => physicalMode_orbit_energy B t (modeLogitTest hY j) i j
    let A := C * (Real.exp (Real.pi*|r|))^2
    have hn (j : ModeIndex) : ‖z j‖^2 ≤ A * Q j := by
      refine (hzn j).trans ?_
      have h := orbitLine_derivative_bound I (modeLogitTest hY j) (hR j) side r
      calc
        _ ≤ (2*(j.degree : ℝ)+1)^2 *
          (((4*Real.exp (R+2*Real.pi*|r|)/(I.B-I.A)) * ∫ u, (deriv (modeLogitTest hY j).1 u)^2) / 2) := by
          gcongr
        _ = _ := by
          have hExp : Real.exp (2*Real.pi*|r|) = (Real.exp (Real.pi*|r|))^2 := by
            rw [mul_assoc, two_mul, Real.exp_add, pow_two]
          rw [Real.exp_add, hExp]
          dsimp only [A, C, Q]
          ring
    have hsz : Summable (fun j => ‖z j‖^2) :=
      (hsum.mul_left A).of_nonneg_of_le (fun j => sq_nonneg _) hn
    let v : AreaScreenCoordinates := ⟨z, memℓp_gen (by
      simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using hsz)⟩
    obtain ⟨hamp,hNorm⟩ := screenEnergy_from_coordinates (orbitCoordinates B t hY i) v hz (2*I.center)
    refine ⟨hamp, ?_⟩
    change normAmp (toEnergy c (g r)) = ‖v‖ at hNorm
    rw [hNorm]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [coordinate_norm_sq, mul_pow, Real.sq_sqrt hK₀]
    calc
      _ ≤ ∑' j, A * Q j := hsz.tsum_le_tsum hn (hsum.mul_left A)
      _ = _ := by rw [tsum_mul_left]; dsimp only [A]; ring
  let M := 1 + Real.pi + K + normAmp (physicalOrbit B t hY none)
  have h₀ : 0 ≤ normAmp (physicalOrbit B t hY none) := Real.sqrt_nonneg _
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hM : 0 < M := by dsimp [M]; linarith [Real.pi_pos]
  refine ⟨fun r => physicalOrbit_amplitude B t hY _, fun r => (hEnergy r).1,
    physicalOrbit_continuous B t hY side, M, hM, fun r => ⟨?_,?_⟩⟩
  · rw [physicalOrbit_norm_eq B t hY]
    dsimp [M]
    linarith [Real.pi_pos]
  · refine (hEnergy r).2.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (by positivity) hM.le)
    · dsimp [M]
      linarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (abs_nonneg _)

end QG.Scalar.Measurements.Area.Resolvent
