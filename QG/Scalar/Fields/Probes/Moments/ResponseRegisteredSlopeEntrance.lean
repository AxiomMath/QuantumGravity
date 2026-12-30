import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredWaitPrefix
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRegisteredPower
import QG.Scalar.Fields.Probes.Moments.ResponseMomentStoneSuffix

/-! The initial spectral entrance to the exact signed wait, at the
fixed-scale slope's unchanged ordinary energy order. -/

noncomputable section

namespace QG.Scalar.Fields

open Set QG.ScalarModel QG.Witness QG.Approximation QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Integration QG.Canonical.RadialDelay QG.Scalar.Scattering.ParticleCalibration
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open private responseActualMarkLetters responseExperimentLetters_valid
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_labSuffix from QG.Scalar.Fields.Probes.Moments.ResponseLabInsertion
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- Dilation, the actual inverse particle map and the forward radial
map preserve the incident order in the spectral coordinates. -/
theorem response_initial_spectral_entrance
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    (hParticle : PowerOrderOn x.F.energy f.particle.symm univ (23/15) (23/15))
    (hRadial : PowerOrderOn x.F.energy f.radial univ (23/15) (23/15))
    {L : ℝ} (hL : 0 < L) :
    ∃ K ≥ (0 : ℝ), ∀ (u y : x.H.E), Graph (x.F.energy.power (23/15)) u y →
      x.F.energy.graphBound (23/15) (x.energyMap (x.F.scaling L u)) (K * ‖y‖) := by
  obtain ⟨P, hP, hParticle⟩ := hParticle
  obtain ⟨R, hR, hRadial⟩ := hRadial
  let D := (max 1 L⁻¹) ^ (23/15 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨R * P * D, mul_nonneg (mul_nonneg hR hP) hD, fun u y hy => ?_⟩
  have hScale : x.F.energy.graphBound (23/15) (x.F.scaling L u) (D * ‖y‖) := by
    rw [hF] at hy ⊢
    exact sharpReturn_scaling_power c S hL (by norm_num) hy
  obtain ⟨z, hz, hzn⟩ := hScale
  obtain ⟨q, hq, hqn⟩ := hParticle _ (mem_univ _) _ hz
  obtain ⟨m, hm, hmn⟩ := hRadial _ (mem_univ _) _ hq
  rw [hAssigned.1, LinearIsometryEquiv.trans_apply]
  refine ⟨m, hm, ?_⟩
  calc
    ‖m‖ ≤ R * ‖q‖ := hmn
    _ ≤ R * (P * (D * ‖y‖)) :=
      mul_le_mul_of_nonneg_left (hqn.trans (mul_le_mul_of_nonneg_left hzn hP)) hR
    _ = _ := by simp only [mul_assoc]

section Registered

variable {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {a : ℕ → ℕ}
  (p : CutPlan F.finalLaws axes a) (o : OperatingData completedHilbert)

local notation "X" => finalCut F p o
local notation "f₀" => registeredFactors F p o

/-- The installed radial end supplies the forward graph on the actual
entry of the registered final cut. -/
theorem response_registered_initial_spectral_entrance
    {packets : Packets (X)} {collisionData : CollisionData}
    (R : QG.Canonical.RadialProduct.Data packets collisionData (f₀))
    {out : Bool} (hEnd : R.EndGraphBounds out)
    (hParticle : PowerOrderOn (elementaryBoundary c).boundary.fock.energy F.particle.map.symm univ
      (23/15) (23/15)) {L : ℝ} (hL : 0 < L) :
    ∃ K ≥ (0 : ℝ), ∀ (u y : completedHilbert.E), Graph ((X).F.energy.power (23/15)) u y →
      (X).F.energy.graphBound (23/15) ((X).energyMap ((X).F.scaling L u)) (K * ‖y‖) := by
  have hAssigned : Assigned (X) (f₀) := (F.finalLaws.registeredAssignment p o (f₀) rfl rfl).1.2.2
  have hRadial := (registeredRadialProduct_power F p o R hEnd (show (0 : ℝ) ≤ 23/15 by norm_num)).1
  exact response_initial_spectral_entrance completedSectors rfl hAssigned hParticle hRadial hL

end Registered

/-- Choose the existing Einstein-energy stage threshold before window
selection. The paid window gives the critical graph on the literal
spectral entrance, uniformly over all incident graph vectors. -/
theorem response_paid_registered_initial_spectral_entrance (c : Constants)
    (size : ℕ → ℝ) (hSize : ∀ j, 0 < size j) :
    ∃ r₀ : ℕ → ℝ, (∀ j, 1 ≤ r₀ j) ∧
      ∀ (cap : ℝ), 0 ≤ cap → ∀ {W : Windows} {start : ℝ} {first : ℕ}
        (I : ScheduleInputs) (cost : ℕ → ℝ),
        WindowTests I (einsteinEnergyStageCost c r₀ cost) W first →
        ∀ (cal : Calibration c W start cap first (einsteinTable c size hSize))
          {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {a : ℕ → ℕ}
          (p : CutPlan F.finalLaws axes a) (o : OperatingData completedHilbert),
          F.particle = cal.particle →
          ∀ {packets : Packets (finalCut F p o)} {collisionData : CollisionData}
            (R : QG.Canonical.RadialProduct.Data packets collisionData (registeredFactors F p o))
            {out : Bool}, R.EndGraphBounds out →
            ∀ {L : ℝ}, 0 < L →
              let x := finalCut F p o
              ∃ K ≥ (0 : ℝ), ∀ (u y : completedHilbert.E), Graph (x.F.energy.power (23/15)) u y →
                x.F.energy.graphBound (23/15) (x.energyMap (x.F.scaling L u)) (K * ‖y‖) := by
  obtain ⟨C, _, hCal⟩ := einsteinParticle_registered_power c
  obtain ⟨r₀, hr₀, hPower⟩ := hCal size hSize
  refine ⟨r₀, hr₀, fun cap hCap W start first I cost hWindow cal F axes a p o hp packets collisionData
    R out hEnd L hL => ?_⟩
  let gain (t : ℝ) := (2 : ℝ) ^ (23/15 : ℝ) * (1 + Real.exp ((9 * C cap * 4^2) * |t|))
  have hParticle : PowerOrderOn (base c).F.energy cal.particle.map.symm univ (23/15) (23/15) := by
    refine ⟨gain c.hbar⁻¹ ^ 2, sq_nonneg _, fun u _ y hy => ?_⟩
    exact ((hPower cap hCap I cost hWindow cal (n := 2) (by norm_num)
      (p := 23/15) (by norm_num) (by norm_num)).2 hy).2
  have hInstalled : PowerOrderOn (elementaryBoundary c).boundary.fock.energy
      F.particle.map.symm univ (23/15) (23/15) := by
    rw [hp]
    exact hParticle
  exact response_registered_initial_spectral_entrance p o R hEnd hInstalled hL

/-- The exact first signed wait on the dilated incident column gives
both graph values needed by the fixed-scale response consumer. -/
theorem response_first_wait_mixed_of_spectral_entrance
    (S : Sectors x.H) {L K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hEntry : ∀ u y : x.H.E, Graph (x.F.energy.power (23/15)) u y →
      x.F.energy.graphBound (23/15) (x.energyMap (x.F.scaling L u)) (K * ‖y‖))
    (hReturn : ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power (23/15)) v y →
      let u := x.J.symm (x.wait t (x.energyMap.symm v))
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) u z ∧
        ResponseMomentGraph S 2 u m ∧ ‖z‖ + ‖m‖ ≤ C * ‖y‖) :
    ∃ M ≥ (0 : ℝ), ∀ (t : ℝ) (u y : x.H.E), Graph (x.F.energy.power (23/15)) u y →
      let v := x.J.symm (x.wait t (x.F.scaling L u))
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) v z ∧
        ResponseMomentGraph S 2 v m ∧ ‖z‖ + ‖m‖ ≤ M * ‖y‖ := by
  refine ⟨C * K, mul_nonneg hC hK, fun t u y hy => ?_⟩
  obtain ⟨v, hv, hvn⟩ := hEntry u y hy
  obtain ⟨z, m, hz, hm, hNorm⟩ := hReturn t _ _ hv
  simp only [LinearIsometryEquiv.symm_apply_apply] at hz hm
  exact ⟨z, m, hz, hm, hNorm.trans ((mul_le_mul_of_nonneg_left hvn hC).trans_eq (by rw [mul_assoc]))⟩

/-- Uniform finite-band Stone price at a literal kick immediately following
one signed wait and the first zero-strength kick on the dilated input. -/
theorem response_first_wait_stone_on_literal_suffix
    (w : Field x) (s : TestsAtMarks) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hWait : ∀ (t : ℝ) (u y : x.H.E), Graph (x.F.energy.power (23/15)) u y →
      let v := x.J.symm (x.wait t (x.F.scaling L u))
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) v z ∧
        ResponseMomentGraph S 2 v m ∧ ‖z‖ + ‖m‖ ≤ M * ‖y‖) :
    ∃ C ≥ (0 : ℝ), ∀ (front : List (ResponseLetter x)) (g g₀ : Amp) (t : ℝ),
      let rear : List (ResponseLetter x) := [.inl (x.wait t), .inr g₀, .inl (x.F.scaling L)]
      responseExperimentLetters w L s = front ++ .inr g :: rear →
      ∀ (u y : x.H.E), Graph (x.F.energy.power (23/15)) u y →
        ∃ d, Graph (w.Φ g).operator (responseWordUnitary w 0 rear u) d ∧ ‖d‖ ≤ C * ‖y‖ := by
  obtain ⟨K, hK, hStone⟩ := response_lab_moment_stones w a S B hx s hL
  refine ⟨K * M, mul_nonneg hK hM, ?_⟩
  intro front g g₀ t rear hWord u y hy
  obtain ⟨front', rear', hLab, _⟩ := response_labSuffix w L s hWord
  have hg : Sum.inr g ∈ s.flatMap (responseActualMarkLetters w L) := by
    rw [hLab]
    exact List.mem_append_right _ List.mem_cons_self
  have hValid : Amplitude g₀ := by
    apply responseExperimentLetters_valid w hL s (.inr g₀)
    rw [hWord]
    exact List.mem_append_right _ (by simp [rear])
  have hVec : responseWordUnitary w 0 rear u = x.wait t (x.F.scaling L u) := by
    change x.wait t (w.W ((0 : ℝ) • g₀) (x.F.scaling L u)) = _
    rw [fieldLine_zero w hValid]
  obtain ⟨z, m, hz, hm, hNorm⟩ := hWait t u y hy
  obtain ⟨d, hd, hdn⟩ := hStone g hg _ z m hz hm
  rw [hVec]
  exact ⟨d, hd, hdn.trans ((mul_le_mul_of_nonneg_left hNorm hK).trans_eq (by rw [mul_assoc]))⟩

end QG.Scalar.Fields
