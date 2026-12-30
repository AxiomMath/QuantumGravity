import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSecantExtension
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingChronologicalRank

/-! Error for a single chronological row of the registered grazing phase. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ContDiff Interval InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow Canonical.Stations
  Canonical.StationSources QG.Scalar.Fields QG.Scalar.Geometry
  QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof
  QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingPhaseHessian
  QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingDatePairs
  QG.Scalar.Laboratory.PilotGrazingSecantExtension QG.Scalar.Laboratory.PilotChordInverse
  QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingCenterDerivative
  QG.Scalar.Laboratory.PilotGrazingChronologicalRank
open ScalarModel.Stations (Record)
open private grazingSynthesisLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private measurable_wordPrimitive from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingChronologicalRank

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C} {S : History → Tangent}

theorem pilotGrazingSymbolRow (F : EinsteinFlow c)
    {d A δ D B ε M U M₀ M₁ s₀ t₀ : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD₀ : 0 < D) (hD : 4 * D < F.time / δ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hU : 0 ≤ U) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    (dates : ∀ side, bumpDates u (date side) ⊆ Icc s₀ t₀)
    (slab : Icc s₀ t₀ ⊆ Icc 0 P.time ∩ Ioo (-D) D)
    (paired : pairedFlight S T i r)
    (predicted : ∀ f, Amplitude f → ContinuousOn
      (fun t => ampLp ((S [(P.z (T.predict i r).val, t)]).direct f)) (Icc 0 P.time))
    {O : Set Param} (hO : IsOpen O) (hpos : ∀ β ∈ O, 0 < β.1)
    (hβ : (T.predict i r).val ∈ O)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ D)
    (cx : ∀ m, ContDiffOn ℝ 1
      (fun q : Param × ℝ => coordinates m (F.flow (energyData c (seedLabel c χ q.1)) q.2))
      (O ×ˢ Ioo (-D) D))
    (bounds : ∀ q z, z ∈ O → orderedWeight (T.arms i r).h q ≠ 0 →
      let Q := fun β => seedFlightSkew F i r site β q
      ‖Q z‖ ≤ M₀ ∧ ‖fderiv ℝ Q z‖ ≤ M₁)
    {a : Param} (Y : SolvedDirection F (fun β => energyData c (seedLabel c χ β)) O D a)
    {f : Amp} (hf : SmoothEnergy f) (hUf : normAmp f ≤ U)
    (banks : ∀ side t, t ∈ bumpDates u (date side) →
      let v := energyData c (grazingSynthesisLabel (E side) (T.K i) ((E side).coefficients t))
      let z := energyData c (seedLabel c χ (T.predict i r).val)
      normAmp v ≤ M ∧ normAmp (v - energyFlight F z 0 t f) ≤ ε)
    (price : ∀ q ∈ Icc s₀ t₀, ∀ v, SmoothEnergy v →
      let β := (T.predict i r).val
      let z := energyData c (seedLabel c χ β)
      normAmp (gradientRate F (F.flow z q) (Y.value (β,q)) v) ≤ B * normAmp v)
    {K κ ρ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hst : s₀ ≤ t₀)
    (pRad : ℝ → ℝ) (R : ℝ → Param) (hp : ContinuousOn pRad (Icc s₀ t₀))
    (hR : ContinuousOn R (Icc s₀ t₀)) :
    let β := (T.predict i r).val
    let z := energyData c (seedLabel c χ β)
    let Z (q : ℝ) := energyFlight F z 0 q f
    let Ω (q : ℝ) := 2 * (pairAmp (toAmp c (Z q))
      (toAmp c (vectorField (gradientRate F (F.flow z q) (Y.value (β,q)) (Z q))))).im
    let h := (T.arms i r).h
    (∀ q ∈ Icc s₀ t₀, |-Ω q / (2*κ) - |pRad q| * rowApply (R q) a| ≤ ρ) →
    let row := ∫ q in Icc s₀ t₀, grazingChronologicalWeight (κ/K) h pRad q • R q
    ‖fderiv ℝ (seedFlightPhase F i r site) β a - K * rowApply row a‖ ≤
      4 * (c.hbar⁻¹ * B * ((A * ε) * (A * M) + (A * U) * (A * ε))) * P.time +
      (t₀-s₀)*(κ*ρ) := by
  intro β z Z Ω h hSymbol row
  let I := Icc s₀ t₀
  let gain (q : ℝ) := (wordPrimitive h q)^2
  let leading (q : ℝ) := -(1/2 : ℝ) * (gain q * Ω q)
  let weight := grazingChronologicalWeight (κ/K) h pRad
  let directional (q : ℝ) := weight q * rowApply (R q) a
  let dPhase := fderiv ℝ (seedFlightPhase F i r site) β a
  have hBank := seedFlightPhase_center_chronological F W hδ hD₀ hD hB hε hM hU hM₀ hM₁
    i r site dates slab paired predicted hO hpos hβ hx cx bounds Y hf hUf banks price
  have hLeading : ‖dPhase - (∫ q in I, leading q)‖ ≤
      4 * (c.hbar⁻¹ * B * ((A * ε) * (A * M) + (A * U) * (A * ε))) * P.time := by
    simpa only [I, leading, gain, integral_const_mul] using hBank
  let Λ (q : ℝ) := testedRate F (F.flow z q) (Y.value (β,q)) (Z q) (Z q)
  have hΛ : ContinuousOn Λ I := by
    have h₀ : |(0:ℝ)| ≤ D := by simpa only [abs_zero] using hD₀.le
    exact (registered_testedRate_continuousOn F W hδ hD h₀ h₀ hβ hx cx Y hf hf).mono
      (fun _ hq => (slab hq).2)
  have hΩ : ContinuousOn Ω I := by
    have hTwo : ContinuousOn (fun q => 2 * Λ q) I := continuousOn_const.mul hΛ
    have hEq : (fun q => 2 * Λ q) = Ω := by
      funext q
      rw [show Λ q = (1/2 : ℝ) * Ω q from testedRate_eq_half_symplectic F _ _ _ _]
      ring
    rwa [hEq] at hTwo
  have hMeas : Measurable gain :=
    (measurable_wordPrimitive ((T.arms i r).valid.1 0).continuous.measurable).pow_const 2
  have hGain (q : ℝ) : gain q ≤ 1 := by
    have hSquare := pow_le_pow_left₀ (abs_nonneg _) ((grazing_word_primitive i r site).2 q) 2
    simpa only [gain, sq_abs, one_pow] using hSquare
  have hΩInt : IntegrableOn Ω I := hΩ.integrableOn_Icc
  have hLeadingInt : IntegrableOn leading I := by
    refine (hΩInt.bdd_mul (c := 1) hMeas.aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)).const_mul _
    rw [Real.norm_of_nonneg (sq_nonneg (wordPrimitive h q))]
    exact hGain q
  have hWeight : IntegrableOn weight I :=
    (grazing_chronological_weight_integrable i r site (div_nonneg hκ.le hK.le)
      hp.integrableOn_Icc).1
  have hRowInt : IntegrableOn (fun q => weight q • R q) I :=
    hWeight.smul_continuousOn hR isCompact_Icc
  have hDirInt : IntegrableOn directional I := by
    have hCont : ContinuousOn (fun q => rowApply (R q) a) I := by
      unfold rowApply
      exact (hR.fst.mul continuousOn_const).add (hR.snd.mul continuousOn_const)
    exact hWeight.smul_continuousOn hCont isCompact_Icc
  have hRow : K * rowApply row a = ∫ q in I, K * directional q := by
    change K * rowApply (∫ q in I, weight q • R q) a = _
    rw [rowApply_integral hRowInt, integral_const_mul]
  have hCompare (q : ℝ) (hq : q ∈ I) : ‖leading q - K * directional q‖ ≤ κ*ρ := by
    have hAlg : leading q - K * directional q =
        gain q * (κ * (-Ω q / (2*κ) - |pRad q| * rowApply (R q) a)) := by
      dsimp only [leading, directional, weight, grazingChronologicalWeight, gain]
      field_simp [hK.ne', hκ.ne']
    rw [hAlg, norm_mul (gain q), Real.norm_of_nonneg (sq_nonneg (wordPrimitive h q)),
      norm_mul κ, Real.norm_of_nonneg hκ.le, Real.norm_eq_abs]
    calc
      _ ≤ gain q * (κ * ρ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSymbol q hq) hκ.le) (sq_nonneg _)
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hκ.le hρ) (hGain q)
  have hIntegral : ‖(∫ q in I, leading q) - K * rowApply row a‖ ≤ (t₀-s₀)*(κ*ρ) := by
    rw [hRow, ← integral_sub hLeadingInt (hDirInt.const_mul K)]
    have hSize : volume I < ⊤ := by simp [I]
    have hNorm := norm_setIntegral_le_of_norm_le_const hSize hCompare
    rw [show I = Icc s₀ t₀ from rfl, Real.volume_real_Icc_of_le hst, mul_comm] at hNorm
    exact hNorm
  change ‖dPhase - K * rowApply row a‖ ≤ _
  calc
    _ = ‖(dPhase - ∫ q in I, leading q) +
        ((∫ q in I, leading q) - K * rowApply row a)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hLeading hIntegral)

end QG.Scalar.Measurements.Stations
