import QG.Scalar.Measurements.Survey.Rim.PilotRimTimeTransport
import QG.Scalar.Measurements.Survey.Rim.StationGradientTime
import QG.Scalar.Measurements.Stations.Optics.StationVelocityPath
import QG.Scalar.Measurements.Survey.Rim.StationHessian
import QG.Scalar.Measurements.Survey.Rim.StationJetCosts

/-! The first two inverse velocities and their graph norm bounds on the signed time interval. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof QG.Scalar.Fields
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open Filter MeasureTheory Set
open scoped Topology

open private smooth_velocity from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private smoothEnergy_congr from QG.Scalar.Geometry.Spacetime.Restart
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {χ : Test} {b : ℝ}
  {H : Harmonics} {P : Prior e χ b H}

/-- The originally registered singleton has a strong derivative at each
interior time, including the ordinary two-sided derivative at zero. -/
theorem pilotRimTime_registeredDerivative (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box)
    (hRegular : Canonical.Regular e [(P.z θ.val,-P.time)])
    {f : Amp} (hf : Amplitude f) (hs : SmoothEnergy (toEnergy c f))
    {t : ℝ} (ht : t ∈ Ioo (-P.time) P.time) :
    let z := P.z θ.val
    let R := fun s => S [(z,s)]
    HasDerivAt (fun s => ampLp ((R s).inverse f))
      (ampLp (stationInverseVelocity F (energyData c z) R t f)) t := by
  obtain ⟨L,hL,hTransport⟩ := pilotRimTime_transport hF
  obtain ⟨_,T,hT,I⟩ := stationPrior_interval hF θ
  obtain ⟨hBound,hStrong⟩ := hTransport θ hRegular
  exact pilotRimTime_fixedDerivative I (neg_le_neg hT) hT hL
    (fun s hs => (hBound s hs).1) (fun s hs => (hBound s hs).2) hStrong ht hf hs

private theorem rimTime_signedGrowth (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box) {d t : ℝ}
    (hd : 0 < d) (hSize : xNorm 6 (energyData c (P.z θ.val)) ≤ d)
    (ht : t ∈ Icc (-P.time) P.time) :
    SmoothEnergy (F.flow (energyData c (P.z θ.val)) t) ∧
      xNorm 6 (F.flow (energyData c (P.z θ.val)) t) ≤ F.growth*d := by
  obtain ⟨hz,u,hu,hsize,hT⟩ := regular_restart e (stationPrior_regular θ) (i := 0) (by simp)
  simp only [Canonical.restart, List.take_zero, Canonical.follow, List.foldl_nil,
    List.getElem?_cons_zero, Option.getD_some, zero_add, waitTime, abs_of_pos P.future.1] at hz hsize hT
  have hv : min u d ∈ Ioc (0:ℝ) F.size :=
    ⟨lt_min hu.1 hd, (min_le_left ..).trans (hu.2.trans hF.size)⟩
  have h := F.dynamics hz (le_min hsize hSize) hv
  have ht' : |t| ≤ F.time / min u d :=
    (abs_le.mpr ht).trans (hT.trans ((div_le_div_of_nonneg_right hF.time hu.1.le).trans
      (div_le_div_of_nonneg_left F.sizes.2.1.le hv.1 (min_le_left ..))))
  have hg := zero_le_one.trans (F.bound_ge_one.trans F.sizes.2.2.1)
  exact ⟨(h.1.2 _ (abs_le.mp ht')).2.1, (h.2.2 t ht').1.trans
    (mul_le_mul_of_nonneg_left (min_le_right ..) hg)⟩

/-- Adjacent graph norms bound each pulled-back derivative before introducing
the carrier scaling or taking any pairing. -/
theorem pilotRimTime_boundedJets (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ d > 0, ∃ C ≥ (1:ℝ), ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      (θ : P.box), Canonical.Regular e [(P.z θ.val,-P.time)] →
      xNorm 6 (energyData c (P.z θ.val)) ≤ d →
      ∀ {f : Amp}, Amplitude f → SmoothEnergy (toEnergy c f) →
      let z := P.z θ.val
      let R := fun s => S [(z,s)]
      let q := toEnergy c f
      let g₀ := fun s => (R s).inverse f
      let g₁ := fun s => stationInverseVelocity F (energyData c z) R s f
      ∃ g₂ : ℝ → Amp, ∀ t ∈ Ioo (-P.time) P.time,
        Amplitude (g₀ t) ∧
        HasDerivAt (fun s => ampLp (g₀ s)) (ampLp (g₁ t)) t ∧
        HasDerivAt (fun s => ampLp (g₁ s)) (ampLp (g₂ t)) t ∧
        ‖ampLp (g₀ t)‖ ≤ C * normAmp f ∧
        ‖ampLp (g₁ t)‖^2 ≤ C^2 * (xNorm 0 q * xNorm 1 q) ∧
        ‖ampLp (g₂ t)‖^2 ≤ C^2 * (xNorm 1 q * xNorm 2 q) := by
  obtain ⟨r,hr,_,D,hD,hCosts⟩ := stationJet_costs F
  obtain ⟨L,hL,hTransport⟩ := pilotRimTime_transport hF
  have hGrowth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let d := (r/2)/F.growth
  have hd : 0 < d := div_pos (half_pos hr) hGrowth
  let C := L*D
  have hL₀ := zero_le_one.trans hL
  have hLC : L ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hD hL₀
  have hD₂ : D ≤ D^2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hD (zero_le_one.trans hD)
  refine ⟨d,hd,C,hL.trans hLC,?_⟩
  intro χ b H P θ hRegular hSize f hf hs z R q g₀ g₁
  obtain ⟨_,T,hT,I⟩ := stationPrior_interval hF θ
  obtain ⟨hBound,hStrong⟩ := hTransport θ hRegular
  let y := F.flow (energyData c z)
  let v (t : ℝ) := vectorField (F.gradient.grad (y t))
  let A (t : ℝ) := F.gradient.linearization (y t)
  let D₁ (t : ℝ) := gradientRate F (y t) (v t)
  let B (t : ℝ) := A t (vectorField (A t q))
  let V (p : Amp) := toAmp c (vectorField p)
  let H₂ (t : ℝ) := V (B t) - V (D₁ t q)
  let g₂ (t : ℝ) := (R t).inverse (H₂ t)
  refine ⟨g₂,?_⟩
  intro t ht
  have hClosed := Ioo_subset_Icc_self ht
  have ht' : t ∈ Ioo (-T) T := ⟨(neg_le_neg hT).trans_lt ht.1, ht.2.trans_le hT⟩
  obtain ⟨hy,hySize⟩ := rimTime_signedGrowth hF θ hd hSize hClosed
  have hySmall : xNorm 6 (y t) < r := by
    have hEq : F.growth*d = r/2 := by dsimp only [d]; field_simp
    rw [hEq] at hySize
    exact hySize.trans_lt (half_lt_self hr)
  obtain ⟨hPrice₁,hPrice₂,_⟩ := hCosts (y := y t) hy hySmall (q := q) hs
  obtain ⟨hA,hRate,_,_,_,dA,_,_⟩ := stationGradientTime F I ht' hs
  have hAX (s : ℝ) (u : Amp) : X 2 (A s u) := F.gradient.linearization_X _ _
  have hV {p : Amp} (hp : X 2 p) : Amplitude (V p) := amplitude_velocity c hp
  have hInv (s : ℝ) {u : Amp} (hu : Amplitude u) : Amplitude ((R s).inverse u) :=
    mapValid (R s).continuous.2 hu
  have df : HasDerivAt (fun s => ampLp (g₀ s)) (ampLp (g₁ t)) t :=
    pilotRimTime_fixedDerivative I (neg_le_neg hT) hT hL
      (fun s hs => (hBound s hs).1) (fun s hs => (hBound s hs).2) hStrong ht hf hs
  have dVA : HasDerivAt (fun s => ampLp (V (A s q))) (ampLp (V (D₁ t q))) t :=
    stationVelocityPath_derivative (Eventually.of_forall fun s => hAX s q) (hRate 2) dA
  have hEnergyA : toEnergy c (V (A t q)) =ᵐ[volume] vectorField (A t q) := toEnergy_toAmp c _
  have hEnergyASmooth := (smoothEnergy_congr hEnergyA).mpr (smooth_velocity hA)
  have hLin : A t (toEnergy c (V (A t q))) = B t := by
    change F.gradient.linearization (y t) (toEnergy c (V (A t q))) =
      F.gradient.linearization (y t) (vectorField (A t q))
    simp only [PhaseGradient.linearization, tangent_coordinates_congr 2 hEnergyA]
  have dInvVA := pilotRimTime_inversePath I (neg_le_neg hT) hT hL
    (fun s hs => (hBound s hs).1) (fun s hs => (hBound s hs).2) hStrong ht (fun s => V (A s q))
    (Eventually.of_forall fun s => hV (hAX s q)) hEnergyASmooth (hV (hRate 2)) dVA
  change HasDerivAt (fun s => ampLp ((R s).inverse (V (A s q))))
    (ampLp ((R t).inverse (V (D₁ t q) - V (A t (toEnergy c (V (A t q))))))) t at dInvVA
  rw [hLin] at dInvVA
  have hInverseSub {u w : Amp} (hu : Amplitude u) (hw : Amplitude w) :
      ampLp ((R t).inverse (u-w)) = ampLp ((R t).inverse u) - ampLp ((R t).inverse w) := by
    rw [← ampLp_sub (hInv t hu) (hInv t hw)]
    exact ampLp_congr (hInv t (amplitude_sub hu hw))
      (amplitude_sub (hInv t hu) (hInv t hw)) (mapSub (R t).continuous.2 hu hw)
  have df₁ : HasDerivAt (fun s => ampLp (g₁ s)) (ampLp (g₂ t)) t := by
    have hFlip : -ampLp ((R t).inverse (V (D₁ t q) - V (B t))) = ampLp (g₂ t) := by
      change _ = ampLp ((R t).inverse (V (B t) - V (D₁ t q)))
      rw [hInverseSub (hV (hRate 2)) (hV (hAX t _)),
        hInverseSub (hV (hAX t _)) (hV (hRate 2)), neg_sub]
    apply (dInvVA.neg.congr_deriv hFlip).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => ampLp_neg (hInv s (hV (hAX s q)))
  have hNorm {p : Amp} (hp : Amplitude p) : ‖ampLp ((R t).inverse p)‖ ≤ L * normAmp p := by
    rw [ampLp_norm (hInv t hp)]
    exact ((hBound t hClosed).1.2 p hp).2
  have hSquare {p : Amp} (hp : Amplitude p) {m : ℝ} (hm : 0 ≤ m)
      (hPrice : (normAmp p)^2 ≤ D*m) : ‖ampLp ((R t).inverse p)‖^2 ≤ C^2*m := by
    calc
      _ ≤ (L * normAmp p)^2 := pow_le_pow_left₀ (norm_nonneg _) (hNorm hp) 2
      _ = L^2 * (normAmp p)^2 := mul_pow _ _ _
      _ ≤ L^2 * (D*m) := mul_le_mul_of_nonneg_left hPrice (sq_nonneg L)
      _ ≤ L^2 * (D^2*m) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD₂ hm) (sq_nonneg L)
      _ = C^2*m := by dsimp only [C]; ring
  have hg₁Norm : ‖ampLp (g₁ t)‖ = ‖ampLp ((R t).inverse (V (A t q)))‖ := by
    change ‖ampLp (-((R t).inverse (V (A t q))))‖ = _
    rw [ampLp_neg (hInv t (hV (hAX t q))), norm_neg]
  refine ⟨hInv t hf,df,df₁,(hNorm hf).trans (mul_le_mul_of_nonneg_right hLC (Real.sqrt_nonneg _)),?_ ,?_⟩
  · rw [hg₁Norm]
    exact hSquare (hV (hAX t q)) (mul_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _)) hPrice₁
  · exact hSquare (amplitude_sub (hV (hAX t _)) (hV (hRate 2)))
      (mul_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _)) hPrice₂

end QG.Scalar.Measurements.Stations
