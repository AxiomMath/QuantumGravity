import QG.Scalar.Measurements.Survey.Rim.PilotRimCarrierSite
import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformSpectra
import QG.Scalar.Measurements.Survey.Rim.PilotChosenPlanArms

/-! The actual stationary rows on the common pilot registration. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.PilotSettings Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open ScalarModel.Stations (frequency)

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem pilotRim_eq_normalize (g f : TT) {a : ℝ} (ha : 0 < a)
    (hf : f = a • g) (hUnit : flat (f,0) (f,0) = 1) : f = pilotRimNormalize g := by
  have hPair : ((f,0) : Slice) = a • ((g,0) : Slice) := by
    rw [hf, Prod.smul_mk, smul_zero]
  have hMass : a^2 * flat (g,0) (g,0) = 1 := by
    rw [← hUnit, hPair, Approximation.flat_eq_inner, Approximation.flat_eq_inner,
      map_smul, real_inner_smul_left, real_inner_smul_right, pow_two, mul_assoc]
  have hg : 0 < flat (g,0) (g,0) := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) h
    linarith only [hMass,hn]
  have hSq : (a * Real.sqrt (flat (g,0) (g,0)))^2 = (1:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt hg.le,hMass,one_pow]
  have hInv : a = (Real.sqrt (flat (g,0) (g,0)))⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff (Real.sqrt_pos.mpr hg).ne').mpr
    exact (sq_eq_sq₀ (by positivity) zero_le_one).mp hSq
  rw [hf,pilotRimNormalize,← hInv]

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

/-- One rapid localization error works at every prediction and for both
stationary slots. The site is chosen before the dilation and prediction. The
actual domain and collar both fit the full time support of the literal drive. -/
theorem SeedPilotAnnulus.eventually_rimGrid (J : SeedPilotAnnulus B) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) (D : Design) (κ : Fin 6 → ℝ) (hκ : ∀ i, 0 < κ i)
    {d Dmax satBound : ℝ} (hd : d < J.lo/2) (hD : 2*b < Dmax)
    (hSat : ∀ s, |D.saturation s| ≤ satBound)
    (hOffset : ∀ i : Fin 6, i.val < 2 → ∀ j,
      satBound * |pilotChosenPulse_train.weight j| ≤ D.offset i) :
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop,
      ∀ {t₀ C separation M : ℝ}, t₀ ≤ J.T/2 → 3*D.depth ≤ C*b →
      ∀ (A : PilotChosenSchedule D κ N t₀ C)
        (R : PilotChosenBands N C d Dmax separation (fun i => κ i * frequency N i) M)
        (disk : Fin 5) (i : Fin 6), i.val < 2 →
      let y := (b - D.depth/N) • (P.disks disk).center
      let K := κ i * frequency N i
      let r := D.depth/(8*N)
      ∃ (p : Space3) (f : TT),
        (∃ (hr : 0 < r)
          (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χrim.rOut < ‖q‖),
          f = pilotRimNormalize (pilotRimTensor χrim y p hr K hAnn)) ∧
        ‖p‖ = K ∧ ⟪y,p⟫_ℝ = 0 ∧ flat (f,0) (f,0) = 1 ∧ tensorSite f ⊆ closedBall y r ∧
        ∀ L > 0, ∀ prediction : P.box,
          let duration := pilotChosenRimDuration D N i K
          let dates := tsupport (fun t => pilotChosenPulse ((t-A.start i)/duration)/duration)
          let G := P.D prediction.val
          ∃ row : PilotChosenGridArm w L A R disk (ε N) i prediction,
            row.launch = (y,p) ∧ row.site = .rim f y p ∧
            StationPlacement.fits G G.domain (Ioc 0 G.rim) (P.disks disk) (C*b/N)
              dates (fun _ => tensorSite f) ∧
            StationPlacement.fits G P.collar (Ioc 0 G.rim) (P.disks disk) (C*b/N)
              dates (fun _ => tensorSite f) := by
  intro P χrim
  let ρ := D.depth/8
  have hρ : 0 < ρ := div_pos D.depthPositive (by norm_num)
  obtain ⟨ε,hε,hRapid,hSpectra⟩ :=
    eventually_pilotRim_rapidSpectra c χrim κ hκ J.posRadius J.rim.1.le hρ hd hD
  refine ⟨ε,hε,hRapid,?_⟩
  filter_upwards [J.eventually_rimCarrierSite hτ V hI D κ hκ,
    J.eventually_rimSite hτ V hI D κ hκ, hSpectra] with N hCarrier hSite hSpec
  intro t₀ C separation M ht₀ hC A R disk i hi y K r
  obtain ⟨p,f,hp,hTan,hUnit,hClosed,hBall,hHi,hDepth,hDir,hLiteral,hFits⟩ := hCarrier ht₀ hC A disk i hi
  obtain ⟨_,_,_,hLo,_,_,_,_,_⟩ := hSite.2 ht₀ hC A disk i hi
  obtain ⟨hr,hAnn,a,ha,hf⟩ := hLiteral
  let g := pilotRimTensor χrim y p hr K hAnn
  have hfNorm : f = pilotRimNormalize g := pilotRim_eq_normalize g f ha hf hUnit
  have spec := hSpec R i hi
  simp only [ρ,div_div] at spec
  obtain ⟨hFreq,hAng⟩ := spec y p hLo.le hHi.le hp hTan hr hAnn
  change frequencyTail (ε N) (pairedCarriers p (K/4))
    (pilotChosenRimAxis c i K (pilotRimNormalize g)) at hFreq
  change angularTail modes (ε N) (R.bands i)
    (pilotChosenRimAxis c i K (pilotRimNormalize g)) at hAng
  rw [← hfNorm] at hFreq hAng
  refine ⟨p,f,⟨hr,hAnn,hfNorm⟩,hp,hTan,hUnit,hClosed,?_⟩
  intro L hL prediction duration dates G
  have hFit := hFits pilotChosenPulse_shape prediction
  obtain ⟨row,hLaunch,hRowSite⟩ := exists_pilotChosenRimGridArm (w := w) A R disk hL i hi
    prediction (y,p) f y p hSat (hOffset i hi) hUnit hBall hHi hDepth hDir hp hTan hFreq hAng hFit.1
  exact ⟨row,hLaunch,hRowSite,hFit⟩

end QG.Scalar.Measurements.Stations
