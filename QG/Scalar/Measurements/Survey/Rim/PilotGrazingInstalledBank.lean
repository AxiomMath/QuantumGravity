import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledSpectra
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalGram
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingBankAllTails
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingEndpointGeometry

/-! The same installed endpoint carries the entire tensor and spectral package. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.Boson QG.Boson.Labels QG.Canonical
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources Canonical.PilotSettings QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open private angularTail_mono from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram
open private pilotGrazingCubeSupport_norm from QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalCube

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Uniform constants for the physical norms and all orders on the
selected reciprocal span. -/
structure PilotGrazingInstalledCosts where
  infrared : ℝ
  high : ℝ
  gram : ℝ
  highTail : ℕ → ℝ
  pairedTail : ℕ → ℝ
  inverseTail : ℕ → ℝ
  frequencyTail : ℕ → ℝ
  angularTail : ℕ → ℝ
  lowPointwise : ℕ → ℝ
  infrared_nonneg : 0 ≤ infrared
  high_nonneg : 0 ≤ high
  gram_pos : 0 < gram
  tail_nonneg : ∀ m, 0 ≤ highTail m ∧ 0 ≤ pairedTail m ∧ 0 ≤ inverseTail m ∧
    0 ≤ frequencyTail m ∧ 0 ≤ angularTail m ∧ 0 ≤ lowPointwise m

/-- Coefficient-independent geometry and spectral tests on the original
endpoint oscillator, with the finite cut on its total number. -/
structure PilotGrazingInstalledBank {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
    (W : PilotGrazingInstalledCosts) (N : ℕ) (C L K d cap ε err : ℝ) (z κ : Space3)
    (rawBand band : Annulus) (T : ι → TT) (E : BumpFrame w) : Prop where
  orthonormal : ∀ i j, flat (E.tensor i,0) (E.tensor j,0) = if i = j then 1 else 0
  support : ∀ j, tensorSite (E.tensor j) ⊆ grazingDilatedSupport pilotGrazingCubeSupport z d
  ball : ∀ j, tensorSite (E.tensor j) ⊆ Metric.ball z (C/N)
  span_eq : Submodule.span ℝ (range E.tensor) = Submodule.span ℝ (range T)
  support_eq : (⋃ j, tensorSite (E.tensor j)) = (⋃ j, tensorSite (T j))
  dimension : Module.finrank ℝ (Submodule.span ℝ (range E.tensor)) = E.n
  size : 0 < E.n ∧ (E.n:ℝ) ≤ C*(N:ℝ)^(3/4:ℝ)
  dilation : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)
  spectral_cut : E.cut = pilotFrameNumberCut E.frame cap
  projection : E.cut * E.cut = E.cut ∧ IsSelfAdjoint E.cut
  number : ∀ (a : Fin E.n → ℕ) v, E.cut (E.frame.V a v) =
    if (∑ j, (a j:ℝ)) ≤ cap then E.frame.V a v else 0
  infrared : GrazingTensorInfrared E K W.infrared
  high : GrazingTensorHigh E K W.high
  synthesis : ∀ v : Fin E.n → Bool → ℝ,
    let n := ‖grazingQuadratureVector v‖
    let F := 2*‖fieldScale c.hbar‖*Real.sqrt c.hbar
    let J := 2*‖(Real.sqrt 2:ℂ)⁻¹‖*Real.sqrt c.hbar
    normAmp (synthesis (E.q K) (E.p K) v) ≤ F*(Real.sqrt W.high+W.infrared)*n ∧
    normAmp (grazingEnergySynthesis E K v) ≤ J*(W.high+1)*Real.sqrt K*n ∧
    xNorm 1 (grazingEnergySynthesis E K v) ≤
      J*(W.high^2+W.high)*(K*Real.sqrt K)*n
  frequency : ∀ j, frequencyTail err (pairedCarriers κ (C*K/N)) (E.q K j) ∧
    frequencyTail err (pairedCarriers κ (C*K/N)) (E.p K j)
  angular : ∀ j, angularTail modes err band (E.q K j) ∧ angularTail modes err band (E.p K j)
  angular_orders : ∀ a j,
    let cost := ‖fieldScale c.hbar‖*Real.sqrt c.hbar*
      ((W.angularTail a*ε^(2*a+2))*Real.sqrt (E.n:ℝ)/W.gram)
    angularTail modes cost rawBand (E.q K j) ∧ angularTail modes cost rawBand (E.p K j)
  frequency_orders : ∀ f,
    GrazingTensorHighTail E K 4 (W.highTail f/(K*d^2)^f) ∧
    GrazingTensorPairedTail E K κ (C*K/N) (W.pairedTail f/(K*d^2)^f) ∧
    GrazingTensorPairedInverseTail E K κ (C*K/N) (W.inverseTail f/(K*d^2)^f) ∧
    (∀ v q, ‖q‖ < (1/8)*K → ∀ i,
      (K*Real.sqrt K)*‖grazingTensorFourier E v q i‖ ≤ (W.lowPointwise f/(K*d)^f)*grazingSlotNorm v) ∧
    ∀ j,
      let cost := ‖fieldScale c.hbar‖*Real.sqrt c.hbar*(W.frequencyTail f/(K*d^2)^f)
      frequencyTail cost (pairedCarriers κ (C*K/N)) (E.q K j) ∧
        frequencyTail cost (pairedCarriers κ (C*K/N)) (E.p K j)

def pilotGrazingInstalledRankCap (B δ κ₀ : ℝ) : ℝ :=
  ((8*Real.pi/3)*(2*B/(2*Real.pi)+2)^3)*(κ₀*δ^2)^3

/-- Install the complete literal reciprocal list at a predicted endpoint.
The same cutoff and correction serve every spectral order and coefficient map. -/
theorem eventually_pilotGrazing_installedBank
    (c : Constants) (cutoff : ContDiffBump (0 : Space3))
    {δ κ₀ B lo hi α U η : ℝ}
    (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hB : 0 < B) (hlo : 0 < lo) (hhi : 0 < hi)
    (hα : 0 < α) (hU : 0 ≤ U) (hη : 0 < η) :
    ∃ W : PilotGrazingInstalledCosts, ∃ Cgram Agram : ℝ, ∃ err : ℕ → ℝ,
      (∀ N, 0 < err N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) err ∧
      ∀ᶠ N : ℕ in atTop,
      let ε := (N:ℝ)^(-(1/4):ℝ)
      let d := δ*ε^4
      let K := κ₀*(ε^9)⁻¹
      let rawBand := grazingOddAnnulus (K*ε^2) (lo*α) ((hi+1)*U)
      ∀ {x : Realized c} {w : Field x}
        (shear : Shear c) (sector : Sectors x.H) (white : WhiteBasis)
        (_ : x.θ.boundary = shear.boundary sector white)
        {L C : ℝ}, 0 < L → (B+η)*δ ≤ C → 2*δ < C → pilotGrazingInstalledRankCap B δ κ₀ ≤ C →
      ∀ (z κ : Space3) (band : Annulus), rawBand.band ⊆ band.band →
      ∀ (input : PilotGrazingReciprocalInput cutoff N δ κ₀ B lo hi α U Cgram Agram ε z κ) (cap : ℝ),
      let S := pilotGrazingReciprocalSites d K B κ
      let m := Fintype.card (S × Bool)
      ∃ (G : Fin m → TT) (frame : OscFrame w (Fin m)) (cut : Op x.H),
      ∀ coeff : ℝ → Fin m → Bool → ℝ,
        PilotGrazingInstalledBank W N C L K d cap ε (err N) z κ rawBand band
          input.tensor (⟨m,G,frame,cut,coeff⟩ : BumpFrame w) := by
  obtain ⟨R,hR,Cgram,hCg,Agram,hAg,M,hM,g,hg,D,Db,Di,Df,Da,Dl,nonneg,install⟩ :=
    grazingSelectedReciprocalFrame_withAllPairedAndAngularTails cutoff pilotGrazingCubeTest
      pilotGrazingCubeSupport_compact pilotGrazingCubeTest_zero hδ.le hB.le hlo
      (show 0 < (1/4:ℝ) by norm_num) hα (add_nonneg hhi.le zero_le_one)
      (show 0 ≤ (3:ℝ) by norm_num) hU hη hκ₀ hδ hδ hκ₀
  let W : PilotGrazingInstalledCosts := ⟨R,M,g,D,Db,Di,Df,Da,Dl,hR,hM,hg,nonneg⟩
  let F (f : ℕ) := ‖fieldScale c.hbar‖*Real.sqrt c.hbar*Df f
  let A (a : ℕ) := (‖fieldScale c.hbar‖*Real.sqrt c.hbar*Da a)/g
  have hF (f : ℕ) : 0 ≤ F f := by dsimp [F]; have := (nonneg f).2.2.2.1; positivity
  have hA (a : ℕ) : 0 ≤ A a := by dsimp [A]; have := (nonneg a).2.2.2.2.1; positivity
  have hRank : 0 ≤ pilotGrazingInstalledRankCap B δ κ₀ := by
    dsimp [pilotGrazingInstalledRankCap]
    positivity
  obtain ⟨err,herr,hRapid,rates⟩ := pilotGrazingInstalled_rapidRates hδ hκ₀ hRank F A hF hA
  refine ⟨W,Cgram,Agram,err,herr,hRapid,?_⟩
  filter_upwards [rates] with N rate
  intro ε d K rawBand x w shear sector white boundary L C hL hRadius hBox hCount z κ band hBand I cap S m
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr I.N_pos
  have hK : 0 < K := zero_lt_one.trans_le I.K_ge
  have hdN : d = δ/(N:ℝ) := I.d_eq
  have rcover : (B+η)*K*d ≤ C*K/N := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRadius hK.le) hn.le
    calc
      _ = (B+η)*δ*K/N := by rw [hdN]; ring
      _ ≤ _ := h
  obtain ⟨G,frame,cut,ortho,support,span,union,dim,law⟩ :=
    install (w := w) shear sector white boundary (Subtype.val : S → Fin 3 → ℤ) Subtype.val_injective
      I.no_opposites (pilotGrazingCubeCorner z d) z κ (ε := ε) I.ε_pos hL I.K_ge I.d_le I.scale
      (le_refl _) I.small N I.N_pos I.K_eq.ge I.d_eq.ge (C*K/N) rcover I.precision I.annular I.centre
      I.centre_lo I.centre_cut I.cube I.plateau I.radial I.angular I.cover cap
  refine ⟨G,frame,cut,fun coeff => ?_⟩
  obtain ⟨axes,number,ir,high,hsynth,_,angular,fourier⟩ := law coeff
  obtain ⟨f,a,hf,ha⟩ := rate
  have hProjection := pilotFrameNumberCut_unique frame cap cut number
  have hSize := I.rank
  have hBall (j : Fin m) : tensorSite (G j) ⊆ Metric.ball z (C/N) := by
    intro y hy
    apply mem_ball.mpr
    have h := pilotGrazing_scaledSupport_dist_le
      (R := 2) (fun _ h => pilotGrazingCubeSupport_norm h) (support j hy)
    change dist y z ≤ |d| * 2 at h
    have hD : 0 < d := I.d_pos
    rw [abs_of_pos hD,hdN] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, mul_comm δ 2]
    exact div_lt_div_of_pos_right hBox hn
  refine ⟨ortho,support,hBall,span,union,dim,⟨hSize.1,hSize.2.trans ?_⟩,axes,
    hProjection,?_,number,ir,high,hsynth,?_,?_,angular,?_⟩
  · exact mul_le_mul_of_nonneg_right hCount (Real.rpow_nonneg hn.le _)
  · rw [hProjection]
    exact pilotFrameNumberCut_projection frame cap
  · intro j
    obtain ⟨hq,hp⟩ := (fourier f).2.2.2.2 j
    have hPrice : ‖fieldScale c.hbar‖*Real.sqrt c.hbar*(Df f/(K*d^2)^f) ≤ err N := by
      rw [← mul_div_assoc]
      exact hf
    exact ⟨⟨hq.1,hq.2.trans hPrice⟩,⟨hp.1,hp.2.trans hPrice⟩⟩
  · intro j
    obtain ⟨hq,hp⟩ := angular a j
    have hPrice : ‖fieldScale c.hbar‖*Real.sqrt c.hbar*
        ((Da a*ε^(2*a+2))*Real.sqrt (m:ℝ)/g) ≤ err N := by
      convert ha m hSize.1 hSize.2 using 1
      dsimp only [A]
      ring
    exact ⟨angularTail_mono (pilotRimAngularTail_enlarge hBand hq) hPrice,
      angularTail_mono (pilotRimAngularTail_enlarge hBand hp) hPrice⟩
  · intro order
    obtain ⟨hHigh,hPair,hInverse,hLow,hFourier⟩ := fourier order
    refine ⟨?_,hPair,hInverse,?_,hFourier⟩
    · rw [show (4:ℝ) = 3+1 by norm_num]
      exact hHigh
    · intro v q hq i
      exact hLow v q (by rw [show (1/4:ℝ)/2 = 1/8 by norm_num]; exact hq) i

end QG.Scalar.Measurements.Stations
