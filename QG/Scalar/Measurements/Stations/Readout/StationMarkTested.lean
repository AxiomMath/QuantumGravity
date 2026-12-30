import QG.Scalar.Measurements.Stations.Writing.StationWriterOccupied
import QG.Scalar.Measurements.Stations.Writing.StationWriterPrefixes
import QG.Scalar.Measurements.Stations.Readout.StationMarkInstalled
import QG.Scalar.Measurements.Stations.Readout.StationMarkRecovery
import QG.Scalar.Measurements.Stations.Recovery.StationRecordedRates
import QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate
import QG.Scalar.Measurements.Stations.Readout.StationSwitchRate
import QG.Scalar.Measurements.Stations.Recovery.StationTrialRecovery

/-! Tested marked readout from the occupied writer and its physical pull comparison. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open QG.ScalarModel.Stations (groupAt)
open QG.Scalar
open scoped Classical InnerProductSpace Interval

open private stationRecordedBandRates
  from QG.Scalar.Measurements.Stations.Recovery.StationRecordedRates
open private station_rapid_add from QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {S : History → Tangent}

private theorem stationMarkTested_rapid_polynomial {f : ℕ → ℝ}
    (hf : rapid atTop (fun N : ℕ => (N:ℝ)) f) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (d : ℕ) :
    rapid atTop (fun N : ℕ => (N:ℝ)) (fun N => (A+B*(N:ℝ)^d)*f N) := by
  intro p hp
  obtain ⟨K,hK,hRate⟩ := hf (p+d) (by positivity)
  refine ⟨(A+B)*K,mul_pos (add_pos_of_pos_of_nonneg hA hB) hK,?_⟩
  filter_upwards [hRate,eventually_ge_atTop (1:ℕ)] with N hN hOne
  have hOne' : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hOne
  have hPos : 0 < (N:ℝ) := zero_lt_one.trans_le hOne'
  have hPow : 1 ≤ (N:ℝ)^d := one_le_pow₀ hOne'
  have hPoly : A+B*(N:ℝ)^d ≤ (A+B)*(N:ℝ)^d := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hA.le hPow) le_rfl
  have hPoly₀ : 0 ≤ A+B*(N:ℝ)^d := by positivity
  have hExp : (N:ℝ)^d * (N:ℝ)^(-(p+(d:ℝ))) = (N:ℝ)^(-p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hPos]
    congr 1
    ring
  rw [abs_of_nonneg (Real.rpow_nonneg hPos.le _)] at hN
  rw [abs_mul, abs_of_nonneg hPoly₀, abs_of_nonneg (Real.rpow_nonneg hPos.le _)]
  calc
    _ ≤ ((A+B)*(N:ℝ)^d) * (K*(N:ℝ)^(-(p+(d:ℝ)))) :=
      mul_le_mul hPoly hN (abs_nonneg _) (by positivity)
    _ = ((A+B)*K) * ((N:ℝ)^d*(N:ℝ)^(-(p+(d:ℝ)))) := by ring
    _ = _ := by rw [hExp]

private theorem stationMarkTested_rapid_comp {f : ℕ → ℝ} {scale : ℕ → ℕ}
    (hScale : Tendsto scale atTop atTop) (hf : rapid atTop (fun N : ℕ => (N:ℝ)) f) :
    rapid atTop (fun l => (scale l:ℝ)) (fun l => f (scale l)) := by
  intro p hp
  obtain ⟨K,hK,h⟩ := hf p hp
  exact ⟨K,hK,hScale.eventually h⟩

/-- The physical marked pull inherits the tested message and failure estimates
from the copied occupied word, at one rapid rate for all the installations. -/
theorem stationMarkTested (w : Field x)
    {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    ∃ δ > (0:ℝ), ∀ {χ : Test} {b : ℝ} (P : Prior e χ b Barriers.modes),
    ∀ {ρ γ γ' M₀ G : ℝ}, 0 < b → 0 < ρ → 0 < γ → 0 < γ' → 1 ≤ M₀ → 0 < G →
    ∀ {n : ℕ}, 14 ≤ n → ∀ {m : ℝ}, 1 ≤ m →
    ∃ C₀ ≥ (1:ℝ),
    ∀ C ≥ C₀, ∀ {M : ℝ}, 0 < M → ∀ {η : ℕ → ℝ},
    (∀ N, 0 < η N) → rapid atTop (fun N : ℕ => (N:ℝ)) η →
    ∀ {ζ : ℕ → ℝ}, (∀ N, 0 < ζ N) → rapid atTop (fun N : ℕ => (N:ℝ)) ζ →
    ∀ {scale : ℕ → ℕ} (levels : ∀ l, Scale (scale l)), Tendsto scale atTop atTop →
    Tendsto (fun l => (levels l).s) atTop atTop →
    (∀ l, ((levels l).qubits : ℝ) ≤ C * (scale l:ℝ)^3) →
    ∃ δm : ℕ → ℝ, (∀ l, 0 ≤ δm l) ∧ rapid atTop (fun l => scale l) δm ∧
    ∀ᶠ l in atTop,
    let N := scale l
    let k := levels l
    ∀ (A : Slots P k),
    k.level = n → ρ*N ≤ (k.rows:ℝ) → γ'*(N:ℝ)^2 ≤ (k.cols:ℝ)*k.s →
    (A.layout.rows:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    ∀ {L : ℝ} {C₅ : Encoder} {E : Code k C₅} {T : PilotPlan w P N L C}
      {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
      (Z : StationAzimuthBasis Barriers.modes) {q : Finset ℕ}, (∀ i, Disjoint q (T.bands i).band) →
    ∀ {u : ℝ}, 0 < u → xNorm 6 (energyData c (P.z β.val)) ≤ δ →
    Nonempty (StationEquatorFamily (P.D β.val)) →
    let σ := (W β).σ
    σ = stationWriterWidth k b/2 → StationPulseBounds (W β).h σ M₀ →
    (W β).approximationError ≤ pilotDecay N 6 →
    let g := fun j : AxisIndex k.Ports =>
      dilate L⁻¹ (A.layout.selected (fun p => ((W β).sources p j.2).axis) j.1)
    let ω := (N:ℝ)/b
    stationSynthesisBound g m →
    (∀ a : AxisIndex k.Ports → ℝ, let z := toEnergy c (∑ j, a j • g j)
      ∀ l : ℕ, l ≤ 3 → xNorm l z ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (a j)^2)) →
    (∀ i, B.drop i = stationBeforeMean ((W β).quadratic i) - stationAfterMean ((W β).quadratic i)) →
    (∀ i, |B.drop i| ≤ M₀*N*k.m/(k.s*b)) →
    (∀ i, ∀ s ∈ Icc (-σ) σ, StationBandFrame (Z.space q (stationAzimuthWindow N u i))
      N M (η N) (returnedGroup w S (P.z β.val) L (2*σ) (W β).T (groupAt k i none) s)) →
    ∀ V : ℝ → Unitary Y Y, StationSolution (fun t => ∑ i, B.writeDrive sh sectors basis hx i t) 0 V →
    let f := fun i s => (P.right β.val β.property).f (A.sample β i s)
    stationBoundedAxesOn N b G f →
    (∀ i : k.Ports, ∀ s, let H := Z.space q (stationAzimuthWindow N u i.2.1)
      ‖ampLp (f i s) - H.starProjection (ampLp (f i s))‖ ≤ η N) →
    ∀ T₁ : Columns x.H (k.Ports → ℕ),
    (∀ i s p (v : T₁.rem.E), Graph (w.freeΦ (Real.sqrt 2 • f i s)).operator (T₁.V p v)
      (stationMomentStep s (p i) true • T₁.V (changeNumber p i (p i+1)) v +
       stationMomentStep s (p i) false • T₁.V (changeNumber p i (p i-1)) v)) →
    ∀ (y : B.idle.E) (hy : ‖y‖ = 1) (t : ℝ)
      (F : MarkRead.Frame w k L (fun i s => held S P β L t (A.sample β i s))
        (atMarkDisk (w := w) (S := S) (θ := β) (L := L) t)),
    ∀ {Q : Mask}, Q.card = 3 → ∀ (R : StationBandRead C₅ k Q)
      (F₁ : StationColumnFactor T₁ (survivorMarkIndex k Q))
      (D₀ : MarkRead.Read F (W β).lab E Q (markAlgebra (W β) t Q)),
    let input := (stationStockInsert (Records.swapLegs B.R) x.o (Cutoffs.vacuumNorm x.D)).comp
      ((B.logicalInput y hy).comp (tensorRegisterIso E.outer))
    let full : Pull k.Message (StationRows.Logical k) := fun X => isometry input
      (pullOp (V (3*σ)) (B.R.left.pull (F₁.split.left.pull (R.split.left.pull X))))
    ErrorLE ((W β).readAt t ∘ D₀.checked.inner.pull) full (ζ N) →
    ∀ ξ ≥ δm l, MarkRead.Tested D₀ ((W β).readAt t) ξ := by
  obtain ⟨δ,hδ,occupied⟩ := stationWriterOccupied w hΦ sh sectors basis hx
  refine ⟨δ,hδ,?_⟩
  intro χ b P ρ γ γ' M₀ G hb hρ hγ hγ' hM₀ hG n hn m hm
  obtain ⟨C₀,hC₀,K₀,hK₀,_,_,hOccupied⟩ := occupied P hb hρ hγ hM₀ hn hm
  obtain ⟨K₁,hK₁,hInstalled⟩ := stationMarkInstalled hΦ hb hγ hG.le hn
  refine ⟨C₀,hC₀,?_⟩
  intro C hC M hM η hη hrη ζ hζ hrζ scale levels hScale hLevels hQubits
  have hC' : 0 < C := zero_lt_one.trans_le (hC₀.trans hC)
  obtain ⟨Kp,hKp,δp,_,hδp,hrδp,_,hPrefixes⟩ :=
    stationWriterPrefixes (C := C) P w hΦ sh sectors basis hx hb hC' hγ hM hM₀ hη hrη
  let Bₘ := max G (5*γ^2)
  have hBₘ : 0 < Bₘ := hG.trans_le (le_max_left _ _)
  obtain ⟨ε,hε,hrε,hLift⟩ := stationMarkLift hBₘ hη hrη
  let cost (N : ℕ) := δp N + (4*ε N)*(1+Kp*(N:ℝ)^16)
  have hCost (N : ℕ) : 0 ≤ cost N := by
    dsimp only [cost]
    positivity [(hδp N).1, hε N]
  have hLiftRapid : rapid atTop (fun N : ℕ => (N:ℝ)) (fun N => (4*ε N)*(1+Kp*(N:ℝ)^16)) := by
    have he : (fun N : ℕ => (4*ε N)*(1+Kp*(N:ℝ)^16)) =
        (fun N : ℕ => (4+(4*Kp)*(N:ℝ)^16)*ε N) := by
      funext N
      ring
    rw [he]
    exact stationMarkTested_rapid_polynomial hrε (by norm_num) (by positivity : 0 ≤ 4*Kp) 16
  have hrCost : rapid atTop (fun N : ℕ => (N:ℝ)) cost := station_rapid_add hrδp hLiftRapid
  have hrTwice : rapid atTop (fun N : ℕ => (N:ℝ)) (fun N => 2*cost N) := by
    simpa only [zero_mul,add_zero] using
      stationMarkTested_rapid_polynomial (B := 0) hrCost (by norm_num : (0:ℝ) < 2) le_rfl 0
  let K := K₁+1
  have hK : 0 ≤ K := by positivity [zero_le_one.trans hK₁]
  let err (l : ℕ) := 2*cost (scale l)
  obtain ⟨tail,hTail,hrTail,hBands⟩ := stationRecordedBandRates hK hScale hLevels
    (fun l => mul_nonneg zero_le_two (hCost (scale l))) (stationMarkTested_rapid_comp hScale hrTwice)
  let loss (l : ℕ) := tail l + (ζ (scale l) + err l)
  have hrLoss : rapid atTop (fun l => scale l) loss :=
    station_rapid_add hrTail (station_rapid_add
      (stationMarkTested_rapid_comp hScale hrζ) (stationMarkTested_rapid_comp hScale hrTwice))
  obtain ⟨slack,δm,hrδm,hEnvelope⟩ := station_recovery_envelope hScale levels hC' hQubits hrLoss
  refine ⟨δm,fun l => (hEnvelope l).1.le.trans (hEnvelope l).2.2.2.1,hrδm,?_⟩
  have hSwitch := stationSwitchRate hρ hγ' hγ hK₀ (le_refl (1:ℝ))
  filter_upwards [hScale.eventually (hOccupied C hC hM hη hrη), hScale.eventually hInstalled,
    hScale.eventually hPrefixes, hScale.eventually hLift, hScale.eventually hSwitch, hBands]
    with l hOcc hAlign hPrefix hLiftN hRate hBand
  intro N k A hLevel hRows hDensity hFull hCols L C₅ E T D W β Y B Z q hq u hu hSmall hEquator
    σ hWidth hPulse hW g ω hNorm hEnergy hDrop hDropBound hFrames V hV f hf hProject T₁ hT₁
    y hy t F Q hQ R F₁ D₀ input full hFullPhysical ξ hξ
  have hN : 0 < N := hBand.1
  have hW₁ : (W β).approximationError ≤ 1 :=
    hW.trans (by simpa [pilotDecay] using
      pilotDecay_antitone hN (α := 0) (β := 6) (by norm_num))
  obtain ⟨z,hz,hWrite⟩ := hOcc A hLevel hRows hFull hCols B Z hq hu hSmall hEquator
    hWidth hPulse hW₁ hNorm hEnergy hDrop hDropBound hFrames V hV
  obtain ⟨J,hClose,hMove⟩ := hAlign A hLevel hFull hCols B hW sh sectors basis hx hf T₁ hT₁
  have hCubic := (hRate A.layout hRows hDensity hFull 0 (Nat.zero_le _)).1
  let price := K * pilotDecay N (3/2)
  have hPrice₀ : 0 ≤ price := mul_nonneg hK (pilotDecay_pos hN _).le
  have hSharp (v : Y.E) (hv : v ∈ B.inputs) : ‖V (3*σ) v - z • J v‖ ≤ price := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (z • B.written v) _).trans
    rw [← smul_sub,norm_smul,hz,one_mul,norm_sub_rev (B.written v) (J v)]
    calc
      _ ≤ pilotDecay N 4 + K₁*pilotDecay N (3/2) :=
        add_le_add ((hWrite v hv).1.trans hCubic) (hClose v hv)
      _ ≤ price := by
        dsimp only [price,K]
        rw [add_mul,one_mul,add_comm (K₁*pilotDecay N (3/2))]
        exact add_le_add (pilotDecay_antitone hN (by norm_num)) le_rfl
  obtain ⟨copies⟩ := Z.copies T hq hu k.s basis
  obtain ⟨_,_,_,_,U,hU,hEnd⟩ :=
    hPrefix A hFull hCols B copies Sum.inl Sum.inl_injective hPulse hFrames V hV
  have hσ : 0 < σ := (W β).length.2.2.1.1
  obtain ⟨hEndCost,hRun⟩ := hEnd (3*σ) ⟨by positivity,le_rfl⟩
  let a := fun j : AxisIndex k.Ports => f j.1 j.2
  have hPortCount : (Fintype.card k.Ports:ℝ) ≤ Bₘ*(N:ℝ)^3 := by
    have hRows' : (k.rows:ℝ) ≤ γ*N := (Nat.cast_le.mpr A.layout.larger.le).trans hFull
    simp only [Scale.Ports, Scale.Places, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 5*(k.rows:ℝ)*((k.cols:ℝ)*k.s) := by ring
      _ ≤ 5*(γ*N)*(γ*(N:ℝ)^2) := by gcongr
      _ = (5*γ^2)*(N:ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hAmp (i : AxisIndex k.Ports) : normAmp (a i) ≤ Bₘ :=
    (hf.synthesisBound.axis i).trans (le_max_left _ _)
  obtain ⟨T₀,U₀,hU₀,hCopy,hPull⟩ := hLiftN sh sectors basis hx w copies Sum.inl
    Sum.inl_injective a hf.1 hPortCount hAmp (fun i => hProject i.1 i.2) T₁ hT₁
  obtain ⟨F₀⟩ := stationColumnFactor_exists T₀ (survivorMarkIndex k Q)
  have hZero : (0:ℝ) ∈ Icc (0:ℝ) (pilotDecay N (31/8)) := ⟨le_rfl,(pilotDecay_pos hN _).le⟩
  have hRecoveryRate : Real.sqrt (2*(2*(price + cost N))) ≤ 1 ∧
      stationBandLoss k.s (2*(price + cost N)) ≤ tail l := by
    have he : err l + 2*price = 2*(price + cost N) := by dsimp only [err,N]; ring
    have h := hBand.2.2 0 hZero
    simp only [mul_zero,add_zero] at h
    change Real.sqrt (2*(err l + 2*price)) ≤ 1 ∧
      stationBandLoss k.s (err l + 2*price) ≤ tail l at h
    rwa [he] at h
  obtain ⟨hBell,hFail⟩ := B.markRecovery sh sectors basis hx y hy copies Sum.inl Sum.inl_injective
    U hU (3*σ) hQ R T₁ F₁ T₀ F₀ (fun i p m => ⟨stationMarkMove T₁ i p m,hCopy i p m⟩)
    U₀ (by positivity [hε N] : 0 ≤ 4*ε N) hPrice₀ hU₀ (hPull Q F₁ F₀)
    (V (3*σ)) J hEndCost z hz hSharp (fun i _ => hMove i) D₀.checked ((W β).readAt t)
    hRun hFullPhysical hRecoveryRate.1
  let actual := stationBandLoss k.s (2*(price + cost N)) + (ζ N + 2*cost N)
  have hActual : 0 ≤ actual := by
    dsimp only [actual,stationBandLoss]
    positivity [hζ N,hCost N]
  have hActualBound : actual ≤ loss l := add_le_add hRecoveryRate.2 le_rfl
  obtain ⟨hSlack,hLoss,hRoot,hSlackBound,hInfo⟩ := hEnvelope l
  have hActualSlack : actual ≤ slack l := hActualBound.trans ((le_abs_self _).trans hLoss)
  exact station_markTested_of_bell (W β) t D₀ hBell
    (fun ρ => (hFail ρ).trans (hActualSlack.trans (hSlackBound.trans hξ))) hActual
    (hActualSlack.trans (hSlackBound.trans hξ)) hSlack
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hActualBound.trans (le_abs_self _)))
      (by norm_num : (0:ℝ) ≤ 32)).trans hRoot)
    (hSlackBound.trans hξ) (hInfo.trans hξ)

end QG.Scalar.Measurements.Stations
