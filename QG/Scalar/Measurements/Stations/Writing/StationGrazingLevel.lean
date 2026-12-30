import QG.Scalar.Measurements.Stations.Writing.StationGrazingSolution
import QG.Scalar.Measurements.Stations.Writing.StationCopyAxes
import QG.Scalar.Measurements.Stations.Writing.StationCopyBand
import QG.Scalar.Measurements.Stations.Writing.StationWeylGrazing
import QG.Scalar.Measurements.Stations.Writing.StationCopyGrazing
import QG.Scalar.Measurements.Stations.Writing.StationPilotEvolution

/-! Returned grazing evolution on the common field and its installed band copy. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Approximation QG.Witness
open QG.Canonical.Stations QG.Canonical.StationSources QG.Canonical.StationFlags
open QG.Scalar.Fields
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open QG.Scalar.Laboratory.NativePilotAdmission (grazingQuadratureVector)

set_option autoImplicit false

open private grazingWindow_data grazingEndpoint_laws from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingCap_nonnegative from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCoefficientJets

set_option maxHeartbeats 1200000

def stationGrazingRate (N p : ℕ) (C M H₀ A₀ : ℝ) :=
  let K := C*p
  let D := 2*A₀*Real.sqrt K
  Real.sqrt p*H₀*(2*D + 2*(2*(M*(N:ℝ)^3))*M*(4*(K+1)^2*D))

theorem stationGrazingLevel {M : ℝ} (hM : 0 < M)
    {η : ℕ → ℝ} (hη : ∀ N, 0 < η N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x}
      {e : Canonical.Background x} {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes}
      {L C : ℝ} {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
      (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis),
      x.θ.boundary = a.boundary F basis → QG.Scalar.Integration.PilotBounds Φ e S → 0 < L →
      ∀ (T : PilotPlan w P N L C) (Z : StationAzimuthBasis Barriers.modes)
        (β : P.box) (i : Fin 6) (r : Record) {y p u date E},
      T.sites i r = .grazing y p u date E → pairedFlight S T i r →
      ∀ {H₀ A₀ : ℝ}, 0 ≤ H₀ → 0 ≤ A₀ → (∀ s, |(T.arms i r).h s| ≤ H₀) →
      (∀ side s, s ∈ bumpDates u (date side) →
        ‖grazingQuadratureVector ((E side).coefficients s)‖ ≤ A₀ ∧
        StationBandFrame (Z.space (T.bands i).band Set.univ) N M (η N)
          (pilotBandAxes (S [(P.z β.val,s)]) (E side) (T.K i))) →
      let A := T.arms i r
      let rate := stationGrazingRate N A.P C M H₀ A₀
      ∃ V : Bool → ℝ → Unitary x.H x.H,
        (∀ side s j (t : ℝ) v, w.W (t • axis (E side).frame j) (V side s v) =
          V side s (x.F.D (t • pilotBandAxes (S [(P.z β.val,s)]) (E side) (T.K i) j) v)) ∧
        ∀ j : Fin A.P, ∃ U : ℝ → Unitary x.H x.H,
          StationSolution (stationGrazingCommand A V u date j) A.start U ∧
          ∀ (q : Finset ℕ) (z : ℝ) (n : ℕ) (W : StationCopies x (stationCopySpaces Z T q z n))
            {K Y : Hilbert} (R : Split x.H K Y) (t : ℝ), t ∈ Set.Icc A.start A.stop →
            let cost := (t-A.start)*rate
            let X := R.left.pull (W.common.J.left.pull (unitaryOp (U t)))
            let X' := R.left.pull ((W.own (.inr i)).J.left.pull (unitaryOp (U t)))
            StationWeylCost (originalSectors x) R X cost ∧
              StationColumnChange x R X X' (4*ε N*cost*(1+cost)) := by
  obtain ⟨ε, hε, hRapid, hMove⟩ := stationCopyChanges hM hη hr
  refine ⟨ε, hε, hRapid, ?_⟩
  filter_upwards [hMove] with N hCopy
  intro c x w e b χ P L C S Φ a F basis hx hΦ hL T Z β i r y p u date E hs hp
    H₀ A₀ hH₀ hA₀ hPulse hData A rate
  let cap := C * (A.P : ℝ)
  let D := 2 * A₀ * Real.sqrt cap
  let costWeyl := 2 * (2 * (M * (N : ℝ)^3)) * M * (4 * (cap + 1)^2 * D)
  let pulse := Real.sqrt A.P * H₀
  have hCap : 0 ≤ cap := grazingCap_nonnegative hs
  have hRate : rate = pulse * (2 * D + costWeyl) := rfl
  have hPulse₀ : 0 ≤ pulse := mul_nonneg (Real.sqrt_nonneg _) hH₀
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hWeyl₀ : 0 ≤ costWeyl := by dsimp only [costWeyl]; positivity
  have hRate₀ : 0 ≤ rate := by rw [hRate]; positivity
  have hε₀ : 0 ≤ 4 * ε N := mul_nonneg (by norm_num) (hε N).le
  have hDelta₀ : 0 ≤ 4 * ε N * rate := mul_nonneg hε₀ hRate₀
  obtain ⟨V, hV, hSolution⟩ := stationGrazingSolution a F basis hx hΦ hL T β i r hs hp
  refine ⟨V, hV, ?_⟩
  intro j
  obtain ⟨_, _, ⟨bound, hBound⟩, U, hU⟩ := hSolution j
  refine ⟨U, hU, ?_⟩
  intro q z n W K Y R t ht cost X X'
  let G := stationGrazingCommand A V u date j
  let coeff (s : ℝ) := Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)
  let J₀ (side : Bool) := bumpDates u (date side)
  have hWindow := grazingWindow_data T i r hs
  have hDisjoint : Disjoint (J₀ false) (J₀ true) := hWindow.2.2.1
  have hSupport : tsupport A.h ⊆ J₀ false ∪ J₀ true := by
    change tsupport (T.arms i r).h ⊆ _
    rw [hWindow.2.1.2.2.2.2]
    exact tsupport_sub (fun s => u (s - date false)) (fun s => u (s - date true))
  have hCoeff (s : ℝ) : ‖coeff s‖ ≤ pulse := by
    have hj : Real.sqrt j.val ≤ Real.sqrt A.P := Real.sqrt_le_sqrt (Nat.cast_le.mpr j.isLt.le)
    simp only [coeff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hj (hPulse s) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hActive (side : Bool) (s : ℝ) (hDate : s ∈ J₀ side) :
      StationWeylCost (originalSectors x) R (R.left.pull (G s)) rate ∧
      StationColumnChange x R ((W.common.install R).left.pull (R.left.pull (G s)))
        (((W.own (.inr i)).install R).left.pull (R.left.pull (G s))) (4 * ε N * rate) := by
    let g := pilotBandAxes (S [(P.z β.val, s)]) (E side) (T.K i)
    let B := A.cut s * A.generator s * A.cut s
    let Q := R.left.pull (pullOp (V side s) B)
    have hSelect : decide (s ∉ J₀ false) = side := by
      cases side
      · exact decide_eq_false (fun h => h hDate)
      · exact decide_eq_true (fun hf => Set.disjoint_left.mp hDisjoint hf hDate)
    have hCommand : R.left.pull (G s) = coeff s • Q := by
      change R.left.pull (coeff s • pullOp (V (decide (s ∉ J₀ false)) s) B) = _
      rw [hSelect, map_smul]
    obtain ⟨hCut, hEndpoint⟩ := grazingEndpoint_laws T i r hs side
    obtain ⟨hCutAt, hLaw⟩ := hEndpoint s hDate
    have hLinear : Canonical.PilotSettings.linearCut (E side).frame ((E side).coefficients s)
        cap (E side).cut B := by
      simpa only [B, A, hCutAt] using hLaw
    obtain ⟨hAmp, hFrame⟩ := hData side s hDate
    have hFrame' : StationBandFrame (stationCopySpaces Z T q z n (.inr i)) N M (η N) g := hFrame
    obtain ⟨hNorm, hCost⟩ := stationWeylGrazing (hV side s) hFrame.2.2.1 hM.le hFrame.2.1
      hCap hCut hLinear R
    have hCard : (Fintype.card (AxisIndex (Fin (E side).n)) : ℝ) ≤ 2 * (M * (N : ℝ)^3) := by
      calc
        _ = 2 * ((E side).n : ℝ) := by simp [AxisIndex, Fintype.card_prod, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [Fintype.card_fin] using hFrame.1)
          zero_le_two
    have hSize : 2 * ‖grazingQuadratureVector ((E side).coefficients s)‖ * Real.sqrt cap ≤ D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAmp zero_le_two) (Real.sqrt_nonneg _)
    have hFloor : (⌊cap⌋₊ : ℝ) ≤ cap := Nat.floor_le hCap
    have hWeyl : StationWeylCost (originalSectors x) R Q costWeyl := by
      apply hCost.mono
      dsimp only [costWeyl]
      gcongr
    have hMatrix : StationMatrixOn R g (coeff s • Q) := by
      intro D₀ _ hAxes
      exact (stationCopyGrazing (hV side s) hCut hLinear R D₀ hAxes).smul_right _
    have hNorm' : ‖coeff s • Q‖ ≤ pulse * D := by
      rw [norm_smul]
      exact mul_le_mul (hCoeff s) (hNorm.trans hSize) (norm_nonneg _) hPulse₀
    have hWeyl' : StationWeylCost (originalSectors x) R (coeff s • Q) (pulse * costWeyl) :=
      (hWeyl.smul (coeff s)).mono (mul_le_mul_of_nonneg_right (hCoeff s) hWeyl₀)
    rw [hCommand]
    refine ⟨hWeyl'.mono ?_, (hCopy W (.inr i) hFrame' hMatrix hWeyl').mono ?_⟩
    · rw [hRate]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg zero_le_two hD₀)) hPulse₀
    · calc
        _ ≤ 4 * ε N * (2 * (pulse * D) + pulse * costWeyl) := by gcongr
        _ = _ := by rw [hRate]; ring
  have hEst (s : ℝ) :
      StationWeylCost (originalSectors x) R (R.left.pull (G s)) rate ∧
      StationColumnChange x R ((W.common.install R).left.pull (R.left.pull (G s)))
        (((W.own (.inr i)).install R).left.pull (R.left.pull (G s))) (4 * ε N * rate) := by
    by_cases hDate : s ∈ J₀ false ∪ J₀ true
    · rcases hDate with hDate | hDate
      · exact hActive false s hDate
      · exact hActive true s hDate
    · have hZero : A.h s = 0 := image_eq_zero_of_notMem_tsupport (fun h => hDate (hSupport h))
      have hG : G s = 0 := by simp [G, stationGrazingCommand, hZero]
      have hZeroCost : StationWeylCost (originalSectors x) R (0 : Op Y) 0 := by
        simpa only [zero_smul, norm_zero, zero_mul] using
          (StationWeylCost.one (originalSectors x) R).smul (0 : ℂ)
      simp only [hG, map_zero]
      exact ⟨hZeroCost.mono hRate₀, (StationColumnChange.of_eq x R 0).mono hDelta₀⟩
  obtain ⟨hCost, hChange⟩ := stationPilotEvolution W.common (W.own (.inr i)) R G U hU hBound
    hRate₀ hDelta₀ (fun s _ => (hEst s).1) (fun s _ => (hEst s).2) t ht
  have hChangeCost : (t-A.start) * (4 * ε N * rate) * (1 + (t-A.start)*rate) =
      4 * ε N * cost * (1 + cost) := by
    dsimp only [cost]
    ring
  rw [hChangeCost] at hChange
  exact ⟨hCost, hChange⟩

end QG.Scalar.Measurements.Stations
