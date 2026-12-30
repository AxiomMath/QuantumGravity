import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationSelectedMatrix

/-! Use the signed row identity in the bounded energy commutator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition Canonical.RadialDelay Canonical.BH.RegularFlow QG.Spectral
open QG.Scalar.Geometry.Dirichlet
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private trialAnnularSectorEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections

private theorem annularProjection_rowEnergy {c : Constants} (x : Realized c)
    {V : Set Space3} (hV : MeasurableSet V) (p q : ℕ) (r : ℝ) {D : ℝ}
    (hD : 0 ≤ D) (v : x.H.E) :
    let C := trialAnnularProjection x.F hV p q
    let E := responseCalibrationRowEnergy (fockCoordinates x.F) c r D
    C (E v) = E (C v) := by
  intro C E
  let F := (fockCoordinates x.F).fock (c.hbar/r)
  have hf := responseCalibration_rowEnergySymbol_borel hD
  apply wave_extensionality x.F
  intro n
  filter_upwards [trialAnnularProjection_wave x.F hV p q n (E v),
    trialAnnularProjection_wave x.F hV p q n v, fock_energy_bounded_wave F hf n v,
    fock_energy_bounded_wave F hf n (C v)] with k h₁ h₂ h₃ h₄
  change x.F.wave n (E v) k = _ at h₃
  change x.F.wave n (E (C v)) k = _ at h₄
  rw [h₁, h₄]
  change (trialAnnularSectorEvent V p q n).indicator (x.F.wave n (E v)) k = _ • x.F.wave n (C v) k
  rw [h₂]
  by_cases hk : k ∈ trialAnnularSectorEvent V p q n
  · rw [indicator_of_mem hk, indicator_of_mem hk, h₃]
    rfl
  · rw [indicator_of_notMem hk, indicator_of_notMem hk, smul_zero]

variable {c : Constants} {j : ℕ} (B : Assignment j) {L : ℝ} (hL : 0 < L)
    (e : {e // e ∈ terms c B}) (x : Realized c)

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

/-- After the original laboratory energy cuts, the selected scattering slice commutator has
the seven signed field marks, with its original scalar and the common spectator list. The
analytic row bounds are the existing hypothesis of the polarized shell commutator. -/
theorem einsteinKernel_gatedSlice_selectedCommutator (W : Windows) (start cap : ℝ) {D : ℝ}
    (hD : 0 ≤ D) (d : ℕ) :
    let a := responseCalibrationSelectedWeight c B e
      ∀ (s q : ℕ) {C₀ : ℝ},
        let r := (2 : ℝ)^d
        let S := fockCoordinates x.F
        let ω := responseCalibrationInstalledSlots e.val.1
        let K := installedPolarizedKernel c B L r e.val.1
        let E := x.F.energy.bounded (responseCalibrationRowEnergySymbol D)
        let P := x.F.energy.P (Icc 0 D)
        let G := gated x W start cap d
        let C (p : ℕ) := trialAnnularProjection x.F (unitBand_measurable j) (s+(p+2)) q
        ResponseCalibrationPositionRowBounds (m := s+q) S c r D ω K C₀ →
        ∀ v w : x.H.E,
          ((r^2 : ℝ) : ℂ) *
            (⟪G (P (E w)), (einsteinKernel c B hL e).slice x d (s,q) (G (P v))⟫_ℂ -
              ⟪G (P w), (einsteinKernel c B hL e).slice x d (s,q) (G (P (E v)))⟫_ℂ) =
            (a : ℂ) * (r : ℂ) * ∑ k : ResponseCalibrationSevenSlots,
              responseCalibrationPolarizedRow (m := s+q) S c j (dyadicCut 0).rho step
                (patch L) r (radius B.1) (radius B.2.1) D (unitBand j) (radius ∘ B.2.2) ω
                (responseCalibrationSevenMark (responseCalibrationRowSigns ω) k)
                (C i (G v)) (C o (G w)) := by
  have hSlice := einsteinKernel_gatedSlice_selectedRow B hL e x W start cap D d
  intro a
  refine fun s q C₀ => ?_
  intro r S ω K E P G C hK v w
  let F := responseCalibrationRowEnergy S c r D
  let A := responseCalibrationLocalShell S c r D ω K hK
  let R := responseCalibrationPolarizedRow (m := s+q) S c j (dyadicCut 0).rho step
    (patch L) r (radius B.1) (radius B.2.1) D (unitBand j) (radius ∘ B.2.2) ω
  have hMove (p : ℕ) (u : x.H.E) : C p (G (E u)) = F (C p (G u)) := by
    have hg : G (E u) = F (G u) := responseCalibration_gatedRowEnergy x W start cap d hD u
    rw [hg]
    exact annularProjection_rowEnergy x (unitBand_measurable j) (s+(p+2)) q r hD (G u)
  have hA (u t : x.H.E) : ⟪t, A u⟫_ℂ = ((r^2 : ℝ) : ℂ) * R (fun _ => none) u t := by
    exact responseCalibration_localShell_inner S c r D ω K hK u t
  have hMatrix (u t : x.H.E) :
      ⟪t, A u⟫_ℂ = ((r^2 : ℝ) : ℂ) * ∫ b, ∫ p : ResponseCalibrationRowModes (i+1) (o+1) (s+q),
        K b p.1.1 p.1.2 *
          conj (raw (S.wave (1+(o+1)+(s+q)) (responseCalibrationRowCut S c r D t)) p.1.1 p.2) *
          raw (S.wave (1+(i+1)+(s+q)) (responseCalibrationRowCut S c r D u)) p.1.2 p.2
        ∂responseCalibrationRowMeasure (i+1) (o+1) (s+q) := by
    rw [hA]
    exact congrArg (((r^2 : ℝ) : ℂ) * ·) (responseCalibration_positionRow_cut S c r D ω K u t)
  have hComm := responseCalibration_polarizedShell_commutator_of_matrix (m := s+q) S c j
    (dyadicCut 0).rho step (patch L) r (radius B.1) (radius B.2.1) D (unitBand j) (radius ∘ B.2.2)
    ω hK hD (by dsimp [r]; positivity) A hMatrix (C i (G v)) (C o (G w))
  have hF : F.adjoint = F := responseCalibration_rowEnergy_adjoint S c r hD
  change ⟪C o (G w), F (A (C i (G v))) - A (F (C i (G v)))⟫_ℂ = _ at hComm
  rw [inner_sub_right, ← F.adjoint_inner_left, hF, hA, hA] at hComm
  have hLeft := hSlice s q v (E w)
  have hRight := hSlice s q (E v) w
  change ⟪G (P (E w)), (einsteinKernel c B hL e).slice x d (s,q) (G (P v))⟫_ℂ =
    (a : ℂ) * R (fun _ => none) (C i (G v)) (C o (G (E w))) at hLeft
  change ⟪G (P w), (einsteinKernel c B hL e).slice x d (s,q) (G (P (E v)))⟫_ℂ =
    (a : ℂ) * R (fun _ => none) (C i (G (E v))) (C o (G w)) at hRight
  rw [hLeft, hRight, hMove, hMove]
  change _ = (a : ℂ) * (r : ℂ) * ∑ k : ResponseCalibrationSevenSlots,
    R (responseCalibrationSevenMark (responseCalibrationRowSigns ω) k) (C i (G v)) (C o (G w))
  change _ = (r : ℂ) * ∑ k : ResponseCalibrationSevenSlots,
    R (responseCalibrationSevenMark (responseCalibrationRowSigns ω) k) (C i (G v)) (C o (G w)) at hComm
  linear_combination (a : ℂ) * hComm

/-- In the original sum over spectator counts, the paired contribution
is the conjugate of the reversed seven-slot difference with its minus sign. -/
theorem einsteinKernel_gatedEntry_hasSum_selectedCommutator (W : Windows) (start cap : ℝ) {D : ℝ}
    (hD : 0 ≤ D) (d : ℕ) (hl : Late c W d)
    (B : Assignment (W.stage (2^d))) (e : {e // e ∈ terms c B})
    (hBounds : ∀ s q : ℕ, ∃ C₀ : ℝ,
      ResponseCalibrationPositionRowBounds (m := s+q) (fockCoordinates x.F) c ((2 : ℝ)^d) D
        (responseCalibrationInstalledSlots e.val.1)
        (installedPolarizedKernel c B L ((2 : ℝ)^d) e.val.1) C₀)
    (v w : x.H.E) :
    let a := responseCalibrationSelectedWeight c B e
      let r := (2 : ℝ)^d
      let P := x.F.energy.P (Icc 0 D)
      let E := x.F.energy.bounded (responseCalibrationRowEnergySymbol D)
      let G := gated x W start cap d
      let ω := responseCalibrationInstalledSlots e.val.1
      let C (s p q : ℕ) := trialAnnularProjection x.F (unitBand_measurable (W.stage r)) (s+(p+2)) q
      let marked (s q : ℕ) (u t : x.H.E) :=
        (a : ℂ) * (r : ℂ) * ∑ k : ResponseCalibrationSevenSlots,
          responseCalibrationPolarizedRow (m := s+q) (fockCoordinates x.F) c (W.stage r)
            (dyadicCut 0).rho step (patch L) r (radius B.1) (radius B.2.1) D (unitBand (W.stage r))
            (radius ∘ B.2.2) ω (responseCalibrationSevenMark (responseCalibrationRowSigns ω) k)
            (C s (Fintype.card (TrialPositiveSlots e.val.1)) q (G u))
            (C s (Fintype.card (TrialNegativeSlots e.val.1)) q (G t))
      HasSum (fun z : ℕ × ℕ => marked z.1 z.2 v w - conj (marked z.1 z.2 w v))
        (⟪P (E w), (einsteinKernel c B hL e).entry x W start cap d (P v)⟫_ℂ -
          ⟪P w, (einsteinKernel c B hL e).entry x W start cap d (P (E v))⟫_ℂ) := by
  have hSlot := einsteinKernel_gatedSlice_selectedCommutator B hL e x W start cap hD d
  intro a
  refine ?_
  intro r P E G ω C marked
  let T := einsteinKernel c B hL e
  have h₁ := T.entry_hasSum x W start cap d hl (P v) (P (E w))
  have h₂ := T.entry_hasSum x W start cap d hl (P (E v)) (P w)
  refine (h₁.sub h₂).congr_fun fun z => ?_
  obtain ⟨C₀, hC₀⟩ := hBounds z.1 z.2
  have hVW : ((r^2 : ℝ) : ℂ) *
      (⟪G (P (E w)), T.slice x d z (G (P v))⟫_ℂ -
        ⟪G (P w), T.slice x d z (G (P (E v)))⟫_ℂ) = marked z.1 z.2 v w :=
    hSlot z.1 z.2 hC₀ v w
  have hWV : ((r^2 : ℝ) : ℂ) *
      (⟪G (P (E v)), T.slice x d z (G (P w))⟫_ℂ -
        ⟪G (P v), T.slice x d z (G (P (E w)))⟫_ℂ) = marked z.1 z.2 w v :=
    hSlot z.1 z.2 hC₀ w v
  rw [← hVW, ← hWV, map_mul, map_sub, Complex.conj_ofReal]
  change _ = ((r^2 : ℝ) : ℂ) *
    (⟪G (P (E w)), T.slice x d z (G (P v))⟫_ℂ + conj ⟪G (P v), T.slice x d z (G (P (E w)))⟫_ℂ) -
    ((r^2 : ℝ) : ℂ) *
      (⟪G (P w), T.slice x d z (G (P (E v)))⟫_ℂ + conj ⟪G (P (E v)), T.slice x d z (G (P w))⟫_ℂ)
  ring

end QG.Scalar.Scattering.ParticleCalibration
