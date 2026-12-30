import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledPolarizedCoefficient
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawSlice
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledEndpointCut
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedRow
import QG.Boson.Removal.Pair.Lift

/-! Transport the exact divided signed coefficient inside the full raw row. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition Canonical.RadialDelay Canonical.BH.RegularFlow QG.Spectral
open private trialAnnularSectorEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
open QG.Scalar.Geometry.Dirichlet
open private castModes castModes_preserving from QG.Boson.Removal.Pair.Lift
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase

private theorem castModes_apply {p n : ℕ} (h : p = n) (u : Modes p) :
    castModes h u = (u.1 ∘ Fin.cast h.symm, u.2 ∘ Fin.cast h.symm) := by
  subst n
  rfl

private theorem raw_castModes {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) {p n m : ℕ}
    (h : p = n) (w : H.E) (u : Modes p) (z : Modes m) :
    raw (F.wave (n+m) w) (castModes h u) z = raw (F.wave (p+m) w) u z := by
  subst n
  rfl

variable {c : Constants} {j : ℕ} (B : Assignment j) {L : ℝ} (hL : 0 < L)
    (e : {e // e ∈ terms c B}) (x : Realized c)

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

/-- The selected scattering slice is a scalar multiple of the field signed position
integral evaluated on the two original count-projected Fock endpoints. -/
theorem einsteinKernel_slice_polarizedMatrix (d : ℕ) :
    ∃ a : ℝ, (a = 0 ∨ ∃ n : ℕ, a = (1/2 : ℝ)^n) ∧
      ∀ (s q : ℕ) (v w : x.H.E),
        let V := unitBand_measurable j
        let u := trialAnnularProjection x.F V (s+(i+2)) q v
        let t := trialAnnularProjection x.F V (s+(o+2)) q w
        let K := installedPolarizedKernel c B L ((2 : ℝ)^d) e.val.1
        ⟪w, (einsteinKernel c B hL e).slice x d (s,q) v⟫_ℂ =
          (a : ℂ) * ∫ b, ∫ p : ResponseCalibrationRowModes (i+1) (o+1) (s+q),
            K b p.1.1 p.1.2 * conj (raw (x.F.wave (1+(o+1)+(s+q)) t) p.1.1 p.2) *
              raw (x.F.wave (1+(i+1)+(s+q)) u) p.1.2 p.2
            ∂responseCalibrationRowMeasure (i+1) (o+1) (s+q) := by
  obtain ⟨a, ha, hCoeff⟩ := einsteinRawPositionKernel_eq_polarized c B L ((2 : ℝ)^d) e
  refine ⟨a, ha, fun s q v w => ?_⟩
  intro V u t K
  let ho : o+2 = 1+(o+1) := by omega
  let hi : i+2 = 1+(i+1) := by omega
  let M := ((castModes ho).prodCongr (castModes hi)).prodCongr (MeasurableEquiv.refl (Modes (s+q)))
  have hM : MeasurePreserving M (((dm (o+2)).prod (dm (i+2))).prod (dm (s+q)))
      (responseCalibrationRowMeasure (i+1) (o+1) (s+q)) :=
    ((castModes_preserving ho).prod (castModes_preserving hi)).prod (MeasurePreserving.id _)
  have hOut (p : Modes (o+2)) : castModes ho p = responseCalibrationInstalledOut e.val.1 p :=
    castModes_apply ho p
  have hIn (p : Modes (i+2)) : castModes hi p = responseCalibrationInstalledIn e.val.1 p :=
    castModes_apply hi p
  rw [einsteinKernel_slice_rawPosition_projected B e hL x d s q v w, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  dsimp only
  rw [← hM.integral_comp', ← integral_const_mul, ← integral_const_mul]

  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change (↑((((2 : ℝ)^d)^7)) : ℂ)⁻¹ *
      (einsteinRawPositionKernel B (L := L) e b p.1.1 p.1.2 *
        conj (raw (x.F.wave (o+2+(s+q)) t) p.1.1 p.2) *
        raw (x.F.wave (i+2+(s+q)) u) p.1.2 p.2) =
    (a : ℂ) * (K b (castModes ho p.1.1) (castModes hi p.1.2) *
      conj (raw (x.F.wave (1+(o+1)+(s+q)) t) (castModes ho p.1.1) p.2) *
      raw (x.F.wave (1+(i+1)+(s+q)) u) (castModes hi p.1.2) p.2)
  rw [raw_castModes, raw_castModes, hOut, hIn, Complex.ofReal_pow]
  simp only [← mul_assoc, hCoeff, K]

private theorem annularProjection_rowCut {V : Set Space3} (hV : MeasurableSet V) (p q : ℕ)
    (r D : ℝ) (v : x.H.E) :
    let C := trialAnnularProjection x.F hV p q
    let P := responseCalibrationRowCut (fockCoordinates x.F) c r D
    C (P v) = P (C v) := by
  intro C P
  let F := (fockCoordinates x.F).fock (c.hbar/r)
  let g := ind (Icc (0 : ℝ) D)
  have hcut (w : x.H.E) : P w = F.energy.bounded g w := by
    rw [show P = F.energy.P (Icc 0 D) from rfl, boundedInd _ measurableSet_Icc]
  apply wave_extensionality x.F
  intro n
  have h₁ := fock_energy_bounded_wave F (indBB (s := Icc (0 : ℝ) D) measurableSet_Icc) n v
  have h₂ := fock_energy_bounded_wave F (indBB (s := Icc (0 : ℝ) D) measurableSet_Icc) n (C v)
  filter_upwards [trialAnnularProjection_wave x.F hV p q n (P v),
    trialAnnularProjection_wave x.F hV p q n v, h₁, h₂] with k h₃ h₄ h₁ h₂
  change x.F.wave n (F.energy.bounded g v) k = _ at h₁
  change x.F.wave n (F.energy.bounded g (C v)) k = _ at h₂
  rw [h₃, hcut (C v), h₂]
  change (trialAnnularSectorEvent V p q n).indicator (x.F.wave n (P v)) k =
    g (freeTotal (c.hbar/r) k).1 • x.F.wave n (C v) k
  rw [h₄]
  by_cases hk : k ∈ trialAnnularSectorEvent V p q n
  · rw [indicator_of_mem hk, indicator_of_mem hk, hcut v, h₁]
    rfl
  · rw [indicator_of_notMem hk, indicator_of_notMem hk, smul_zero]

/-- With the laboratory energy cut and the original gate, the selected slice evaluates the
unmarked polarized row on its two original count sectors. The scalar is the selected list
occurrence's weight. -/
theorem einsteinKernel_gatedSlice_polarizedRow (W : Windows) (start cap D : ℝ) (d : ℕ) :
    ∃ a : ℝ, (a = 0 ∨ ∃ n : ℕ, a = (1/2 : ℝ)^n) ∧
      ∀ (s q : ℕ) (v w : x.H.E),
        let r := (2 : ℝ)^d
        let V := unitBand_measurable j
        let C (p : ℕ) := trialAnnularProjection x.F V (s+(p+2)) q
        let P := x.F.energy.P (Icc 0 D)
        let G := gated x W start cap d
        ⟪G (P w), (einsteinKernel c B hL e).slice x d (s,q) (G (P v))⟫_ℂ =
          (a : ℂ) * responseCalibrationPolarizedRow (m := s+q) (fockCoordinates x.F) c j
            (dyadicCut 0).rho step (patch L) r (radius B.1) (radius B.2.1) D (unitBand j)
            (radius ∘ B.2.2) (responseCalibrationInstalledSlots e.val.1) (fun _ => none)
            (C i (G v)) (C o (G w)) := by
  obtain ⟨a, ha, hMatrix⟩ := einsteinKernel_slice_polarizedMatrix B hL e x d
  refine ⟨a, ha, fun s q v w => ?_⟩
  intro r V C P G
  rw [hMatrix s q (G (P v)) (G (P w))]
  have hGate (z : x.H.E) : G (P z) =
      responseCalibrationRowCut (fockCoordinates x.F) c r D (G z) :=
    responseCalibration_gatedRowCut x W start cap D d z
  change _ = (a : ℂ) * responseCalibrationPositionRow (m := s+q) (fockCoordinates x.F) c r D
    (responseCalibrationInstalledSlots e.val.1) (installedPolarizedKernel c B L r e.val.1) none
    (C i (G v)) (C o (G w))
  rw [responseCalibration_positionRow_cut]
  simp_rw [hGate, annularProjection_rowCut x V]
  rfl

/-- Replacing each selected slice by its signed field row preserves the original count
series and its paired conjugate in the laboratory gate. -/
theorem einsteinKernel_gatedEntry_hasSum_polarizedRow (W : Windows) (start cap D : ℝ) (d : ℕ)
    (hl : Late c W d) (B : Assignment (W.stage (2^d))) (e : {e // e ∈ terms c B})
    (v w : x.H.E) :
    ∃ a : ℝ, (a = 0 ∨ ∃ n : ℕ, a = (1/2 : ℝ)^n) ∧
      let r := (2 : ℝ)^d
      let G := gated x W start cap d
      let P := x.F.energy.P (Icc 0 D)
      let C (s p q : ℕ) := trialAnnularProjection x.F (unitBand_measurable (W.stage r)) (s+(p+2)) q
      let row (s q : ℕ) (u t : x.H.E) :=
        responseCalibrationPolarizedRow (m := s+q) (fockCoordinates x.F) c (W.stage r)
          (dyadicCut 0).rho step (patch L) r (radius B.1) (radius B.2.1) D (unitBand (W.stage r))
          (radius ∘ B.2.2) (responseCalibrationInstalledSlots e.val.1) (fun _ => none)
          (C s (Fintype.card (TrialPositiveSlots e.val.1)) q (G u))
          (C s (Fintype.card (TrialNegativeSlots e.val.1)) q (G t))
      HasSum (fun z : ℕ × ℕ => ((r^2 : ℝ) : ℂ) *
        ((a : ℂ) * row z.1 z.2 v w + conj ((a : ℂ) * row z.1 z.2 w v)))
        ⟪P w, (einsteinKernel c B hL e).entry x W start cap d (P v)⟫_ℂ := by
  obtain ⟨a, ha, hSlice⟩ := einsteinKernel_gatedSlice_polarizedRow B hL e x W start cap D d
  refine ⟨a, ha, ?_⟩
  intro r G P C row
  refine ((einsteinKernel c B hL e).entry_hasSum x W start cap d hl (P v) (P w)).congr_fun fun z => ?_
  rw [hSlice z.1 z.2 v w, hSlice z.1 z.2 w v]

end QG.Scalar.Scattering.ParticleCalibration
