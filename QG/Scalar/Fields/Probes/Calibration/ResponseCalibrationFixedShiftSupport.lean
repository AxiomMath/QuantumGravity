import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleBandSupport
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMiddleCountCuts

/-! The installed row changes each annular count by the same fixed shift on every matrix element. -/

noncomputable section
set_option quotPrecheck false
open MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition FittedTaylorWickSymmetry

variable {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)

local notation "inN" => Fintype.card (TrialPositiveSlots ε) + 1
local notation "outN" => Fintype.card (TrialNegativeSlots ε) + 1
local notation "ω" => responseCalibrationInstalledSlots ε

/-- The ordered middle leg index in the original annular partition. -/
def responseCalibrationMiddleIndex (i : Fin 5) : Index j :=
  Fin.cases B.2.1 (Fin.cases B.2.1 B.2.2) i

private theorem middleIndex_radius (i : Fin 5) :
    radius (responseCalibrationMiddleIndex B i) =
      responseCalibrationFiveScales (radius B.2.1) (radius ∘ B.2.2) i := by
  fin_cases i <;> rfl

/-- Active multiplicities are independent of the sector and the centre. -/
def responseCalibrationActiveMultiplicity {k : ℕ} (P : Fin k → Index j) (a : Index j) : ℕ :=
  (Finset.univ.filter fun i => P i = a).card

private theorem activeBands_count (a : Index j) {k : ℕ} (P : Fin k → Index j)
    (p : Shell k) (hp : ∀ i, p i ∈ annulus (P i)) :
    (relativeEntry_countBandNumber (annulus a) (annulus_measurable a)).value k p =
      (responseCalibrationActiveMultiplicity P a : ℝ) := by
  have h (i : Fin k) : p i ∈ annulus a ↔ P i = a := by
    constructor
    · intro ha
      by_contra hne
      exact Set.disjoint_left.mp (annulus_pairwise_disjoint j hne) (hp i) ha
    · intro h
      exact h ▸ hp i
  simp only [relativeEntry_countBandNumber, h, responseCalibrationActiveMultiplicity,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem raw_sharpBand {H : Hilbert} (S : Sectors H) {p m : ℕ}
    {A : Set Space3} (hA : MeasurableSet A) (n : ℕ) (x : H.E)
    (hx : ((relativeEntry_countBandNumber A hA).spectral S).P {(n : ℝ)} x = x) :
    ∀ᵐ w : Modes p × Modes m ∂(dm p).prod (dm m),
      raw (S.wave (p+m) x) w.1 w.2 ≠ 0 →
        (relativeEntry_countBandNumber A hA).value p w.1.1 +
          (relativeEntry_countBandNumber A hA).value m w.2.1 = n := by
  let N := relativeEntry_countBandNumber A hA
  have hw := N.spectral_event S {(n : ℝ)} (measurableSet_singleton _) (p+m) x
  rw [hx] at hw
  filter_upwards [ae_join (d := p) (n := m) hw] with w hw
  intro hn
  have hVal : N.value (p+m) (Removal.join w.1 w.2).1 ∈ ({(n : ℝ)} : Set ℝ) := by
    by_contra h
    rw [ite_eq_right h] at hw
    exact hn (by simp only [raw, hw, Pi.zero_apply, mul_zero])
  simpa only [mem_singleton_iff, N, relativeEntry_countBandNumber, Removal.join,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right] using hVal

/-- Off the literal change of ordered slot multiplicities, the installed
middle matrix element vanishes. All spectator variables are shared. -/
theorem installedPositionMiddle_offCountShift (c : Constants) (L r : ℝ)
    {H : Hilbert} (S : Sectors H) (m : ℕ) (mark : Fin 5 → Option Bool) (b : Space3)
    (a : Index j) (nx ny : ℕ) (x y : H.E)
    (hx : ((relativeEntry_countBandNumber (annulus a) (annulus_measurable a)).spectral S).P {(nx : ℝ)} x = x)
    (hy : ((relativeEntry_countBandNumber (annulus a) (annulus_measurable a)).spectral S).P {(ny : ℝ)} y = y)
    (hShift : nx + responseCalibrationActiveMultiplicity
        (fun (i : Fin outN) => responseCalibrationMiddleIndex B (ω (.inl i))) a ≠
      ny + responseCalibrationActiveMultiplicity
        (fun (i : Fin inN) => responseCalibrationMiddleIndex B (ω (.inr i))) a) :
    installedPositionMiddleForm c B L r ε S m mark b x y = 0 := by
  let P (i : Fin inN) := responseCalibrationMiddleIndex B (ω (.inr i))
  let Q (i : Fin outN) := responseCalibrationMiddleIndex B (ω (.inl i))
  let N := relativeEntry_countBandNumber (annulus a) (annulus_measurable a)
  let V := responseCalibrationMiddleBandSupport
    (responseCalibrationFiveScales (radius B.2.1) (radius ∘ B.2.2)) ω
  let K := installedPositionMiddleKernel c B L r ε mark b
  have hK (u : Modes outN × Modes inN) (hu : u ∉ V) : K u.1 u.2 = 0 :=
    responseCalibration_positionMiddleKernel_supported c j (dyadicCut 0).rho step (patch L)
      r (radius B.2.1) (radius ∘ B.2.2) ω mark b u hu
  have hQMP₁ : QuasiMeasurePreserving (fun z : ResponseCalibrationMiddleModes inN outN m => (z.1.1,z.2))
      (responseCalibrationMiddleMeasure inN outN m) ((dm outN).prod (dm m)) :=
    QuasiMeasurePreserving.prodMap quasiMeasurePreserving_fst (MeasurePreserving.id (dm m)).quasiMeasurePreserving
  have hQMP₂ : QuasiMeasurePreserving (fun z : ResponseCalibrationMiddleModes inN outN m => (z.1.2,z.2))
      (responseCalibrationMiddleMeasure inN outN m) ((dm inN).prod (dm m)) :=
    QuasiMeasurePreserving.prodMap quasiMeasurePreserving_snd (MeasurePreserving.id (dm m)).quasiMeasurePreserving
  unfold installedPositionMiddleForm
  rw [← integral_zero (μ := responseCalibrationMiddleMeasure inN outN m) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [hQMP₁.ae (raw_sharpBand S (p := outN) (m := m) (annulus_measurable a) ny y hy),
    hQMP₂.ae (raw_sharpBand S (p := inN) (m := m) (annulus_measurable a) nx x hx)] with z hY hX
  by_cases hz : z.1 ∈ V
  · by_cases hX₀ : raw (S.wave (inN+m) x) z.1.2 z.2 = 0
    · simp [hX₀]
    by_cases hY₀ : raw (S.wave (outN+m) y) z.1.1 z.2 = 0
    · simp [hY₀]
    exfalso
    change (∀ i, z.1.1.1 i ∈ responseCalibrationBand
      (responseCalibrationFiveScales (radius B.2.1) (radius ∘ B.2.2) (ω (.inl i)))) ∧
      (∀ i, z.1.2.1 i ∈ responseCalibrationBand
      (responseCalibrationFiveScales (radius B.2.1) (radius ∘ B.2.2) (ω (.inr i)))) at hz
    have h₁ : N.value outN z.1.1.1 = (responseCalibrationActiveMultiplicity Q a : ℝ) :=
      activeBands_count a Q z.1.1.1 fun i => by
        change z.1.1.1 i ∈ responseCalibrationBand (radius (responseCalibrationMiddleIndex B (ω (.inl i))))
        rw [middleIndex_radius]
        exact hz.1 i
    have h₂ : N.value inN z.1.2.1 = (responseCalibrationActiveMultiplicity P a : ℝ) :=
      activeBands_count a P z.1.2.1 fun i => by
        change z.1.2.1 i ∈ responseCalibrationBand (radius (responseCalibrationMiddleIndex B (ω (.inr i))))
        rw [middleIndex_radius]
        exact hz.2 i
    have hEq : (nx : ℝ) + responseCalibrationActiveMultiplicity Q a =
        (ny : ℝ) + responseCalibrationActiveMultiplicity P a := by
      have hy' : N.value outN z.1.1.1 + N.value m z.2.1 = ny := hY hY₀
      have hx' : N.value inN z.1.2.1 + N.value m z.2.1 = nx := hX hX₀
      linarith only [hx', hy', h₁, h₂]
    exact hShift (by exact_mod_cast hEq)
  · simp only [show installedPositionMiddleKernel c B L r ε mark b z.1.1 z.1.2 = 0 from hK z.1 hz,
      zero_mul]

end QG.Scalar.Scattering.ParticleCalibration
