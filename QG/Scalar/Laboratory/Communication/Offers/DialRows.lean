import QG.Scalar.Laboratory.Communication.Offers.ScaledRows
import QG.Scalar.Laboratory.Controls.LabComparedDial
import QG.Scalar.Laboratory.Dials.LabCircleOpening

/-! Every dated ordinary meter row acts on the multiplicity space of
the same full clock ladder. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.DialRows

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing Canonical.InstalledSupply
open QG.Scalar.Laboratory
open private labDisplacements_commute from QG.Scalar.Laboratory.Controls.LabComparedDial
open private labOpeningAngle_trig_boundedBorel from QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {n : ℕ} {scale : ℝ}

theorem meterWriter_rows_commute_displacement (M : MeterWriter x.H) (P : Pilot ι)
    (hAxes : ∀ i U, MeasurableSet U → M.meter.P {y | y i ∈ U} = (w.freeΦ (A.q (P i))).P U)
    (p : (ι → ℕ) → (ι → ℕ)) (hWrite : ∀ a v, M.write (D.V a v) = D.V (p a) v)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    {f : Amp} (hf : Amplitude f) (hOrth : ∀ i, pairAmp f (A.q i) = 0 ∧ pairAmp f (A.p i) = 0)
    {R : Op x.H} (hR : R ∈ M.rows n scale) :
    Commute (unitaryOp (S.displacement f)) R := by
  let U := S.displacement f
  let Q := unitaryOp U
  have hq (i : ι) := Fields.field_ordinary x a S b hx w (A.skew.1 i).1
  have hp (i : ι) := Fields.field_ordinary x a S b hx w (A.skew.1 i).2
  have hLines (i : ι) (s : ℝ) : Commute Q (unitaryOp (S.displacement (s • A.q i))) ∧
      Commute Q (unitaryOp (S.displacement (s • A.p i))) := by
    have line (g : Amp) (hg : Amplitude g) (h : pairAmp f g = 0) :
        Commute Q (unitaryOp (S.displacement (s • g))) := by
      apply labDisplacements_commute S hf (amplitude_smul (s : ℂ) hg)
      rw [pair_smul_right, h, mul_zero]
    exact ⟨line _ (A.skew.1 i).1 (hOrth i).1, line _ (A.skew.1 i).2 (hOrth i).2⟩
  obtain ⟨Q₀, hQ₀⟩ := labOrdinary_spectator_of_lines D Q hq hp hLines
  have hW : Commute Q M.write.toContinuousLinearMap := by
    apply onTotal (labColumnTotal D.toColumns)
    rintro ⟨i, v⟩
    change Q (M.write (D.V i v)) = M.write (Q (D.V i v))
    rw [hWrite, hQ₀, hQ₀, hWrite]
  have hM (i : Fin 10) (E : Set ℝ) (hE : MeasurableSet E) : Commute Q (M.meter.P {y | y i ∈ E}) := by
    rw [hAxes i E hE, ← boundedInd _ hE]
    apply labSpectral_commutes_of_laws _ U _ (indBB hE)
    apply Fields.stone_law (hq (P i)) (hq (P i)) U
    intro s v
    exact (DFunLike.congr_fun (hLines (P i) s).1.eq v).symm
  rcases hR with rfl | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
  · exact Commute.zero_right Q
  · exact hW.mul_right (labJointMeter_commutes M.meter U hM
      (labOpeningAngle_trig_boundedBorel n scale M.tag t Real.sin Real.continuous_sin Real.abs_sin_le_one))
  · exact labJointMeter_commutes M.meter U hM
      (labOpeningAngle_trig_boundedBorel n scale M.tag t Real.cos Real.continuous_cos Real.abs_cos_le_one)

variable {r m : ℕ}

omit [Fintype ι] in
/-- Orthogonality to both working quadratures reduces the clock lines to
the displacement commutant of the full ordinary working frame. -/
theorem clock_spectator_of_displacements
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (F : Canonical.Spares.Frame D m) (B : Canonical.Timing.DialBank x r) (hB : Canonical.Spares.disjointClock F B)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    {R : Op x.H}
    (hR : ∀ f, Amplitude f → (∀ i, pairAmp f (A.q i) = 0 ∧ pairAmp f (A.p i) = 0) →
      Commute (unitaryOp (S.displacement f)) R) :
    ∃ R₀ : Op T.rem, ∀ a v, R (T.V a v) = T.V a (R₀ v) := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  have hCross := dialWorking_pair_eq_zero F B hB
  obtain ⟨G, hGq, hGp⟩ := Fields.oscillatorFrame a S b hx w (clockAmp_shift B)
  let O : Ordinary G := ⟨T, by
    intro i j v
    simpa only [hGq, hGp, Function.comp_apply, LinearIsometryEquiv.coe_refl, id_eq] using hL i j v⟩
  have hQ (i : Clock r) := Fields.field_ordinary x a S b hx w (G.skew.1 i).1
  have hP (i : Clock r) := Fields.field_ordinary x a S b hx w (G.skew.1 i).2
  have cross (j : Clock r) (d : ℂ) (i : ι) :
      pairAmp (d • clockAmp B j) (A.q i) = 0 ∧ pairAmp (d • clockAmp B j) (A.p i) = 0 := by
    simp only [pair_smul_left, (hCross j i).1, (hCross j i).2, mul_zero, and_self]
  apply labOrdinary_spectator_of_lines O R hQ hP
  intro j s
  constructor <;> apply Commute.symm
  · apply hR _ (amplitude_smul (s : ℂ) (G.skew.1 j).1)
    intro i
    rw [hGq]
    change pairAmp ((s : ℂ) • modeQ (clockAmp B j)) (A.q i) = 0 ∧
      pairAmp ((s : ℂ) • modeQ (clockAmp B j)) (A.p i) = 0
    simpa only [modeQ, smul_smul] using cross j ((s : ℂ) * (Complex.I / Real.sqrt 2)) i
  · apply hR _ (amplitude_smul (s : ℂ) (G.skew.1 j).2)
    intro i
    rw [hGp]
    change pairAmp ((s : ℂ) • modeP (clockAmp B j)) (A.q i) = 0 ∧
      pairAmp ((s : ℂ) • modeP (clockAmp B j)) (A.p i) = 0
    simpa only [modeP, smul_smul] using cross j ((s : ℂ) * (-(Real.sqrt 2 : ℂ)⁻¹)) i

end QG.Scalar.Measurements.Laboratory.DialRows
