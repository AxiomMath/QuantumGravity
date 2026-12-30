import QG.Scalar.Laboratory.Controls.LabJointMeter
import QG.Scalar.Laboratory.Dials.LabDialCircle
import QG.ScalarModel.LabHistory

/-! The exact compared opening rows on the supplied ordinary clock columns. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {o : Opening A} {L : Pilot ι} {W : Dials A L}
  {n : ℕ} {scale t : ℝ} {tag : ℤ}

private theorem labDisplacements_commute (S : Sectors x.H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (h : pairAmp f g = 0) :
    Commute (unitaryOp (S.displacement f)) (unitaryOp (S.displacement g)) := by
  apply ContinuousLinearMap.ext
  intro v
  change S.displacement f (S.displacement g v) = S.displacement g (S.displacement f v)
  rw [S.displacement_swap hf hg, h, Complex.zero_im, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul]

/-- Each original compared row commutes with every ordinary displacement
whose amplitude is orthogonal to both working quadratures. -/
theorem labCompared_row_commutes_displacement (E : Compared D o W n scale tag t)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    {f : Amp} (hf : Amplitude f) (hOrth : ∀ i, pairAmp f (A.q i) = 0 ∧ pairAmp f (A.p i) = 0)
    (l : ScalarModel.Lab.Letter) (flag : Flag) : Commute (unitaryOp (S.displacement f)) (E.row l flag) := by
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
  obtain ⟨R, hR⟩ := labOrdinary_spectator_of_lines D Q hq hp hLines
  have hWrite : Commute Q (E.write l).toContinuousLinearMap := by
    apply onTotal (labColumnTotal D.toColumns)
    rintro ⟨i, v⟩
    change Q (E.write l (D.V i v)) = E.write l (Q (D.V i v))
    rw [E.doubles, hR, hR, E.doubles]
  have hAxes (i : Fin 10) (s : Set ℝ) (hs : MeasurableSet s) :
      Commute Q (E.meter.P {y | y i ∈ s}) := by
    rw [E.axes i s hs, ← boundedInd _ hs]
    apply labSpectral_commutes_of_laws _ U _ (indBB hs)
    apply Fields.stone_law (hq (L i)) (hq (L i)) U
    intro s v
    exact (DFunLike.congr_fun (hLines (L i) s).1.eq v).symm
  have hα := (E.decides.1 0).continuous
  have hSin : IsBoundedBorel (fun y => (Real.sin (E.α y) : ℂ)) :=
    ⟨(Complex.continuous_ofReal.comp (Real.continuous_sin.comp hα)).measurable, 1,
      fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (E.α y)⟩
  have hCos : IsBoundedBorel (fun y => (Real.cos (E.α y) : ℂ)) :=
    ⟨(Complex.continuous_ofReal.comp (Real.continuous_cos.comp hα)).measurable, 1,
      fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (E.α y)⟩
  cases flag with
  | none => exact hWrite.mul_right (labJointMeter_commutes E.meter U hAxes hSin)
  | some k =>
    by_cases hk : k = l
    · rw [Compared.row, ite_eq_left hk]
      exact labJointMeter_commutes E.meter U hAxes hCos
    · rw [Compared.row, ite_eq_right hk]
      exact Commute.zero_right Q

variable {r m : ℕ}

/-- Each compared row acts by one bounded map on the untouched factor of
every occupation column of the supplied ordinary dial ladders. -/
theorem dialCompared_row_spectator (E : Compared D o W n scale tag t)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (F : Canonical.Spares.Frame D m) (B : Canonical.Timing.DialBank x r)
    (hB : Canonical.Spares.disjointClock F B) (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (l : ScalarModel.Lab.Letter) (flag : Flag) :
    ∃ R₀ : Op T.rem, ∀ a z, E.row l flag (T.V a z) = T.V a (R₀ z) := by
  let _ : Finite Canonical.Timing.Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  have hCross := dialWorking_pair_eq_zero F B hB
  have hShift := clockAmp_shift B
  obtain ⟨G, hGq, hGp⟩ := Fields.oscillatorFrame a S b hx w hShift
  let O : Ordinary G := ⟨T, by
    intro i a v
    simpa only [hGq, hGp, Function.comp_apply, LinearIsometryEquiv.coe_refl, id_eq] using hL i a v⟩
  have hQ (i : Clock r) := Fields.field_ordinary x a S b hx w (G.skew.1 i).1
  have hP (i : Clock r) := Fields.field_ordinary x a S b hx w (G.skew.1 i).2
  have cross (j : Clock r) (d : ℂ) (i : ι) :
      pairAmp (d • clockAmp B j) (A.q i) = 0 ∧ pairAmp (d • clockAmp B j) (A.p i) = 0 := by
    simp only [pair_smul_left, (hCross j i).1, (hCross j i).2, mul_zero, and_self]
  apply labOrdinary_spectator_of_lines O (E.row l flag) hQ hP
  intro j s
  constructor <;> apply Commute.symm
  · apply labCompared_row_commutes_displacement E a S b hx
      (amplitude_smul (s : ℂ) (G.skew.1 j).1)
    intro i
    rw [hGq]
    change pairAmp ((s : ℂ) • modeQ (clockAmp B j)) (A.q i) = 0 ∧
      pairAmp ((s : ℂ) • modeQ (clockAmp B j)) (A.p i) = 0
    simpa only [modeQ, smul_smul] using cross j ((s : ℂ) * (Complex.I / Real.sqrt 2)) i
  · apply labCompared_row_commutes_displacement E a S b hx
      (amplitude_smul (s : ℂ) (G.skew.1 j).2)
    intro i
    rw [hGp]
    change pairAmp ((s : ℂ) • modeP (clockAmp B j)) (A.q i) = 0 ∧
      pairAmp ((s : ℂ) • modeP (clockAmp B j)) (A.p i) = 0
    simpa only [modeP, smul_smul] using cross j ((s : ℂ) * (-(Real.sqrt 2 : ℂ)⁻¹)) i

/-- A bounded map acting by the same spectator on all columns commutes
with every full column-to-column operator. -/
theorem labColumns_intertwiner_commutes {H : Hilbert} {α : Type} (T : Columns H α)
    {R : Op H} {R₀ : Op T.rem} (hR : ∀ i v, R (T.V i v) = T.V i (R₀ v)) (a b : α) :
    Commute R ((T.V b).toContinuousLinearMap.comp (T.V a).toContinuousLinearMap.adjoint) := by
  let V := (T.V a).toContinuousLinearMap
  apply onTotal (labColumnTotal T)
  rintro ⟨i, v⟩
  change R (T.V b (V.adjoint (T.V i v))) = T.V b (V.adjoint (R (T.V i v)))
  by_cases hi : a = i
  · subst i
    simp only [V, hR, Recognition.adjointIso]
  · have hZero (z : T.rem.E) : V.adjoint (T.V i z) = 0 := by
      apply ext_inner_left ℂ
      intro y
      rw [V.adjoint_inner_right, inner_zero_right]
      exact T.orthogonal a i hi y z
    simp only [hR i v, hZero, map_zero]

/-- The exact compared row commutes with the physical zero-clock projector
and all uncompressed column-to-column operators of the same dial ladders. -/
theorem dialCompared_row_commutes (E : Compared D o W n scale tag t)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (F : Canonical.Spares.Frame D m) (B : Canonical.Timing.DialBank x r)
    (hB : Canonical.Spares.disjointClock F B) (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (l : ScalarModel.Lab.Letter) (flag : Flag) :
    Commute (projector (T.V 0)) (E.row l flag) ∧
      ∀ a b, Commute ((T.V b).toContinuousLinearMap.comp (T.V a).toContinuousLinearMap.adjoint)
        (E.row l flag) := by
  obtain ⟨R₀, hR⟩ := dialCompared_row_spectator E a S b hx F B hB T hL l flag
  have h a b := (labColumns_intertwiner_commutes T (R₀ := R₀) hR a b).symm
  exact ⟨h 0 0, h⟩

end QG.Scalar.Laboratory
