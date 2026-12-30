import QG.Canonical.BlackHoles.OldSource

/-! Volume V, “The carrying wave”, first operation. The age and translating Fourier masks
precede the old fibre projections in the constant chart. -/

noncomputable section
open MeasureTheory Filter
open scoped Classical InnerProductSpace

namespace QG.Canonical.Precut
open ScalarModel ScalarModel.BH ScalarModel.Null ScalarModel.BH.IdleLaw

abbrev Space (H : Hilbert) := Lp H.E 2 (volume : Measure Four)

def oldFrequency (s : ScalarModel.BH.IdleLaw.Setting) : Set ℝ := {h | r s.1 * h ∈ plateau (r s.1) 16}

/-- The prompt in the released travelling row is the scalar monopole. -/
def oldMultiplets (L : Finset Multiplet) : Finset Multiplet := insert (spin monopole) L

def oldMode (c : Constants) (H : Harmonics) (j : ModeIndex) (g : Wave) : Amp :=
  dilate c.length (mode H j g)

def oldTest (s : ScalarModel.BH.IdleLaw.Setting) (L : Finset Multiplet) (j : ModeIndex) (g : Wave) : Prop :=
  spin j ∈ oldMultiplets L ∧ positiveBand g ∧ tsupport g ⊆ oldFrequency s

/-- Closure of the modes with the actual angular and frequency cuts. -/
def oldAmplitude (c : Constants) (H : Harmonics) (s : ScalarModel.BH.IdleLaw.Setting) (L : Finset Multiplet)
    (a : Amp) : Prop :=
  ∀ ε > (0 : ℝ), ∃ n : ℕ, ∃ j : Fin n → ModeIndex, ∃ g : Fin n → Wave,
    (∀ k, oldTest s L (j k) (g k) ∧ Amplitude (oldMode c H (j k) (g k))) ∧
      normAmp (a - ∑ k, oldMode c H (j k) (g k)) ≤ ε

def translatingWindow (s : ScalarModel.BH.IdleLaw.Setting) : Set Four :=
  {q | ‖q.2‖ ≤ (r s.1) ^ (1/4 : ℝ) ∧ |q.1 - s.2.1| ≤ (r s.1) ^ (1/4 : ℝ)}

theorem translatingWindow_measurable (s : ScalarModel.BH.IdleLaw.Setting) : MeasurableSet (translatingWindow s) := by
  exact (measurableSet_le continuous_snd.norm.measurable measurable_const).inter
    (measurableSet_le (continuous_fst.sub continuous_const).abs.measurable measurable_const)

variable {c : Constants} {x : Realized c}

def numberCut (x : Realized c) (s : ScalarModel.BH.IdleLaw.Setting) : Op x.H :=
  x.F.number.P (Set.Icc 0 ((r s.1) ^ (17/8 : ℝ)))

def energyCut (x : Realized c) (s : ScalarModel.BH.IdleLaw.Setting) (price : ℝ) : Op x.H :=
  x.F.energy.P {E | |E / c.mass - price| ≤ (r s.1) ^ (1/4 : ℝ)}

structure Data (x : Realized c) (H : Harmonics) (s : ScalarModel.BH.IdleLaw.Setting) (radial : ℝ → ℝ)
    (price : ℝ) (L : Finset Multiplet) where
  guardSmooth : ∀ n : ℕ, ContDiff ℝ n radial
  guardBounds : ∀ u, radial u ∈ Set.Icc (0 : ℝ) 1
  fourier : Space x.H ≃ₗᵢ[ℂ] Space x.H
  kernel : ∀ u : Space x.H, Integrable (⇑u) →
    ∀ᵐ q ∂(volume : Measure Four), fourier u q = recoilFourier (H := x.H) u q.1 q.2
  keep : Amp → Amp
  keepRange : ∀ f, Amplitude f → Amplitude (keep f) ∧ oldAmplitude c H s L (keep f)
  keepOrthogonal : ∀ f, Amplitude f → ∀ j g, oldTest s L j g →
    Amplitude (oldMode c H j g) → pairAmp (oldMode c H j g) (f - keep f) = 0
  oldBand : Op x.H
  bandProjection : Body.project oldBand
  expBand : ∀ f, Amplitude f → oldBand (x.F.expVec f) = x.F.expVec (keep f)
  fibreProjection : Body.project (energyCut x s price * numberCut x s * oldBand)

variable {H : Harmonics} {s : ScalarModel.BH.IdleLaw.Setting} {radial : ℝ → ℝ} {price : ℝ} {L : Finset Multiplet}

private theorem guarded_memLp (D : Data x H s radial price L) (v : Space x.H) :
    MemLp (fun q : Four => radial q.1 • v q) 2 volume := by
  apply (Lp.memLp v).of_le
    (((D.guardSmooth 0).continuous.comp continuous_fst).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable v))
  refine Filter.Eventually.of_forall fun q => ?_
  change ‖radial q.1 • v q‖ ≤ ‖v q‖
  rw [norm_smul, Real.norm_of_nonneg (D.guardBounds q.1).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (D.guardBounds q.1).2

def Data.guarded (D : Data x H s radial price L) (v : Space x.H) : Space x.H :=
  (guarded_memLp D v).toLp (fun q : Four => radial q.1 • v q)

theorem Data.guarded_ae (D : Data x H s radial price L) (v : Space x.H) :
    ⇑(D.guarded v) =ᵐ[volume] fun q : Four => radial q.1 • v q :=
  (guarded_memLp D v).coeFn_toLp

theorem Data.guarded_norm (D : Data x H s radial price L) (v : Space x.H) :
    ‖D.guarded v‖ ≤ ‖v‖ := by
  rw [← one_mul ‖v‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [D.guarded_ae v] with q hq
  rw [hq, norm_smul, Real.norm_of_nonneg (D.guardBounds q.1).1]
  exact mul_le_mul_of_nonneg_right (D.guardBounds q.1).2 (norm_nonneg _)

def retainFourier (s : ScalarModel.BH.IdleLaw.Setting) (v : Space x.H) : Space x.H :=
  ((Lp.memLp v).indicator (translatingWindow_measurable s).nullMeasurableSet).toLp
    ((translatingWindow s).indicator v)

theorem retainFourier_ae (s : ScalarModel.BH.IdleLaw.Setting) (v : Space x.H) :
    ⇑(retainFourier s v) =ᵐ[volume] (translatingWindow s).indicator v :=
  ((Lp.memLp v).indicator (translatingWindow_measurable s).nullMeasurableSet).coeFn_toLp

theorem retainFourier_norm (s : ScalarModel.BH.IdleLaw.Setting) (v : Space x.H) :
    ‖retainFourier s v‖ ≤ ‖v‖ := by
  rw [← one_mul ‖v‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [retainFourier_ae s v] with q hq
  rw [hq]
  by_cases h : q ∈ translatingWindow s <;> simp [h]

def Data.fibre (D : Data x H s radial price L) : Op x.H :=
  energyCut x s price * numberCut x s * D.oldBand

/-- Undo the translating Fourier transform before the old fibre projection. -/
def Data.apply (D : Data x H s radial price L) (v : Space x.H) : Space x.H :=
  D.fibre.compLp (D.fourier.symm (retainFourier s (D.fourier (D.guarded v))))

theorem Data.apply_ae (D : Data x H s radial price L) (v : Space x.H) :
    ⇑(D.apply v) =ᵐ[volume]
      fun q : Four => D.fibre (D.fourier.symm (retainFourier s (D.fourier (D.guarded v))) q) :=
  D.fibre.coeFn_compLp' _

theorem Data.apply_norm (D : Data x H s radial price L) (v : Space x.H) :
    ‖D.apply v‖ ≤ ‖v‖ := by
  have hP : Body.project D.fibre := D.fibreProjection
  have hsq : ‖D.fibre‖ * ‖D.fibre‖ = ‖D.fibre‖ := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self, ContinuousLinearMap.isSelfAdjoint_iff'.mp hP.1]
    change ‖D.fibre * D.fibre‖ = _
    rw [hP.2]
  have hPnorm : ‖D.fibre‖ ≤ 1 := by
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h (show 0 < ‖D.fibre‖ by linarith)
    linarith
  let u := retainFourier s (D.fourier (D.guarded v))
  calc
    ‖D.apply v‖ ≤ ‖D.fibre‖ * ‖D.fourier.symm u‖ := D.fibre.norm_compLp_le _
    _ ≤ 1 * ‖D.fourier.symm u‖ := mul_le_mul_of_nonneg_right hPnorm (norm_nonneg _)
    _ = ‖u‖ := by rw [one_mul, D.fourier.symm.norm_map]
    _ ≤ ‖D.fourier (D.guarded v)‖ := retainFourier_norm s _
    _ = ‖D.guarded v‖ := D.fourier.norm_map _
    _ ≤ ‖v‖ := D.guarded_norm v

end QG.Canonical.Precut
