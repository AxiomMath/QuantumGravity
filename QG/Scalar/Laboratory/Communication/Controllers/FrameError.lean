import QG.Scalar.Laboratory.Communication.Probes.SignedWaitSum
import QG.Scalar.Laboratory.Communication.Controllers.SynthesisPath
import QG.Scalar.Laboratory.Controls.LabFrameColumnComparison

/-! Two distinct projection costs on an enlarged column. The shell
multiplier is tested before the compact-list fit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab
open private QG.Scalar.Laboratory.toLp_norm_sq from QG.Scalar.Laboratory.Controls.LabFrameColumnComparison

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

def sectionMass (u : Forty → x.H.E) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (‖u X‖^2)

def multiplierLoss (u : ℕ → Forty → x.H.E) (b : ℕ → x.H.E) : ℝ≥0∞ :=
  ∑' i, (sectionMass (u i) - ENNReal.ofReal (‖b i‖^2))

def projectionMiss (P : Op x.H) (b : ℕ → x.H.E) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖P (b i) - b i‖^2)

def signedError (U : Canonical.Timing.StockBand A j ε) (t : ℝ)
    (v b : ℕ → x.H.E) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖x.J.symm (v i) -
    cis (-baseMass j * (t + physicalS j)) • U.P (b i)‖^2)

theorem sectionMass_eq {u : Forty → x.H.E} (h : MemLp u 2 volume) :
    sectionMass u = ENNReal.ofReal (‖h.toLp u‖^2) := (QG.Scalar.Laboratory.toLp_norm_sq h).symm

theorem highColumn_eq {D : Labels x j} {u : Forty → x.H.E} {b b' : x.H.E}
    (h : highColumn D u b) (h' : highColumn D u b') : b = b' :=
  ext_inner_left ℂ fun z => (h.2 z).trans (h'.2 z).symm

theorem highColumn_mass {D : Labels x j} (hj : 2 ≤ j)
    {u : Forty → x.H.E} {b : x.H.E} (h : highColumn D u b) :
    ENNReal.ofReal (‖b‖^2) ≤ sectionMass u := by
  have h₀ : highColumn D (fun _ => (0 : x.H.E)) 0 := ⟨MemLp.zero', by simp⟩
  simpa only [sectionMass, sub_zero] using QG.Scalar.Laboratory.labHighColumn_diff D
    (fun v => (QG.Scalar.Laboratory.labels_atFrame_l2_le D v hj).1)
    (fun v => QG.Scalar.Laboratory.labels_atFrame_toLp_norm_le D v hj _) h h₀

theorem projected_mass (U : Canonical.Timing.StockBand A j ε) (hj : 2 ≤ j)
    {u : ℕ → Forty → x.H.E} {b : ℕ → x.H.E}
    (hb : ∀ i, highColumn U.labels (u i) (b i)) :
    (∑' i, ENNReal.ofReal (‖U.P (b i)‖^2)) ≤ ∑' i, sectionMass (u i) := by
  have hP : IsStarProjection U.P := ⟨U.support.2.1, U.support.1⟩
  refine ENNReal.tsum_le_tsum fun i => le_trans ?_ (highColumn_mass hj (hb i))
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg _) ((U.P.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)) _

theorem projectionMiss_column {P : Op x.H} {b : ℕ → x.H.E}
    (h : projectionMiss P b ≤ ENNReal.ofReal ((physicalS j)^(-4 : ℤ))) (i : ℕ) :
    ‖P (b i) - b i‖ ≤ (physicalS j)^(-2 : ℤ) := by
  have hs : 0 < physicalS j := by unfold physicalS; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← zpow_natCast (physicalS j ^ (-2 : ℤ)), ← zpow_mul]
  exact (ENNReal.le_tsum (f := fun l => ENNReal.ofReal (‖P (b l) - b l‖^2)) i).trans
    (by simpa [projectionMiss] using h)

/-- Equality on the defining matrix elements identifies the installed
kernel, with its full norm control. -/
theorem kernel_eq (U : Canonical.Timing.StockBand A j ε)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (hj : 2 ≤ j) :
    U.kernel = interaction U.labels hj U.d := by
  have h := U.shifted
  rw [hB] at h
  apply ContinuousLinearMap.ext
  intro v
  exact ext_inner_left ℂ fun z =>
    (h.2 z v).2.trans ((interaction_shifted U.labels hj U.d).2 z v).2.symm

def flight (U : Canonical.Timing.StockBand A j ε) (u : ℕ → Forty → x.H.E)
    (h : ℝ) (i : ℕ) (X : Forty) := Canonical.Timing.lowWait U X h (u i X)

theorem flight_zero (U : Canonical.Timing.StockBand A j ε) (u : ℕ → Forty → x.H.E) :
    flight U u 0 = u := by
  funext i X
  simp [flight, Canonical.Timing.lowWait]

theorem sectionMass_flight (U : Canonical.Timing.StockBand A j ε)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) {u : ℕ → Forty → x.H.E}
    {i : ℕ} (hm : MemLp (u i) 2 volume) (a : ℝ) :
    sectionMass (flight U u a i) = sectionMass (u i) := by
  let v := dialFlow x j U.d a (hm.toLp _)
  have hv : v =ᵐ[volume] flight U u a i := (dialFlow_eq_lowWait U hB a _).trans
    (hm.coeFn_toLp.mono fun X hX => congrArg (Canonical.Timing.lowWait U X a) hX)
  have he : sectionMass (flight U u a i) = sectionMass v :=
    lintegral_congr_ae (hv.symm.mono fun X hX => by simp only [hX])
  rw [he, sectionMass_eq (Lp.memLp v), Lp.toLp_coeFn, sectionMass_eq hm]
  exact congrArg (fun r : ℝ => ENNReal.ofReal (r^2)) (dialFlow_norm U.d U.symmetry.1 a _)

structure FrameEstimate (D : Labels x j) (P : Op x.H) (u : ℕ → Forty → x.H.E)
    (R : ℝ≥0∞) : Prop where
  finite : ∀ i, MemLp (u i) 2 volume
  mass : (∑' i, sectionMass (u i)) ≤ 1
  exit : ∀ b, (∀ i, highColumn D (u i) (b i)) → multiplierLoss u b ≤ R
  miss : ∀ b, (∀ i, highColumn D (u i) (b i)) →
    projectionMiss P b ≤ ENNReal.ofReal ((physicalS j)^(-4 : ℤ))

end QG.Scalar.Measurements.Laboratory
