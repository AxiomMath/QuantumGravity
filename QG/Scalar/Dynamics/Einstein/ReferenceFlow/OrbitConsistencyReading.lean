import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowSupport
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradient

/-! `sp:II:dy:fit-theorem`. The full signed reading on the strong phase space, before
making any plateau simplifications. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private trialOrderedAbsSine from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The two ordered copies at one lab scale, evaluated with the
polynomials and all the readings of the selected stage. -/
def OrbitRowReading {L : ℝ} (hL : 0 < L) {i : ℕ} (hi : m ≤ i) (f : E → ℝ) : Prop :=
  ∀ {z : Amp} (hz : X 2 (toEnergy c z)),
    let j := d.windows.stage (scale i)
    let hj := (P.onset i hi).choose
    let W := P.words ⟨j,hj⟩
    let D := newtonPhaseDilation (div_pos hL (by unfold scale; positivity : 0 < scale i))
    let w := newtonPhysicalEdge c a (P.start.trans hj) (P.lower j hj)
      (P.upper j hj) (P.widths j hj) (D (trialStrongPoint hz))
    f (trialStrongPoint hz) = newtonGramTerm d A z L i (newtonGramSoftValue W z L (scale i) w)

/-- The common scalar tolerance on the two physical lower edges. -/
def OrbitCopyBound (j : {j : ℕ // P.first ≤ j}) (t ε : ℝ) : Prop :=
  ∀ (z : ℝ × ℝ × ℝ), ‖z‖ ≤ 16*a → ∀ y : E, ‖y‖ ≤ t → ∀ q : ℝ, 1 ≤ q →
    let W := P.words j
    let w := newtonPhysicalEdge c a (P.start.trans j.property) (P.lower j j.property)
      (P.upper j j.property) (P.widths j j.property) y q
    |newtonOrderedCopyValue c a j (b j) W.saturation W.slack z w -
      newtonPlateauCopy c a j W.saturation w| ≤ ε

/-- The two plateau copies agree in the limit, including first differences. -/
def orbitPlateauGap (j : {j : ℕ // P.first ≤ j}) (y : E) : ℝ :=
  let w := newtonPhysicalEdge c a (P.start.trans j.property) (P.lower j j.property)
    (P.upper j j.property) (P.widths j j.property) y
  let p := (P.words j).saturation
  newtonPlateauCopy c a j p (w 1) - newtonPlateauCopy c a j p (w 2)

variable {d P} {i : ℕ} {L : ℝ} {hL : 0 < L} {hi : m ≤ i} {f : E → ℝ}

theorem OrbitRowReading.zero (hf : OrbitRowReading d P hL hi f) {y : E}
    (h : movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree y) = 0) :
    f y = 0 ∧ newtonPhysicalRow d P hL i y = 0 := by
  obtain ⟨u,hu,he⟩ := freeSpace_realize y.property
  have hEq := toEnergy_toAmp c u
  have hz : X 2 (toEnergy c (toAmp c u)) := X_ae hu hEq.symm
  have hp : trialStrongPoint hz = y :=
    Subtype.ext ((SmallBranch.coordinates_congr hz hu hEq).trans he)
  rw [← hp] at h ⊢
  rw [hf hz,newtonPhysicalRow,dite_eq_left hi]
  simp only [newtonGramTerm,newtonGramValue,← weakNorm_physical hz,
    ← strongFree_weakNorm,h,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,and_self]

theorem OrbitRowReading.off (hf : OrbitRowReading d P hL hi f) {z : E}
    (h : L/scale i * strongFree z ∉ Icc (5/8*(c.mass*a)) (7/4*(c.mass*a))) :
    newtonGradient f z = newtonGradient (newtonPhysicalRow d P hL i) z := by
  have hCont : ContinuousAt (fun y => L/scale i * strongFree y) z :=
    continuousAt_const.mul (strongFree_hasFDerivAt z).continuousAt
  have hOff : ∀ᶠ y in 𝓝 z,
      L/scale i * strongFree y ∉ Icc (5/8*(c.mass*a)) (7/4*(c.mass*a)) :=
    hCont (isClosed_Icc.isOpen_compl.mem_nhds h)
  have heq : f =ᶠ[𝓝 z] newtonPhysicalRow d P hL i := by
    filter_upwards [hOff] with y hy
    obtain ⟨h₁,h₂⟩ := hf.zero (y := y) (by
      by_contra hn
      exact hy (Ioo_subset_Icc_self (movingOrderedWaitTaylorMassProfile_support c A.a_pos hn)))
    exact h₁.trans h₂.symm
  unfold newtonGradient
  rw [heq.fderiv_eq]

private theorem signed_comparison {t₁ t₂ p₁ p₂ α ε : ℝ} (hα : |α| ≤ 1)
    (h₁ : |t₁-p₁| ≤ ε) (h₂ : |t₂-p₂| ≤ ε) :
    |(t₁ + 1/7 * α^2 * (t₁-t₂)) - (p₁ + 1/7 * (p₁-p₂))| ≤ 2*ε + |p₁-p₂| := by
  have hs : α^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hα 2
  have h₃ : |α^2 * ((t₁-p₁)-(t₂-p₂))| ≤ ε+ε := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans
      ((abs_sub _ _).trans (add_le_add h₁ h₂))
  have h₄ : |(1-α^2)*(p₁-p₂)| ≤ |p₁-p₂| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hs)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (sq_nonneg _))
  rw [abs_le] at h₁ h₃ h₄ ⊢
  constructor <;> linarith only [h₁,h₃,h₄,abs_nonneg (p₁-p₂)]

/-- The signed sine need only be bounded. Its discrepancy multiplies
the difference of the two plateau copies at this same phase point. -/
theorem OrbitRowReading.error (hf : OrbitRowReading d P hL hi f)
    (hs : 1 ≤ L / scale i) {t ε : ℝ} {z : Amp} (hz : X 2 (toEnergy c z))
    (hAct : newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) z L = 1)
    (hCentres : ∀ q : ℝ, q = 1 ∨ q = 2 →
      let j := d.windows.stage (scale i)
      ‖newtonOrderedCenter c A.profiles j q (scale i) (trialOrderedHeight (b j)) z L‖ ≤ 16*a) :
    let j := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
    let D := newtonPhaseDilation (div_pos hL (by unfold scale; positivity : 0 < scale i))
    let u := trialStrongPoint hz
    OrbitCopyBound d P j t ε → ‖D u‖ ≤ t →
    |f u - newtonPhysicalRow d P hL i u| ≤ (2/a)^2 * (2*ε + |orbitPlateauGap d P j (D u)|) := by
  intro j D u hCopy hBall
  let p := movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree u)
  have hr : 0 < scale i := by unfold scale; positivity
  have hFactor : |scale i/L * p^2| ≤ (2/a)^2 := by
    rw [abs_mul,abs_of_pos (div_pos hr hL),abs_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) ((div_le_one hL).mpr ((one_le_div hr).mp hs))).trans
      (pow_le_pow_left₀ (abs_nonneg _) (movingOrderedWaitTaylorMassProfile_bound c A.a_pos _) 2)
  let centres q := newtonOrderedCenter c A.profiles j q (scale i) (trialOrderedHeight (b j)) z L
  have h₁ := hCopy (centres 1) (hCentres 1 (.inl rfl)) _ hBall 1 le_rfl
  have h₂ := hCopy (centres 2) (hCentres 2 (.inr rfl)) _ hBall 2 (by norm_num)
  have hmid := signed_comparison (trialOrderedAbsSine a (centres 1)) h₁ h₂
  dsimp only [u]
  rw [hf hz,newtonPhysicalRow,dite_eq_left hi]
  simp only [newtonGramTerm,newtonGramValue,← weakNorm_physical hz,← strongFree_weakNorm,
    hAct,mul_one,← mul_sub]
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hFactor (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hmid (sq_nonneg _))

end QG.Scalar.Dynamics.Einstein
