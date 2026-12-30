import QG.ScalarModel.BlackHoles.Trapping
import QG.Canonical.FirstOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Volume IV · Test the physical linear readings and the fitted orbit before the
stationary reconstruction. The original quadratures supply the variational rows on separate
trials. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical InnerProductSpace

namespace QG.Canonical.BH.LinearTrapping
open ScalarModel ScalarModel.BH

variable {c : Constants} {x : Realized c} {n : ℕ}

abbrev Orbit (ι : Type*) := ℝ → ι → ℝ → ℝ → Amp
abbrev Run (x : Realized c) (ι : Type*) := ℝ → ι → ℝ → ℝ → x.H.E
abbrev Marks (ι : Type*) := ι → ℝ → ℝ → Prop

def inputs (f : Fin n → Amp) (y : Amp) : Readings n := fun i => ell units (f i) y

def rawLaw (w : Field x) (R : ℝ) (v : x.H.E) (f : Amp) : Measure ℝ :=
  (w.Φ (dilate (length c R) f)).law v

/-- The heterodyne law of the linear readings, including the auxiliary
vacuum. It is the same law as `JointRead` on a counter's list. -/
def jointLaw (w : Field x) (R : ℝ) (v : x.H.E) (f : Fin n → Amp)
    (μ : Measure (Readings n)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ u : Readings n,
    let g := R⁻¹ • (∑ i, u i • f i)
    (∫ r, cis (∑ j, u j * r j) ∂μ) =
      (Real.exp (-(normAmp g)^2/2):ℂ) * ev v (unitaryOp (w.W (dilate (length c R) g)))

theorem jointLaw_counter (w : Field x) (R : ℝ) (v : x.H.E) (b : Counter n)
    (μ : Measure (Readings n)) : jointLaw w R v b.test μ ↔ JointRead w R v b μ := Iff.rfl

def rmsLE {α E : Type*} [MeasurableSpace α] [Norm E] (μ : Measure α) (err : α → E)
    (e : ℝ) : Prop :=
  (∫⁻ u, ENNReal.ofReal (‖err u‖^2) ∂μ) ≤ ENNReal.ofReal (e^2)

def variance (μ : Measure ℝ) := ∫ u, (u - firstMoment μ id)^2 ∂μ

/-- `ecl` is the common amplitude cost of fitting the stationary branch's
classical orbit. The second estimate concerns the linear coordinates
themselves, before any reconstruction map acts. -/
def linearAt (w : Field x) (R : ℝ) (v : x.H.E) (f : Fin n → Amp)
    (μ : Measure (Readings n)) (y fitted : Amp) (C ecl e : ℝ) : Prop :=
  jointLaw w R v f μ ∧
  rmsLE μ (fun u => u - inputs f y) (C * ecl + e) ∧
  ∀ i, let law := rawLaw w R v (f i)
    rmsLE law (fun u => u / R - ell units (f i) fitted) e ∧
    rmsLE law (fun u => u / R - ell units (f i) y) (C * ecl + e) ∧
    Integrable id law ∧ Integrable (fun u : ℝ => u^2) law ∧
    Integrable id (μ.map fun u => u i) ∧ Integrable (fun u : ℝ => u^2) (μ.map fun u => u i) ∧
    variance (μ.map fun u => u i) = (variance law + normAmp (f i)^2) / R^2

variable {ι : Type*}

def fittedError (marks : Marks ι) (y : ι → ℝ → Amp) (fitted : Orbit ι) (ecl : ℝ → ℝ) : Prop :=
  Tendsto ecl atTop (𝓝 0) ∧ (∀ R, 0 ≤ ecl R) ∧
  ∀ᶠ R in atTop, ∀ p A t, marks p A t →
    SmoothEnergy (fitted R p A t) ∧ Amplitude (toAmp units (fitted R p A t)) ∧
    normAmp (toAmp units (fitted R p A t) - toAmp units (y p t)) ≤ ecl R

/-- One list and one physical preparation throughout the slab. The
constants in the linear estimate can depend on the fixed list. -/
def onMarks (w : Field x) (marks : Marks ι) (run : Run x ι) (y : ι → ℝ → Amp)
    (fitted : Orbit ι) (ecl : ℝ → ℝ) (f : Fin n → Amp)
    (μ : ℝ → ι → ℝ → ℝ → Measure (Readings n)) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ R in atTop, 0 < R ∧
    ∀ p A t, marks p A t →
      linearAt w R (run R p A t) f (μ R p A t) (y p t) (fitted R p A t) C (ecl R)
        (B * R^(-1+ε))

def centredMoment (μ : Measure ℝ) (j : ℕ) : ℝ := ∫ u, (u - firstMoment μ id)^j ∂μ

def hasMoment (μ : Measure ℝ) (j : ℕ) : Prop :=
  Integrable id μ ∧ Integrable (fun u => (u - firstMoment μ id)^j) μ

/-- Use the returned physical label at the entrance on the true unloaded
ground. There is no heterodyne noise in either centred moment. -/
def variational (w : Field x) (marks : Marks ι) (run : Run x ι)
    (returned : ι → ℝ → ℝ → Amp → Amp) : Prop :=
  ∀ n (f : Fin n → Amp), (∀ i, Annular (f i)) → ∀ j : ℕ, ∀ ε > (0 : ℝ),
    ∀ᶠ R in atTop, ∀ p A t, marks p A t → ∀ i,
      let u := rawLaw w R (run R p A t) (f i)
      let v := rawLaw w R x.o (returned p A t (f i))
      hasMoment u j ∧ hasMoment v j ∧ |centredMoment u j - centredMoment v j| ≤ ε

def reconstruct (b : Counter n) (u : Readings n) : Amp := ∑ i, u i • b.right i

/-- Use the actual regular constraint solver for the reconstruction on its
local domain, before taking the global Lipschitz extension. -/
def fits (b : Counter n) (y : Amp) (solve : Amp → Aux) (ρ h : ℝ) (q : SphereValues) : Prop :=
  xNorm 6 (reconstruct b (b.classical y)-y) ≤ h ∧ ‖b.estimate (b.classical y)-q‖ ≤ h ∧
  ∀ᶠ u in 𝓝 (b.classical y),
    let z := reconstruct b u
    let a := solve z
    Energy.Stationary units z 0 a ∧ 0 < 1 + a.1.1 (ρ • axis 2) ∧
    b.estimate u = spatialRead z a ρ

def signMargin (late : Bool) (q : SphereValues) (δ : ℝ) : Prop :=
  ∀ s, ‖s-q‖ < δ → signs late s

/-- The two signs are read at fixed sufficiently fine resolution. Use the
same laws that pass the linear test throughout the compact slab. -/
def atCrossings (w : Field x) (K : Set ℝ) (marks : Marks ι) (run : Run x ι)
    (y : ι → ℝ → Amp) (fitted : Orbit ι) (ecl : ℝ → ℝ)
    (date : ι → ℝ → Bool → ℝ) (sphere : ι → ℝ → Bool → ℝ → Prop)
    (snapshot : ι → ℝ → Bool → ℝ → SphereValues) (solve : ι → ℝ → Amp → Aux) : Prop :=
  ∃ ρ : ι → ℝ → Bool → ℝ, ∃ δ > (0 : ℝ),
    (∀ p A, A ∈ K → ∀ late,
      sphere p A late (ρ p A late) ∧ signMargin late (snapshot p A late (ρ p A late)) δ) ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), h < δ ∧
      ∃ (n : ℕ) (f : Fin n → Amp) (b : ι → ℝ → Bool → Counter n) (L : ℝ≥0)
        (μ : ℝ → ι → ℝ → ℝ → Measure (Readings n)),
        (∀ i, Annular (f i)) ∧ onMarks w marks run y fitted ecl f μ ∧
        (∀ p A, A ∈ K → ∀ late,
          let t := date p A late
          (b p A late).test = f ∧ LipschitzWith L (b p A late).estimate ∧
          fits (b p A late) (y p t) (solve p t) (ρ p A late) h (snapshot p A late (ρ p A late))) ∧
        (∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ R in atTop, ∀ p A, A ∈ K → ∀ late,
          let t := date p A late
          rmsLE (μ R p A t) (fun u => (b p A late).estimate u - snapshot p A late (ρ p A late))
            (h + B * ecl R + B * R^(-1+ε))) ∧
        ∀ η > (0 : ℝ), ∀ᶠ R in atTop, ∀ p A, A ∈ K → ∀ late,
          μ R p A (date p A late) {u | ¬ signs late ((b p A late).estimate u)} ≤ ENNReal.ofReal η

theorem signs_of_input_error {b : Counter n} {y : Amp} {q : SphereValues}
    {late : Bool} {δ h σ : ℝ} {L : ℝ≥0} (hs : signMargin late q δ)
    (he : ‖b.estimate (b.classical y)-q‖ ≤ h) (hL : LipschitzWith L b.estimate)
    (hm : (L : ℝ) * σ + h < δ) {u : Readings n} (hu : ‖u-b.classical y‖ < σ) :
    signs late (b.estimate u) := by
  have hdist := hL.dist_le_mul u (b.classical y)
  rw [dist_eq_norm, dist_eq_norm] at hdist
  apply hs
  calc
    ‖b.estimate u-q‖ = ‖(b.estimate u-b.estimate (b.classical y)) +
        (b.estimate (b.classical y)-q)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖b.estimate u-b.estimate (b.classical y)‖ +
        ‖b.estimate (b.classical y)-q‖ := norm_add_le _ _
    _ ≤ (L : ℝ) * σ + h := add_le_add
        (hdist.trans (mul_le_mul_of_nonneg_left hu.le L.coe_nonneg)) he
    _ < δ := hm

theorem failure_le {b : Counter n} {y : Amp} {q : SphereValues}
    {late : Bool} {δ h σ e : ℝ} {L : ℝ≥0} (hs : signMargin late q δ)
    (he : ‖b.estimate (b.classical y)-q‖ ≤ h) (hL : LipschitzWith L b.estimate)
    (hm : (L : ℝ) * σ + h < δ) (hσ : 0 < σ) {μ : Measure (Readings n)}
    (hrms : rmsLE μ (fun u => u - b.classical y) e) :
    μ {u | ¬ signs late (b.estimate u)} ≤ ENNReal.ofReal (e^2) / ENNReal.ofReal (σ^2) := by
  let err := fun u : Readings n => ENNReal.ofReal (‖u - b.classical y‖^2)
  have herr : Measurable err := by unfold err; fun_prop
  have hpos : ENNReal.ofReal (σ^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hsub : {u | ¬ signs late (b.estimate u)} ⊆ {u | ENNReal.ofReal (σ^2) ≤ err u} := by
    intro u hu
    have hge : σ ≤ ‖u - b.classical y‖ := le_of_not_gt
      (fun hlt => hu (signs_of_input_error hs he hL hm hlt))
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hσ.le hge 2)
  exact (measure_mono hsub).trans
    ((meas_ge_le_lintegral_div herr.aemeasurable hpos ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right hrms _))

/-- At fixed resolution the failure tolerance is independent of the
deterministic approximation error `h`. It can be made arbitrarily small by
taking the actual linear rms error to zero. -/
theorem fixedResolutionFailure {w : Field x} {K : Set ℝ} {marks : Marks ι}
    {run : Run x ι} {y : ι → ℝ → Amp} {fitted : Orbit ι} {ecl : ℝ → ℝ}
    {f : Fin n → Amp} {μ : ℝ → ι → ℝ → ℝ → Measure (Readings n)}
    {date : ι → ℝ → Bool → ℝ} {b : ι → ℝ → Bool → Counter n}
    {q : ι → ℝ → Bool → SphereValues} {L : ℝ≥0} {δ h : ℝ}
    (hr : onMarks w marks run y fitted ecl f μ) (herr : Tendsto ecl atTop (𝓝 0))
    (hnon : ∀ R, 0 ≤ ecl R) (hh : h < δ)
    (hdata : ∀ p A, A ∈ K → ∀ late,
      marks p A (date p A late) ∧ (b p A late).test = f ∧
      LipschitzWith L (b p A late).estimate ∧
      ‖(b p A late).estimate ((b p A late).classical (y p (date p A late))) - q p A late‖ ≤ h ∧
      signMargin late (q p A late) δ) :
    ∀ η > (0 : ℝ), ∀ᶠ R in atTop, ∀ p A, A ∈ K → ∀ late,
      μ R p A (date p A late) {u | ¬ signs late ((b p A late).estimate u)} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hC, hR⟩ := hr
  obtain ⟨B, hB, hlarge⟩ := hR (1/2) (by norm_num)
  let σ := (δ-h) / (2 * ((L : ℝ)+1))
  have hσ : 0 < σ := div_pos (sub_pos.mpr hh) (by positivity)
  have hσmul : 2 * ((L : ℝ)+1) * σ = δ-h := by
    dsimp [σ]
    field_simp
  have hmargin : (L : ℝ)*σ + h < δ := by nlinarith [L.coe_nonneg]
  have hrate : Tendsto (fun R : ℝ => R^(-1+(1/2 : ℝ))) atTop (𝓝 0) := by
    rw [show -1 + (1/2 : ℝ) = -(1/2 : ℝ) by norm_num]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have ht : Tendsto (fun R => C * ecl R + B * R^(-1+(1/2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (herr.const_mul C).add (hrate.const_mul B)
  intro η hη
  have hsmall := ht.eventually (eventually_lt_nhds (show 0 < Real.sqrt η * σ by positivity))
  filter_upwards [hlarge, hsmall] with R hR' hsmall'
  intro p A hA late
  obtain ⟨hm, hf, hL, hfit, hsign⟩ := hdata p A hA late
  let e := C * ecl R + B * R^(-1+(1/2 : ℝ))
  have hRpos := hR'.1
  have he : 0 ≤ e := add_nonneg (mul_nonneg hC (hnon R))
    (mul_nonneg hB.le (Real.rpow_nonneg hRpos.le _))
  have hl := (hR'.2 p A (date p A late) hm).2.1
  have hlin : rmsLE (μ R p A (date p A late))
      (fun u => u - (b p A late).classical (y p (date p A late))) e := by
    change rmsLE (μ R p A (date p A late))
      (fun u => u - inputs (b p A late).test (y p (date p A late))) e
    rw [hf]
    exact hl
  apply (failure_le hsign hfit hL hmargin hσ hlin).trans
  rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < σ^2)]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (by positivity : 0 < σ^2)).2
  calc
    e^2 ≤ (Real.sqrt η * σ)^2 := pow_le_pow_left₀ he hsmall'.le 2
    _ = η*σ^2 := by rw [mul_pow, Real.sq_sqrt hη.le]

end QG.Canonical.BH.LinearTrapping
