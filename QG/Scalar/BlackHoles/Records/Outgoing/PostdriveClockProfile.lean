import QG.Scalar.BlackHoles.Records.Outgoing.InitialClockPacket
import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightClockPath

/-! The translated prepared clock envelope and Fourier cutoff on each
postdrive cut of the autonomous engine. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

open private initialClockProfile_smooth initialClockProfile_support
  from QG.Scalar.BlackHoles.Records.Outgoing.InitialClockPacket

variable {R : ℝ} {K : Hilbert}

/-- The column uses the common clock offset q − s at elapsed date s.
The scalar factor is the prepared envelope with its carrier phase. -/
def postdriveClockProfile (ξ : Dial R) (v : ℝ × ℝ → K.E) (z : ℝ × ℝ) : K.E :=
  initialClockProfile ξ (z.2 - z.1) • v (z.1, z.2 - z.1)

theorem postdriveClockProfile_contDiff (ξ : Dial R) {v : ℝ × ℝ → K.E} {n : ℕ}
    (hv : ContDiff ℝ n v) : ContDiff ℝ n (postdriveClockProfile ξ v) := by
  have hsub : ContDiff ℝ n (fun z : ℝ × ℝ => z.2 - z.1) := contDiff_snd.sub contDiff_fst
  exact ((initialClockProfile_smooth ξ n).comp hsub).smul
    (hv.comp (contDiff_fst.prodMk hsub))

theorem postdriveClockProfile_zero (ξ : Dial R) (hR : 0 < R)
    (v : ℝ × ℝ → K.E) {s q : ℝ} (hq : q ∉ Ioo (s - width R) (s + width R)) :
    postdriveClockProfile ξ v (s, q) = 0 := by
  have hs : q - s ∉ Ioo (-width R) (width R) := by
    rintro ⟨h₁, h₂⟩
    exact hq ⟨by linarith, by linarith⟩
  have hz := Function.notMem_support.mp
    (fun h => hs (initialClockProfile_support ξ hR (subset_tsupport _ h)))
  exact (show initialClockProfile ξ (q - s) • v (s, q - s) = 0 by rw [hz, zero_smul])

theorem postdriveClockProfile_fderiv_zero (ξ : Dial R) (hR : 0 < R)
    (v : ℝ × ℝ → K.E) {s q : ℝ} (hq : q ∉ Icc (s - width R) (s + width R)) :
    fderiv ℝ (postdriveClockProfile ξ v) (s, q) = 0 := by
  let O : Set (ℝ × ℝ) := {z | width R < |z.2 - z.1|}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_snd.sub continuous_fst).abs
  have hs : (s, q) ∈ O := by
    change width R < |q - s|
    by_contra! h
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact hq ⟨by linarith, by linarith⟩
  have hnear : postdriveClockProfile ξ v =ᶠ[𝓝 (s, q)] (fun _ => (0 : K.E)) :=
    Filter.mem_of_superset (hO.mem_nhds hs) fun ⟨a, b⟩ h => by
      apply postdriveClockProfile_zero ξ hR v
      rintro ⟨hl, hu⟩
      change width R < |b - a| at h
      exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩)) h
  exact ((hasFDerivAt_const (0 : K.E) (s, q)).congr_of_eventuallyEq hnear).fderiv

private theorem postdriveClockProfile_memLp (ξ : Dial R) (hR : 0 < R)
    {v : ℝ × ℝ → K.E} (hv : ContDiff ℝ 1 v) (s : ℝ) :
    MemLp (fun q => postdriveClockProfile ξ v (s, q)) 2 volume := by
  have hc : Continuous (fun q => postdriveClockProfile ξ v (s, q)) :=
    (postdriveClockProfile_contDiff ξ hv).continuous.comp
      ((continuous_const (y := s)).prodMk continuous_id)
  apply hc.memLp_of_hasCompactSupport
  exact HasCompactSupport.intro isCompact_Icc
    (fun _ h => postdriveClockProfile_zero ξ hR v (fun hq => h (Ioo_subset_Icc_self hq)))

private theorem postdriveClockProfile_fderiv_continuous (ξ : Dial R)
    {v : ℝ × ℝ → K.E} (hv : ContDiff ℝ 1 v) :
    Continuous (fderiv ℝ (postdriveClockProfile ξ v)) :=
  ((postdriveClockProfile_contDiff ξ hv).fderiv_right (m := 0) (by norm_num)).continuous

private theorem postdriveClockProfile_fderiv_memLp (ξ : Dial R) (hR : 0 < R)
    {v : ℝ × ℝ → K.E} (hv : ContDiff ℝ 1 v) (s : ℝ) (e : ℝ × ℝ) :
    MemLp (fun q => fderiv ℝ (postdriveClockProfile ξ v) (s, q) e) 2 volume := by
  have hc : Continuous (fun q => fderiv ℝ (postdriveClockProfile ξ v) (s, q) e) :=
    ((postdriveClockProfile_fderiv_continuous ξ hv).comp
      ((continuous_const (y := s)).prodMk continuous_id)).clm_apply
        (continuous_const (y := e))
  apply hc.memLp_of_hasCompactSupport
  exact HasCompactSupport.intro isCompact_Icc (fun q h => by
    rw [postdriveClockProfile_fderiv_zero ξ hR v h, zero_apply])

/-- The exact Bochner column in the original clock coordinate. -/
def postdriveClockVector (ξ : Dial R) (hR : 0 < R)
    {v : ℝ × ℝ → K.E} (hv : ContDiff ℝ 1 v) (s : ℝ) : (ClockL2 K).E :=
  (postdriveClockProfile_memLp ξ hR hv s).toLp _

theorem postdriveClockVector_ae (ξ : Dial R) (hR : 0 < R)
    {v : ℝ × ℝ → K.E} (hv : ContDiff ℝ 1 v) (s : ℝ) :
    (postdriveClockVector ξ hR hv s : ℝ → K.E) =ᵐ[volume] fun q =>
      postdriveClockProfile ξ v (s, q) :=
  (postdriveClockProfile_memLp ξ hR hv s).coeFn_toLp

/-- The L² representative of a pointwise directional derivative. -/
def postdriveClockVectorDerivative (ξ : Dial R) (hR : 0 < R)
    {v : ℝ × ℝ → K.E} (hv : ContDiff ℝ 1 v) (s : ℝ) (e : ℝ × ℝ) : (ClockL2 K).E :=
  (postdriveClockProfile_fderiv_memLp ξ hR hv s e).toLp _

theorem postdriveClockVectorDerivative_ae (ξ : Dial R) (hR : 0 < R)
    {v : ℝ × ℝ → K.E} (hv : ContDiff ℝ 1 v) (s : ℝ) (e : ℝ × ℝ) :
    (postdriveClockVectorDerivative ξ hR hv s e : ℝ → K.E) =ᵐ[volume] fun q =>
      fderiv ℝ (postdriveClockProfile ξ v) (s, q) e :=
  (postdriveClockProfile_fderiv_memLp ξ hR hv s e).coeFn_toLp

variable {c : Constants} {x : Realized c} {d : Mesh} {E : Base x d R}

/-- The translated prepared support lies strictly inside the installed
period at every postdrive date. This uses the original load and stop
conditions and pays no boundary error. -/
theorem postdriveClock_period_margin (Y : Engine E) (hR : 1 ≤ R) {s : ℝ}
    (hs : s ∈ Icc (loadTime R) Y.stop) :
    0 < s - width R ∧ s + width R < Y.dial.T := by
  have hw : width R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have hp : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have hload : 120 ≤ loadTime R := by unfold loadTime; linarith
  rcases Y.after with ⟨ha, hb⟩
  constructor <;> linarith only [hs.1, hs.2, hw, hp, hload, ha, hb]

/-- The translated postdrive profile and its physical momentum give a
periodic clock column with zero seam defect. -/
def postdriveClock_periodic (Y : Engine E) (hR : 1 ≤ R) {s : ℝ}
    (hs : s ∈ Icc (loadTime R) Y.stop) {v : ℝ × ℝ → E.kit.H.E} (hv : ContDiff ℝ 1 v) :
    let hr := zero_lt_one.trans_le hR
    PeriodicClockColumn Y.dial.T (postdriveClockVector Y.dial hr hv s)
      ((-Complex.I) • postdriveClockVectorDerivative Y.dial hr hv s (0, 1)) := by
  dsimp only
  let hr := zero_lt_one.trans_le hR
  let F := postdriveClockProfile Y.dial v
  let D := fun q => fderiv ℝ F (s, q) (0, 1)
  let P := postdriveClockVectorDerivative Y.dial hr hv s (0, 1)
  let days := fun n : ℕ => if n = 0 then 0 else Y.dial.T
  have hF := postdriveClockProfile_contDiff Y.dial hv
  have hc : Continuous (fun q => F (s, q)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous D := ((postdriveClockProfile_fderiv_continuous Y.dial hv).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hzero := postdriveClock_period_margin Y hR hs
  refine ⟨fun q => F (s, q), D, (postdriveClockVector_ae Y.dial hr hv s).filter_mono
    (ae_mono Measure.restrict_le_self), ?_, days, 1, by simp [days], by simp [days], hc, ?_, ?_, ?_⟩
  · exact ((Lp.coeFn_smul (-Complex.I) P).trans
      ((postdriveClockVectorDerivative_ae Y.dial hr hv s (0, 1)).const_smul
        (-Complex.I))).filter_mono (ae_mono Measure.restrict_le_self)
  · have ha : F (s, 0) = 0 := postdriveClockProfile_zero Y.dial hr v
      (fun h => (not_lt_of_ge hzero.1.le) h.1)
    have hb : F (s, Y.dial.T) = 0 := postdriveClockProfile_zero Y.dial hr v
      (fun h => (not_lt_of_ge hzero.2.le) h.2)
    exact hb.trans ha.symm
  · intro k hk q hq
    exact ((hF.differentiable (by norm_num) (s, q)).hasFDerivAt.comp_hasDerivAt q
      ((hasDerivAt_const q s).prodMk (hasDerivAt_id' q)))
  · exact fun k _ => hd.intervalIntegrable (days k) (days (k + 1))

/-- Demodulate in the physical coordinate and recenter the installed period
for the coefficient convention in `clockColumnCoefficient`. -/
def postdriveClockCentered (ξ : Dial R) (v : ℝ × ℝ → K.E) (s t : ℝ) : K.E :=
  cis (-(central R) * (t + ξ.T / 2)) • postdriveClockProfile ξ v (s, t + ξ.T / 2)

theorem postdriveClockCentered_contDiff (ξ : Dial R) {v : ℝ × ℝ → K.E} {n : ℕ}
    (hv : ContDiff ℝ n v) (s : ℝ) : ContDiff ℝ n (postdriveClockCentered ξ v s) := by
  have hphase : ContDiff ℝ n (fun t : ℝ => cis (-(central R) * (t + ξ.T / 2))) := by
    unfold cis
    have harg : ContDiff ℝ n (fun t : ℝ => -(central R) * (t + ξ.T / 2)) := by fun_prop
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp harg))
  have hline : ContDiff ℝ n (fun t : ℝ => (s, t + ξ.T / 2)) :=
    contDiff_const.prodMk (contDiff_id.add contDiff_const)
  exact hphase.smul ((postdriveClockProfile_contDiff ξ hv).comp hline)

theorem postdriveClockCentered_support (Y : Engine E) (hR : 1 ≤ R) {s : ℝ}
    (hs : s ∈ Icc (loadTime R) Y.stop) (v : ℝ × ℝ → E.kit.H.E) :
    tsupport (postdriveClockCentered Y.dial v s) ⊆ Ioo (-Y.dial.T / 2) (Y.dial.T / 2) := by
  have hr := zero_lt_one.trans_le hR
  have hmargin := postdriveClock_period_margin Y hR hs
  let S := Icc (s - width R - Y.dial.T / 2) (s + width R - Y.dial.T / 2)
  have hsupport : Function.support (postdriveClockCentered Y.dial v s) ⊆ S := by
    intro t ht
    by_contra h
    have hzero : postdriveClockProfile Y.dial v (s, t + Y.dial.T / 2) = 0 := by
      apply postdriveClockProfile_zero Y.dial hr v
      rintro ⟨hl, hu⟩
      apply h
      exact ⟨by linarith, by linarith⟩
    exact ht (by rw [postdriveClockCentered, hzero, smul_zero])
  intro t ht
  have h := closure_minimal hsupport isClosed_Icc ht
  exact ⟨by linarith [h.1, hmargin.1], by linarith [h.2, hmargin.2]⟩

/-- The omitted resonant mode norms on a postdrive slice, with one physical
momentum insertion in the second bound. The constants come from the two
specified Lebesgue L² bounds for derivatives of the demodulated column. -/
theorem postdriveClock_spill_rapid (Y : Engine E) (hR : 1 ≤ R) (lower : ℝ)
    (hdial : Y.dial = resonantDial R lower (zero_lt_one.trans_le hR)) {s : ℝ}
    (hs : s ∈ Icc (loadTime R) Y.stop) {v : ℝ × ℝ → E.kit.H.E}
    (hv : ∀ j : ℕ, ContDiff ℝ j v) (N : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbudget :
      let T := Y.dial.T
      let f := postdriveClockCentered Y.dial v s
      let k := 32 * N + 30
      Real.sqrt (∫ t in -T / 2..T / 2, ‖iteratedDeriv k f t‖ ^ 2) ≤ M / width R ^ k ∧
      Real.sqrt (∫ t in -T / 2..T / 2, ‖iteratedDeriv (k + 1) f t‖ ^ 2) ≤
        M / width R ^ (k + 1)) :
    let a := clockColumnCoefficient Y.dial.T Y.dial.pos (postdriveClockCentered Y.dial v s)
    clockSpillNorm R lower a ≤ M * R ^ (-(N : ℝ)) ∧
    clockSpillPhysicalNorm R (zero_lt_one.trans_le hR) lower a ≤ 2 * (M * R ^ (-(N : ℝ))) := by
  let f := postdriveClockCentered Y.dial v s
  let ξ := resonantDial R lower (zero_lt_one.trans_le hR)
  have hT : Y.dial.T = ξ.T := congrArg Dial.T hdial
  have hf (j : ℕ) : ContDiff ℝ j f := postdriveClockCentered_contDiff Y.dial (hv j) s
  have hsupport : tsupport f ⊆ Ioo (-ξ.T / 2) (ξ.T / 2) := by
    rw [← hT]
    exact postdriveClockCentered_support Y hR hs v
  have hparseval (j : ℕ) : clockColumnParseval ξ.T ξ.pos f (iteratedDeriv j f) j :=
    clockColumnParseval_smooth_supported ξ.pos hf hsupport j
  have hzero (j : ℕ) :
      clockColumnParseval ξ.T ξ.pos (fun _ : ℝ => (0 : E.kit.H.E)) (fun _ => 0) j := by
    unfold clockColumnParseval clockCoefficientMoment clockColumnCoefficient
    simp [fourierCoeffOn_eq_integral]
  have hderiv :
      let k := 32 * N + 30
      Real.sqrt (∫ t in -ξ.T / 2..ξ.T / 2, ‖iteratedDeriv k f t‖ ^ 2) ≤ M / width R ^ k ∧
      Real.sqrt (∫ t in -ξ.T / 2..ξ.T / 2, ‖iteratedDeriv (k + 1) f t‖ ^ 2) ≤
        M / width R ^ (k + 1) := by
    rw [← hT]
    exact hbudget
  have h := clockColumn_spill_rapid_of_parseval hR lower f (fun _ => 0) (fun _ => 0) N
    (A := 0) hM
    ⟨(hf 0).continuous.intervalIntegrable _ _, continuous_const.intervalIntegrable _ _⟩
    hparseval ⟨hzero 0, hzero 1⟩ (by simp) hderiv
  have hcoeff {a b : ℝ} (e : a = b) (ha : 0 < a) (hb : 0 < b) :
      clockColumnCoefficient a ha f = clockColumnCoefficient b hb f := by
    subst b
    rfl
  dsimp only
  rw [hcoeff hT Y.dial.pos ξ.pos]
  simpa only [add_zero, mul_zero] using h

end QG.Scalar.Records
