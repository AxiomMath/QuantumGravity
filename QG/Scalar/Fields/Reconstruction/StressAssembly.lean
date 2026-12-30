import QG.Scalar.Fields.Reconstruction.ReadingTransfer
import QG.Scalar.Fields.Operators.OrientedSource
import QG.Scalar.Fields.Reconstruction.SourceFlight
import QG.Scalar.Fields.Reconstruction.SlowRank
import QG.Scalar.Fields.Reconstruction.ReadingBuffer
import QG.Scalar.Fields.Reconstruction.ReadingOrbit
import QG.Scalar.Fields.Reconstruction.ReadingRank
import QG.Scalar.Fields.Slices.Source

/-! Slow-rank assembly of the canonical stress test from smooth symbols. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields
open ScalarModel

variable {c : Constants} {x : Realized c} {n : ℕ}

/-- Coordinates read at the actual date of a signed wait. -/
def stressCoordinates (e : Canonical.Background x) (b : ℕ → Amp) (i : ℕ)
    (d : History) (s : ℝ) : Fin n → ℝ :=
  fun j => ell c (coordinate c b j) (Canonical.segment e d i s)

/-- The classical scalar response of a finite-rank perturbation. -/
def stressSymbolDensity (e : Canonical.Background x) (b : ℕ → Amp)
    (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (i : ℕ) (d : History) (s : ℝ) : ℝ :=
  (-2 : ℝ) * deriv (fun a => A a s (stressCoordinates e b i d s)) 0

/-- The datum needed from the stationary problem at each fixed rank. -/
def SmoothStressSymbol (e : Canonical.Background x) (b : ℕ → Amp)
    (D : Set History) (i : ℕ) (m : Metric4) (η : ℝ)
    (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  Canonical.Perturbation e b m D i η A ∧
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (Fin n → ℝ) => A p.1.1 p.1.2 p.2) ∧
    (∃ K : Set (Fin n → ℝ), IsCompact K ∧ ∀ a s z, z ∉ K → A a s z = 0) ∧
    ∀ s, deriv (fun a => A a s 0) 0 = 0

theorem stressSymbolDensity_continuousOn (e : Canonical.Background x)
    {b : ℕ → Amp} (hb : XBasis b) {d : History} (hd : Canonical.Regular e d)
    {i : ℕ} (hi : i < d.length) {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hA : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (Fin n → ℝ) => A p.1.1 p.1.2 p.2)) :
    ContinuousOn (stressSymbolDensity e b A i d) (uIcc 0 (waitTime d i)) := by
  obtain ⟨_, _, _, hsub, hsol, _, _⟩ := Geometry.regularWaitSolved e hd hi
  have hcoords : ContinuousOn (stressCoordinates (n := n) e b i d) (uIcc 0 (waitTime d i)) :=
    continuousOn_pi.mpr fun j => ell_coordinate_continuousOn c hb j.val
      (fun s hs => (hsol.2 s (hsub hs)).1.1)
      (ReadingOrbit.segment_continuousOn_regular hd hi)
  let F (p : (ℝ × ℝ) × (Fin n → ℝ)) := A p.1.1 p.1.2 p.2
  let v : (ℝ × ℝ) × (Fin n → ℝ) := ((1, 0), 0)
  have hF : ContDiff ℝ ∞ F := hA
  have hpartial (s : ℝ) (z : Fin n → ℝ) :
      deriv (fun a => A a s z) 0 = fderiv ℝ F ((0, s), z) v := by
    have ha : HasDerivAt (fun a : ℝ => ((a, s), z)) v 0 :=
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ s)).prodMk (hasDerivAt_const _ z)
    have hdF := (hF.differentiable (by simp) ((0, s), z)).hasFDerivAt
    exact (hdF.comp_hasDerivAt 0 ha).deriv
  have hc : Continuous (fun p => fderiv ℝ F p v) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hr : ContinuousOn (fun s => fderiv ℝ F ((0, s), stressCoordinates e b i d s) v)
      (uIcc 0 (waitTime d i)) :=
    hc.comp_continuousOn ((continuousOn_const.prodMk continuousOn_id).prodMk hcoords)
  apply ((continuousOn_const (c := (-2 : ℝ))).mul hr).congr
  intro s _
  exact congrArg ((-2 : ℝ) * ·) (hpartial s (stressCoordinates e b i d s))

private theorem perturbation_zero (e : Canonical.Background x) {b : ℕ → Amp}
    (hb : XBasis b) {D : Set History} {i : ℕ} {m : Metric4} {η : ℝ} (hη : 0 < η)
    {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} (hA : Canonical.Perturbation e b m D i η A) :
    ∀ s z, A 0 s z = 0 := by
  obtain ⟨χ, _, _, _, hχ⟩ := hA
  intro s z
  by_cases hz : χ z = 0
  · exact (hχ s z).1 hz 0
  · obtain ⟨hy, v, hv, _, hs⟩ := (hχ s z).2 hz
    have ha : |(0 : ℝ)| < η := by simpa only [abs_zero] using hη
    have he := (hs 0 ha).2.2.2
    have hE := (e.constrained (combination b z) hy.ball (combination_smoothEnergy hb z)).2.2.1
    simp only [zero_smul, hv] at he
    change A 0 s z = χ z *
      (Canonical.Energy.action c (combination b z) 0 (e.lift (combination b z)) -
        e.E (combination b z)) at he
    rwa [← hE, sub_self, mul_zero] at he

private theorem marked_rms_at_date (w : Field x) (e : Canonical.Background x)
    {b : ℕ → Amp} (hb : XBasis b) {D : Set History} (hD : Canonical.GoodFamily e D)
    {i : ℕ} (hi : ∀ d ∈ D, i < d.length)
    (hm : ∀ f, Probe c f → ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f) :
    ∀ ξ : Fin n → ℝ, ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D, ∀ s ∈ interior d i,
      rms (w.Φ (responseProbe L (rankTest c b ξ))) (run w L (atDate d i s) x.o)
        (∑ j, ξ j * stressCoordinates e b i d s j) δ := by
  intro ξ δ hδ
  filter_upwards [hm (rankTest c b ξ) (rankTest_probe c hb ξ) δ hδ] with L hL
  intro d hd s hs
  have hr := hL d hd (atDate d i s) (date_mark d (hi d hd) hs).1
  have hy := (segment_branch e (regular_of_goodFamily e hD hd) (hi d hd) hs).ball.1
  rw [follow_date e (hi d hd) hs, ell_rankTest c hb ξ hy] at hr
  exact hr

theorem stress_waitTime_bounded (e : Canonical.Background x)
    {D : Set History} (hD : Canonical.GoodFamily e D) (i : ℕ) :
    ∃ T ≥ (0 : ℝ), ∀ d ∈ D, |waitTime d i| ≤ T := by
  obtain ⟨T, hT⟩ := ((goodFamily_waitTime_compact hD i).image continuous_abs).bddAbove
  refine ⟨max T 0, le_max_right _ _, fun d hd => ?_⟩
  exact (hT ⟨waitTime d i, ⟨d, hd, rfl⟩, rfl⟩).trans (le_max_left _ _)

/-- Actual smooth perturbations with a common source radius and uniformly convergent signed
classical integrals give the canonical stress test, using its original slow rank and vacuum
subtraction. -/
theorem stressTest_of_smooth_symbols (w : Field x) (e : Canonical.Background x) (b : ℕ → Amp)
    (hfield : ∀ D, Canonical.GoodFamily e D → ∀ f, Probe c f →
      ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L δ d f)
    (hsymbols : ∀ D, Canonical.GoodFamily e D → ∀ i m, MetricSource m →
      Inside D i (tsupport m) → XBasis b →
      ∃ η > (0 : ℝ), ∃ A : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ,
        (∀ n, SmoothStressSymbol e b D i m η (A n)) ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ d ∈ D,
          |(∫ s in (0 : ℝ)..(waitTime d i), stressSymbolDensity e b (A n) i d s) -
            Canonical.orientedStress e m d i| < ε) :
    Canonical.StressTest w e b := by
  intro D hD i m hm hin hb
  obtain ⟨η, hη, A, hA, hlimit⟩ := hsymbols D hD i m hm hin hb
  obtain ⟨T, hT, hbound⟩ := stress_waitTime_bounded e hD i
  have hi (d : History) (hd : d ∈ D) : i < d.length := (hin.2 d hd).1
  let A' (n : ℕ) (s : ℝ) (z : Fin n → ℝ) := deriv (fun a => A n a s z) 0
  let J (n : ℕ) (d : History) (s : ℝ) := stressSymbolDensity e b (A n) i d s
  let readout (n : ℕ) (d : History) := ∫ s in (0 : ℝ)..(waitTime d i), J n d s
  have hflight (n : ℕ) (L : ℝ) : ∃ (U : ℝ → ℝ → Unitary x.H x.H) (R Q : ℝ → Op x.H),
      SourceFlight w b (max L 1) η (A n) U ∧
      (∀ s, PositiveQuant w b (max L 1) (A' n s) (Q s)) ∧
      Continuous Q ∧
      (∀ t v, R t v = (-2 : ℝ) • ∫ s in (0 : ℝ)..t,
        (x.wait (max L 1 * s)).symm (Q s (x.wait (max L 1 * s) v))) ∧
      ∀ t v, HasDerivAt (fun a => (U 0 t).symm (U a t v))
        ((Complex.I * ((max L 1) ^ 2 / (2 * c.hbar) : ℝ)) • R t v) 0 := by
    obtain ⟨_, hs, ⟨K, hK, hKz⟩, _⟩ := hA n
    exact sourceFlight_of_smooth_symbol w hb (zero_lt_one.trans_le (le_max_right L 1)) hη
      (A n) hs hK hKz (perturbation_zero e hb hη (hA n).1)
  choose U R Q hU hQ hQc hR hdiff using hflight
  have hLlarge : ∀ᶠ L : ℝ in atTop, 1 ≤ L := eventually_ge_atTop 1
  have hresponse (n : ℕ) : ∀ ε > 0, ∀ᶠ L in atTop, ∀ d ∈ D,
      let t := waitTime d i
      let v := run w L (atDate d i 0) x.o
      ‖R n L t v - (ev x.o (R n L t) + (readout n d : ℂ)) • v‖ < ε := by
    obtain ⟨_, hs, hK, hz⟩ := hA n
    obtain ⟨K, hK, hKz⟩ := hK
    obtain ⟨B, hB, _, hBg⟩ :=
      sourceDerivative_fourier_majorant (A n) hs hK hKz
        (isCompact_Icc (α := ℝ) (a := -T) (b := T))
    exact oriented_response_of_integrable_readout w b hb D i hT hbound hi
      (A' n) (Q n) (R n) (stressCoordinates e b i) B hB hBg (fun s _ => hz s)
      (hLlarge.mono fun L hL => ⟨by simpa only [max_eq_left hL] using hQ n L, hQc n L⟩)
      (hLlarge.mono fun L hL => by simpa only [max_eq_left hL] using hR n L)
      (marked_rms_at_date w e hb hD hi (hfield D hD)) (J n)
      (fun d hd => (stressSymbolDensity_continuousOn e hb
        (regular_of_goodFamily e hD hd) (hi d hd) hs).intervalIntegrable) (fun _ _ _ _ => rfl)
  let tol (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have htol (k : ℕ) : 0 < tol k := by dsimp only [tol]; positivity
  obtain ⟨q, hq, hselect⟩ := slow_rank_countable b c
    (fun k n L => ∀ d ∈ D,
      let t := waitTime d i
      let v := run w L (atDate d i 0) x.o
      ‖R n L t v - (ev x.o (R n L t) + (readout n d : ℂ)) • v‖ < tol k)
    (fun k n => hresponse n (tol k) (htol k))
  refine ⟨η, hη, q, hq, (fun L => A (q L)), (fun L => U (q L) L), (fun L => R (q L) L), ?_, ?_⟩
  · filter_upwards [hLlarge] with L hL
    exact ⟨(hA (q L)).1, by simpa only [max_eq_left hL] using hU (q L) L,
      by simpa only [max_eq_left hL] using hdiff (q L) L⟩
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    have htolε : tol k < ε / 2 := hk
    filter_upwards [hselect, hq.1.eventually_ge_atTop k,
      hq.1.eventually (hlimit (ε / 2) (half_pos hε))] with L hsel hqk happrox
    intro d hd
    let t := waitTime d i
    let v := run w L (atDate d i 0) x.o
    let S := R (q L) L t
    let a := readout (q L) d
    let σ := Canonical.orientedStress e m d i
    have hv : ‖v‖ = 1 := by dsimp only [v]; rw [LinearIsometryEquiv.norm_map, vacuum_norm]
    have he : S v - (ev x.o S + (σ : ℂ)) • v =
        (S v - (ev x.o S + (a : ℂ)) • v) + (a - σ) • v := by
      simp only [add_smul, Complex.coe_smul, sub_smul]
      abel
    change ‖S v - (ev x.o S + (σ : ℂ)) • v‖ < ε
    rw [he]
    have hnorm : ‖(a - σ) • v‖ = |a - σ| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    rw [← add_halves ε]
    exact (norm_add_le _ _).trans_lt (add_lt_add
      ((hsel k hqk d hd).trans htolε) (hnorm.trans_lt (happrox d hd)))

end QG.Scalar.Fields
