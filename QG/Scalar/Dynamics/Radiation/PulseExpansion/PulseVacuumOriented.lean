import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseVacuumPrice
import QG.Scalar.Fields.Returns.Laws.Many

/-! The oriented expansion on a moderate scalar pulse from the signed
ideal motion, including the spectral identification at both columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral Fields
open private inner_residual_error from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseVacuumTaylor

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The residual motion used at quiet counts. The only derivatives
away from zero are on the free-clock word in the inner coordinates.
The final displacement is fitted before dilation. -/
def ScalarPulseMotion (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (Z : Unitary x.H x.H) : Prop :=
  ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)), ScalarOnly (amplitude c.hbar z) →
    ∀ {L b : ℕ → ℝ}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) →
    (∀ᶠ n in atTop, (L n)^(-(2*(7/2:ℝ)+3)) ≤ closingRareScale L b n) →
    ∃ (y : ℕ → Amp) (g : ℕ → ℝ → Amp) (q : ℕ → ℝ → ℂ),
      FittedReturn e (closingPulse c T z hz) b y ∧ (∀ n, Amplitude (toAmp c (y n))) ∧
      (∀ n t, ‖q n t‖ = 1) ∧ ∀ᶠ n in atTop,
        g n (b n) = L n • toAmp c (y n) ∧
        InnerTaylor x A S B Z T (amplitude c.hbar z) (L n) (b n) (g n) (q n)

/-- In the physical output frame use a single strength-dependent phase and
a fitted displacement. The auxiliary column is a two-particle approximation
to the same spectral derivative. -/
def ScalarPulseComparison (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (Z : Unitary x.H x.H) : Prop :=
  ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)), ScalarOnly (amplitude c.hbar z) →
    ∀ {L b : ℕ → ℝ}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) →
    (∀ᶠ n in atTop, (L n)^(-(2*(7/2:ℝ)+3)) ≤ closingRareScale L b n) →
    let d := closingPulse c T z hz
    let P n := innerIdentification x Z (x.J.trans x.energyMap) (L n)
    let u n := rareReturn_exitDerivative w d (L n)
    ∀ v : ℕ → x.H.E, (∀ᶠ n in atTop, (∀ m ≠ 2, S.wave m (v n) =ᵐ[volume] 0) ∧
      ‖v n‖ ≤ (L n)^(1/8:ℝ) ∧ ‖(P n).symm (u n)-v n‖ ≤ 2*(L n)^(-(1/2:ℝ))) →
    ∃ (y : ℕ → Amp) (q : ℕ → ℂ),
      FittedReturn e d b y ∧ (∀ n, Amplitude (toAmp c (y n))) ∧
      (∀ n, ‖q n‖ = 1) ∧ ∀ᶠ n in atTop, ∃ a : x.H.E,
        ‖q n • closingSpectralRun w d (L n) (b n) x.F.o -
          P n (S.displacement (L n • toAmp c (y n)) a)‖ ≤ (L n)^(-(1/2:ℝ))*|b n| ∧
        ‖a - S.vac - b n • (P n).symm (u n)‖ ≤
          (L n)^(1/8:ℝ)*(b n)^2/2 + |b n| * (L n)^(-(1/4:ℝ))

theorem ScalarPulseMotion.comparison {w : Field x} {e : Canonical.Background x}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis} {Z : Unitary x.H x.H}
    (hMotion : ScalarPulseMotion e A S B Z) (hx : x.θ.boundary = A.boundary S B)
    (ha : Assigned x f) (hZ : InnerBounds x A S B Z) :
    ScalarPulseComparison w e S Z := by
  intro T z hz hScalar L b hsmall hs hRange d P u _ _
  obtain ⟨y,g,q,hFit,hy,hq,hMotion⟩ := hMotion T z hz hScalar hsmall hs hRange
  have hVacuum := innerPulse_vacuum w A S B hx ha T z hz Z hZ.vacuum hZ.clock
    hsmall.1 (hZ.wait hz hsmall.1 (boundedCounts_of_tendsto hs))
  have hTaylor := hsmall.1.eventually (inner_taylor_opening w A S B hx ha T z hz Z hZ)
  refine ⟨y,fun n => q n (b n),hFit,hy,fun n => hq n _,?_⟩
  filter_upwards [hsmall.1.eventually_ge_atTop 1,hVacuum,hMotion,hTaylor]
    with n hL hVacuum ⟨hg,hMotion⟩ hTaylor
  have hRestore := inner_residual_error w A S B T z hz Z (L n) (g n) (q n) (b n) (hq n _)
  rw [hg] at hRestore
  refine ⟨_,hRestore.le.trans hVacuum,(hTaylor (b n) (g n) (q n) (hq n) hMotion).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (abs_nonneg _))

set_option maxHeartbeats 1300000 in
/-- Use the same phase for all spectral weights below a half power. -/
theorem scalarPulse_oriented_of_comparison (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (ha : Assigned x f) {p : Packets x} {collision : CollisionData} {full : Bool}
    (hGen : GeneratorLaw p collision full) (hRadial : RadialGroup.RadialEnds f)
    (hPart : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (Z : Unitary x.H x.H) (hZ : InnerBounds x A S B Z)
    (hMotion : ScalarPulseComparison w e S Z)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (hScalar : ScalarOnly (amplitude c.hbar z))
    {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    {L b : ℕ → ℝ} (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (hRange : ∀ᶠ n in atTop, (L n)^(-(2*(7/2:ℝ)+3)) ≤ closingRareScale L b n)
    (D : RareGapCut) :
    let d := closingPulse c T z hz
    let hd := closingPulse_closing c T z hz
    (∀ m : ℕ, ∃ K, ∀ᶠ n in atTop,
      x.F.energy.graphBound m (closingSpectralRun w d (L n) (b n) x.F.o) K) →
    (∃ F : ℕ → ℝ, subpower atTop L F 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w d (L n)-rareReturn_filteredPairColumn S d hd D (L n))
        (F n/L n)) →
    (∀ᶠ l : ℝ in atTop, let u := rareReturn_filteredPairColumn S d hd D l
      ‖(innerIdentification x Z (x.J.trans x.energyMap) l).symm u-u‖ ≤ l^(-(1/2:ℝ))) →
    ClosingListPulseOriented w S d r L b := by
  intro d hd hQuiet hOpening hPair
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  have ho : x.F.o = S.vac := by rw [hF]; rfl
  let P n := innerIdentification x Z (x.J.trans x.energyMap) (L n)
  let v n := rareReturn_filteredPairColumn (x := x) S d hd D (L n)
  have hApprox := inner_filtered_pair_approx w S d hd D P hsmall.1
    (hsmall.1.eventually hPair) hOpening
  have hv := softReadout_filteredPair_support_norm S d hd D hsmall.1
  obtain ⟨y,q,hFit,hy,hq,hMotion⟩ := hMotion T z hz hScalar hsmall hs hRange v (by
    filter_upwards [hv,hApprox] with n h h'
    exact ⟨h.1,h.2,h'⟩)
  obtain ⟨N,hN,hSingle⟩ := softReadout_fittedSingle ha hGen hRadial S hF Z hZ.ends hPart
    hr hsmall hs hFit hy
  refine closingList_rareOriented_of_fittedIdealNorm w S hF d hd D e hr hsmall hs
    (by norm_num : 0 < 2*(7/2:ℝ)+3) (by norm_num : 0 < (1/4:ℝ))
    (by positivity : 0 ≤ 8+max (N^2) (54*N)) hRange q hq hFit hQuiet hOpening ?_
  filter_upwards [hsmall.1.eventually_ge_atTop 1,hSingle,hApprox,hMotion,hv] with
    n hL hSingle hApprox ⟨a,hW,ha'⟩ ⟨hu,huN⟩
  obtain ⟨hG,hGN,hv,hv₀,_,_,hs',hg',hPv⟩ := hSingle
  have hP : P n S.vac = S.vac :=
    innerIdentification_vacuum S hF ha Z hZ.vacuum (zero_lt_one.trans_le hL)
  rw [← hg'] at hW
  have hPrice := inner_vacuum_price_quarter S (P n) hP hL (b := b n) rfl hs' hG hGN hv hv₀
    hPv hu huN hApprox hW ha'
  dsimp only
  rw [show q n • closingSpectralRun w d (L n) (b n) x.F.o - x.F.o =
      q n • closingSpectralRun w d (L n) (b n) x.F.o - S.vac by rw [ho]]
  exact hPrice

/-- The differentiated inner motion is sufficient for the same conclusion. -/
theorem scalarPulse_oriented_of_inner (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (ha : Assigned x f) {p : Packets x} {collision : CollisionData} {full : Bool}
    (hGen : GeneratorLaw p collision full) (hRadial : RadialGroup.RadialEnds f)
    (hPart : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (Z : Unitary x.H x.H) (hZ : InnerBounds x A S B Z)
    (hMotion : ScalarPulseMotion e A S B Z)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (hScalar : ScalarOnly (amplitude c.hbar z))
    {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    {L b : ℕ → ℝ} (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (hRange : ∀ᶠ n in atTop, (L n)^(-(2*(7/2:ℝ)+3)) ≤ closingRareScale L b n)
    (D : RareGapCut) :
    let d := closingPulse c T z hz
    let hd := closingPulse_closing c T z hz
    (∀ m : ℕ, ∃ K, ∀ᶠ n in atTop,
      x.F.energy.graphBound m (closingSpectralRun w d (L n) (b n) x.F.o) K) →
    (∃ F : ℕ → ℝ, subpower atTop L F 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w d (L n)-rareReturn_filteredPairColumn S d hd D (L n))
        (F n/L n)) →
    (∀ᶠ l : ℝ in atTop, let u := rareReturn_filteredPairColumn S d hd D l
      ‖(innerIdentification x Z (x.J.trans x.energyMap) l).symm u-u‖ ≤ l^(-(1/2:ℝ))) →
    ClosingListPulseOriented w S d r L b := by
  intro d hd hQuiet hOpening hPair
  exact scalarPulse_oriented_of_comparison w e A S B hx ha hGen hRadial hPart Z hZ
    (hMotion.comparison hx ha hZ) T z hz hScalar hr hsmall hs hRange D hQuiet hOpening hPair

end QG.Scalar.Dynamics.Radiation
