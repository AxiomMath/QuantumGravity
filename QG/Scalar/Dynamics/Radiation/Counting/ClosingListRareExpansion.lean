import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareColumns
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListExit
import QG.Scalar.Fields.Returns.Laws.FiniteCounts
import QG.Spectral.PowerLimits

/-! The oriented spectral expansion along a scalar closing history. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private energyMap_wait undilate_free from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private leadingGraphs from QG.Scalar.Fields.Returns.Laws.RareLeading
open private ordinary_free_add from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm

variable {c : Constants} {x : Realized c}

private def spectralCoordinates (x : Realized c) (L : ℝ) : Unitary x.H x.H :=
  x.energyMap.trans (x.F.scaling L).symm

/-- The physical exit conjugated to the comoving joint-spectral coordinates. -/
def closingSpectralRun (w : Field x) (d : History) (L b : ℝ) : Unitary x.H x.H :=
  ((spectralCoordinates x L).symm.trans (exitRun w d L b)).trans (spectralCoordinates x L)

theorem closingSpectralRun_apply (w : Field x) (d : History) (L b : ℝ) (v : x.H.E) :
    closingSpectralRun w d L b v =
      spectralCoordinates x L (exitRun w d L b ((spectralCoordinates x L).symm v)) := rfl

theorem closingSpectralRun_vacuum (w : Field x) (d : History)
    (hVac : x.energyMap x.o = x.F.o) {L : ℝ} (hL : 0 < L) (b : ℝ) :
    closingSpectralRun w d L b x.F.o =
      (x.F.scaling L).symm (x.energyMap (exitRun w d L b x.o)) := by
  have hv : spectralCoordinates x L x.o = x.F.o := by
    change (x.F.scaling L).symm (x.energyMap x.o) = x.F.o
    rw [hVac, LinearIsometryEquiv.symm_apply_eq]
    rw [← x.Q.vacuum, scaling_vacuum x hL]
  rw [closingSpectralRun_apply, ← (spectralCoordinates x L).symm_apply_apply x.o, hv]
  rfl

theorem closingSpectralRun_peel (w : Field x) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History)
    {L : ℝ} (hL : 0 < L) (b : ℝ) (v : x.H.E) :
    closingSpectralRun w (closingRest c T z hz u t tail) L b
      (closingSpectralRun w (closingPulse c T z hz) L b v) =
      cis (closingListWeylAngle c T z hz u L b) •
        closingSpectralRun w ((z, T) :: (u, t) :: tail) L b v := by
  simp only [closingSpectralRun_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [closingList_exit_peel w T z hz u t tail hL, map_smul]

private theorem closingSpectralRun_nil (w : Field x) (L b : ℝ) (v : x.H.E) :
    closingSpectralRun w [] L b v = v := by
  simp only [closingSpectralRun_apply, closingList_exit_nil, LinearIsometryEquiv.apply_symm_apply]

private theorem closingSpectralRun_singleton (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {z : Label} {t : ℝ} (hd : closing c [(z, t)])
    {L : ℝ} (hL : 0 < L) (b : ℝ) (v : x.H.E) :
    closingSpectralRun w [(z, t)] L b v = x.F.free t v := by
  rw [closingSpectralRun_apply, closingList_exit_singleton w hd]
  change (x.F.scaling L).symm (x.energyMap (x.wait (L * t) ((spectralCoordinates x L).symm v))) = _
  rw [energyMap_wait, undilate_free S hF hL]
  change x.F.free t (spectralCoordinates x L ((spectralCoordinates x L).symm v)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem free_zero_time (v : x.H.E) : x.F.free 0 v = v := by
  rw [← translations_time, neg_zero]
  exact translations_zero x.F.charge v

private theorem free_vacuum_column (t : ℝ) : x.F.free t x.F.o = x.F.o := by
  rw [← x.Q.vacuum, free_vacuum]

/-- The small scale for the vector error prior to taking its spectral law. -/
def closingRareScale (L b : ℕ → ℝ) (n : ℕ) : ℝ := |b n| + |countScale L b n|

private theorem closingRareScale_pos {L b : ℕ → ℝ} (hsmall : SmallSignal L b) :
    ∀ᶠ n in atTop, 0 < closingRareScale L b n := by
  filter_upwards [hsmall.2.eventually (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))] with n hn
  exact add_pos_of_pos_of_nonneg (abs_pos.mpr hn) (abs_nonneg _)

/-- The normalized pulse difference retains the vacuum phase of the
oriented column and divides by the sum of the two physical scales. -/
def closingRareDifference (w : Field x) (d : History) (L b : ℕ → ℝ)
    (q : ℕ → ℂ) (n : ℕ) : x.H.E :=
  ((closingRareScale L b n : ℂ)⁻¹) • (q n • closingSpectralRun w d (L n) (b n) x.F.o - x.F.o)

private def normalizedLeading (L b : ℕ → ℝ) (v u : x.H.E) (n : ℕ) : x.H.E :=
  ((closingRareScale L b n : ℂ)⁻¹) • ((countScale L b n : ℂ) • v + (b n : ℂ) • u)

/-- The oriented vacuum expansion before the rare probability is formed.
The same phase is used in each strictly sub-half-order graph. -/
structure ClosingListRareExpansion (w : Field x) (d : History) (L b : ℕ → ℝ)
    (q : ℕ → ℂ) (v u : x.H.E) : Prop where
  unit_phase : ∀ n, ‖q n‖ = 1
  strong : ∀ y, Tendsto (fun n => q n • closingSpectralRun w d (L n) (b n) y)
    atTop (𝓝 (x.F.free (duration d) y))
  remainder : ∀ p ∈ Ico (0 : ℝ) (1/2), ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
    x.F.energy.graphBound p (closingRareDifference w d L b q n - normalizedLeading L b v u n) δ

/-- The higher-order price needed only on the actual normalized pulse
differences carried by a freely closed scalar suffix. -/
def ClosingListRareSuffixCarry (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (L b : ℕ → ℝ) : Prop :=
  ∀ (d : History), closing c d → scalarList c d →
    ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)),
      ScalarOnly (amplitude c.hbar z) →
    ∀ {r v u q}, Canonical.ReturnWave B (closingPulse c T z hz) r →
      ClosingListRareColumns S (closingPulse c T z hz) r v u →
      ClosingListRareExpansion w (closingPulse c T z hz) L b q v u →
      ∀ p ∈ Ico (0 : ℝ) (1/2), ∃ C : ℝ, ∀ᶠ n in atTop,
        x.F.energy.graphBound p
          (closingSpectralRun w d (L n) (b n)
            (closingRareDifference w (closingPulse c T z hz) L b q n)) C

private theorem graphBound_add_rare {E : Spectrum x.H} {p C D : ℝ} {v u : x.H.E}
    (hv : E.graphBound p v C) (hu : E.graphBound p u D) : E.graphBound p (v + u) (C + D) := by
  obtain ⟨a, ha, hNa⟩ := hv
  obtain ⟨b, hb, hNb⟩ := hu
  exact ⟨a + b, graphMem.mpr ((E.power p).graph.add_mem (graphMem.mp ha) (graphMem.mp hb)),
    (norm_add_le _ _).trans (add_le_add hNa hNb)⟩

private theorem graphBound_smul_rare {E : Spectrum x.H} {p C : ℝ} {v : x.H.E}
    (a : ℂ) (hv : E.graphBound p v C) : E.graphBound p (a • v) (‖a‖ * C) := by
  obtain ⟨y, hy, hN⟩ := hv
  exact ⟨a • y, graphMem.mpr ((E.power p).graph.smul_mem a (graphMem.mp hy)),
    (norm_smul a y).trans_le (mul_le_mul_of_nonneg_left hN (norm_nonneg a))⟩

private theorem graphBound_free_rare {p C : ℝ} {v : x.H.E}
    (t : ℝ) (h : x.F.energy.graphBound p v C) :
    x.F.energy.graphBound p (x.F.free t v) C := by
  obtain ⟨y, hy, hN⟩ := h
  refine ⟨x.F.free t y, boundedPreserves (powerMeas p) (forwardBB c.hbar t) hy, ?_⟩
  rwa [← translations_time x.F t, (translations x.F.charge c.hbar (-t, 0)).norm_map]

private theorem graphBound_zero_rare (p : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    x.F.energy.graphBound p 0 D :=
  ⟨0, graphMem.mpr (x.F.energy.power p).graph.zero_mem, by simpa only [norm_zero] using hD⟩

private theorem graphBound_radius_rare {p C D : ℝ} {v : x.H.E}
    (h : x.F.energy.graphBound p v C) (hle : C ≤ D) : x.F.energy.graphBound p v D := by
  obtain ⟨y, hy, hN⟩ := h
  exact ⟨y, hy, hN.trans hle⟩

private theorem graphBound_to_norm_rare {C : ℝ} {v : x.H.E}
    (h : x.F.energy.graphBound 0 v C) : ‖v‖ ≤ C := by
  obtain ⟨y, hy, hN⟩ := h
  rw [powerZero] at hy
  rwa [hy]

private theorem remainder_norm_tendsto {w : Field x} {d : History} {L b : ℕ → ℝ}
    {q : ℕ → ℂ} {v u : x.H.E} (h : ClosingListRareExpansion w d L b q v u) :
    Tendsto (fun n => closingRareDifference w d L b q n - normalizedLeading L b v u n)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.remainder 0 (by norm_num) (ε / 2) (half_pos hε)] with n hn
  rw [dist_zero_right]
  exact (graphBound_to_norm_rare hn).trans_lt (half_lt_self hε)

private theorem normalizedLeading_eq (L b : ℕ → ℝ) (v u : x.H.E) (n : ℕ) :
    normalizedLeading L b v u n =
      (((countScale L b n / closingRareScale L b n : ℝ) : ℂ)) • v +
        (((b n / closingRareScale L b n : ℝ) : ℂ)) • u := by
  simp only [normalizedLeading, smul_add, smul_smul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [mul_comm _ ((countScale L b n : ℝ) : ℂ), mul_comm _ ((b n : ℝ) : ℂ)]

private theorem leading_ratios_le {L b : ℕ → ℝ} {n : ℕ} (hn : 0 < closingRareScale L b n) :
    ‖((countScale L b n / closingRareScale L b n : ℝ) : ℂ)‖ ≤ 1 ∧
      ‖((b n / closingRareScale L b n : ℝ) : ℂ)‖ ≤ 1 := by
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hn, div_le_one₀ hn]
  exact ⟨le_add_of_nonneg_left (abs_nonneg _), le_add_of_nonneg_right (abs_nonneg _)⟩

private theorem normalizedLeading_bounded (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {B : Canonical.Background x} {d : History} (hd : closing c d) {r : Amp}
    (hr : Canonical.ReturnWave B d r) {v u : x.H.E}
    (hCol : ClosingListRareColumns S d r v u)
    {L b : ℕ → ℝ} (hsmall : SmallSignal L b) {p : ℝ} (hp : p ∈ Ico (0 : ℝ) (1/2)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, x.F.energy.graphBound p (normalizedLeading L b v u n) C := by
  have hj : 2*p ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  obtain ⟨y, z, hy, hz⟩ := leadingGraphs S d hd hr.1 hr.2.1 hCol.single hCol.single_only
    hCol.pair hCol.pair_only hj
  rw [show 2 * p / 2 = p by ring, ← hF] at hy hz
  refine ⟨‖y‖ + ‖z‖, ?_⟩
  filter_upwards [closingRareScale_pos hsmall] with n hn
  rw [normalizedLeading_eq]
  apply graphBound_radius_rare (graphBound_add_rare
    (graphBound_smul_rare _ ⟨y, hy, le_rfl⟩) (graphBound_smul_rare _ ⟨z, hz, le_rfl⟩))
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg y) (leading_ratios_le hn).1)
    (mul_le_of_le_one_left (norm_nonneg z) (leading_ratios_le hn).2)

private theorem graph_small_of_norm_of_upper {p P C : ℝ} (hp : 0 ≤ p) (h : p < P)
    {u : ℕ → x.H.E} (hNorm : Tendsto u atTop (𝓝 0))
    (hUpper : ∀ᶠ n in atTop, x.F.energy.graphBound P (u n) C) :
    ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, x.F.energy.graphBound p (u n) δ := by
  classical
  have hE := (freeOrbit x.F c.quantum).positive
  let A := x.F.energy.power p
  let v (n : ℕ) := if hn : u n ∈ A.domain then A ⟨u n, hn⟩ else 0
  have hv : ∀ᶠ n in atTop, Graph A (u n) (v n) := by
    filter_upwards [hUpper] with n hn
    obtain ⟨y, hy, _⟩ := hn
    have hMem : u n ∈ A.domain := powerDomainAnti hE h.le hy.choose
    exact ⟨hMem, by simp only [v, hMem, dite_true]⟩
  have hz : Graph A 0 0 := graphMem.mpr A.graph.zero_mem
  have hlim := fixedPowerLimit hE hp h hNorm hUpper hv hz
  intro δ hδ
  filter_upwards [hv, Metric.tendsto_nhds.mp hlim δ hδ] with n hn hN
  exact ⟨v n, hn, by simpa only [dist_zero_right] using hN.le⟩

private def orientedRun (w : Field x) (d : History) (L b : ℕ → ℝ) (q : ℕ → ℂ)
    (n : ℕ) : Op x.H :=
  q n • unitaryOp (closingSpectralRun w d (L n) (b n))

private theorem orientedRun_norm (w : Field x) (d : History) (L b : ℕ → ℝ) (q : ℕ → ℂ)
    (n : ℕ) (hq : ‖q n‖ = 1) (v : x.H.E) :
    ‖orientedRun w d L b q n v‖ = ‖v‖ := by
  change ‖q n • closingSpectralRun w d (L n) (b n) v‖ = _
  rw [norm_smul, hq, one_mul, LinearIsometryEquiv.norm_map]

private theorem orientedRun_dist (w : Field x) (d : History) (L b : ℕ → ℝ) (q : ℕ → ℂ)
    (n : ℕ) (hq : ‖q n‖ = 1) (v u : x.H.E) :
    dist (orientedRun w d L b q n v) (orientedRun w d L b q n u) = dist v u := by
  rw [dist_eq_norm, ← map_sub, orientedRun_norm _ _ _ _ _ _ hq, dist_eq_norm]

private theorem bounded_smul_zero {a : ℕ → ℂ} {u : ℕ → x.H.E}
    (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ 1) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => a n • u n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hu.norm)
  filter_upwards [ha] with n hn
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

private theorem orientedRun_moving_error (w : Field x) {d p : History} {L b : ℕ → ℝ}
    {q₁ q₂ : ℕ → ℂ} {v₁ v₂ u₁ u₂ : x.H.E} (hsmall : SmallSignal L b)
    (h₁ : ClosingListRareExpansion w p L b q₁ v₁ u₁)
    (h₂ : ClosingListRareExpansion w d L b q₂ v₂ u₂) :
    Tendsto (fun n => (orientedRun w d L b q₂ n - x.F.free (duration d))
        (closingRareDifference w p L b q₁ n)) atTop (𝓝 0) := by
  let A (n : ℕ) := orientedRun w d L b q₂ n - x.F.free (duration d)
  let E (n : ℕ) := closingRareDifference w p L b q₁ n - normalizedLeading L b v₁ u₁ n
  have hFixed (v : x.H.E) : Tendsto (fun n => A n v) atTop (𝓝 0) := by
    have h := (h₂.strong v).sub (tendsto_const_nhds (x := x.F.free (duration d) v))
    change Tendsto (fun n => q₂ n • closingSpectralRun w d (L n) (b n) v -
      x.F.free (duration d) v) atTop (𝓝 0)
    simpa only [sub_self] using h
  have hErr : Tendsto (fun n => A n (E n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => 2 * ‖E n‖) (fun n => ?_)
      (by simpa only [norm_zero, mul_zero] using (remainder_norm_tendsto h₁).norm.const_mul 2)
    change ‖orientedRun w d L b q₂ n (E n) - x.F.free (duration d) (E n)‖ ≤ _
    refine (norm_sub_le _ _).trans_eq ?_
    rw [orientedRun_norm _ _ _ _ _ _ (h₂.unit_phase n),
      QG.Scalar.Scattering.free_norm, two_mul]
  have hS := bounded_smul_zero ((closingRareScale_pos hsmall).mono fun n hn =>
      (leading_ratios_le hn).1) (hFixed v₁)
  have hB := bounded_smul_zero ((closingRareScale_pos hsmall).mono fun n hn =>
      (leading_ratios_le hn).2) (hFixed u₁)
  have he (n : ℕ) : A n (closingRareDifference w p L b q₁ n) =
      A n (E n) + (((countScale L b n / closingRareScale L b n : ℝ) : ℂ)) • A n v₁ +
        (((b n / closingRareScale L b n : ℝ) : ℂ)) • A n u₁ := by
    rw [← map_smul, ← map_add, ← map_smul, ← map_add, add_assoc, ← normalizedLeading_eq,
      show E n + normalizedLeading L b v₁ u₁ n = closingRareDifference w p L b q₁ n from
        sub_add_cancel ..]
  change Tendsto (fun n => A n (closingRareDifference w p L b q₁ n)) atTop (𝓝 0)
  simp_rw [he]
  simpa only [zero_add] using (hErr.add hS).add hB

private theorem closingList_rareExpansion_peel (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b) (hCarry : ClosingListRareSuffixCarry w B S L b)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History)
    (hd : closing c ((z, T) :: (u, t) :: tail))
    (hs : scalarList c ((z, T) :: (u, t) :: tail))
    {r₁ : Amp} {v₁ v₂ u₁ u₂ : x.H.E} {q₁ q₂ : ℕ → ℂ}
    (hr₁ : Canonical.ReturnWave B (closingPulse c T z hz) r₁)
    (hCol : ClosingListRareColumns S (closingPulse c T z hz) r₁ v₁ u₁)
    (h₁ : ClosingListRareExpansion w (closingPulse c T z hz) L b q₁ v₁ u₁)
    (h₂ : ClosingListRareExpansion w (closingRest c T z hz u t tail) L b q₂ v₂ u₂) :
    let d := closingRest c T z hz u t tail
    ∃ q, ClosingListRareExpansion w ((z, T) :: (u, t) :: tail) L b q
      (x.F.free (duration d) v₁ + v₂) (x.F.free (duration d) u₁ + u₂) := by
  let p := closingPulse c T z hz
  let d := closingRest c T z hz u t tail
  let e : History := (z, T) :: (u, t) :: tail
  let q (n : ℕ) := q₂ n * q₁ n * cis (closingListWeylAngle c T z hz u (L n) (b n))
  let A₁ := orientedRun w p L b q₁
  let A₂ := orientedRun w d L b q₂
  let X₁ := closingRareDifference w p L b q₁
  let X₂ := closingRareDifference w d L b q₂
  let F := x.F.free (duration d)
  let v := F v₁ + v₂
  let a := F u₁ + u₂
  have hpos := hsmall.1.eventually_gt_atTop (0 : ℝ)
  have hProd (n : ℕ) (hn : 0 < L n) (y : x.H.E) :
      A₂ n (A₁ n y) = q n • closingSpectralRun w e (L n) (b n) y := by
    change q₂ n • closingSpectralRun w d (L n) (b n)
      (q₁ n • closingSpectralRun w p (L n) (b n) y) = _
    rw [map_smul, closingSpectralRun_peel w T z hz u t tail hn, smul_smul, smul_smul]
  have hDate : duration p + duration d = duration e := by
    simp only [p, d, e, closingPulse_duration, closingRest_duration]
    rfl
  have hStrong (y : x.H.E) : Tendsto (fun n => q n • closingSpectralRun w e (L n) (b n) y)
      atTop (𝓝 (x.F.free (duration e) y)) := by
    rw [← hDate, ← ordinary_free_add]
    apply Tendsto.congr' (f₁ := fun n => A₂ n (A₁ n y)) (hpos.mono fun n hn => hProd n hn y)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (h₁.strong y) _ (half_pos hε),
      Metric.tendsto_nhds.mp (h₂.strong (x.F.free (duration p) y)) _ (half_pos hε)]
      with n hn₁ hn₂
    refine (dist_triangle _ (A₂ n (x.F.free (duration p) y)) _).trans_lt ?_
    rw [orientedRun_dist _ _ _ _ _ _ (h₂.unit_phase n)]
    exact (add_lt_add hn₁ hn₂).trans_eq (add_halves ε)
  have hX (n : ℕ) (hn : 0 < L n) :
      closingRareDifference w e L b q n = X₂ n + A₂ n (X₁ n) := by
    change _ = _ + A₂ n (((closingRareScale L b n : ℂ)⁻¹) • (A₁ n x.F.o - x.F.o))
    simp only [closingRareDifference, ← hProd n hn, smul_sub, map_sub, map_smul]
    change _ = (((closingRareScale L b n : ℂ)⁻¹) • (A₂ n x.F.o - x.F.o)) + _
    rw [smul_sub]
    abel
  have hLead (n : ℕ) :
      normalizedLeading L b v a n = normalizedLeading L b v₂ u₂ n +
        F (normalizedLeading L b v₁ u₁ n) := by
    simp only [normalizedLeading, v, a, map_add, map_smul, smul_add, smul_smul]
    abel
  have hError (n : ℕ) (hn : 0 < L n) :
      closingRareDifference w e L b q n - normalizedLeading L b v a n =
        (X₂ n - normalizedLeading L b v₂ u₂ n) +
          F (X₁ n - normalizedLeading L b v₁ u₁ n) + (A₂ n - F) (X₁ n) := by
    rw [hX n hn, hLead]
    simp only [map_sub, sub_apply]
    abel
  have hMoving := orientedRun_moving_error w hsmall h₁ h₂
  have hBound {P : ℝ} (hP : P ∈ Ico (0 : ℝ) (1/2)) :
      ∃ C : ℝ, ∀ᶠ n in atTop, x.F.energy.graphBound P ((A₂ n - F) (X₁ n)) C := by
    have hzS := hs (z, T) (by simp)
    obtain ⟨C, hC⟩ := hCarry d (closingRest_closing hz hd) (closingRest_scalar hz hs)
      T z hz hzS hr₁ hCol h₁ P hP
    obtain ⟨D, hD⟩ := normalizedLeading_bounded S hF (closingPulse_closing c T z hz) hr₁
      hCol hsmall hP
    refine ⟨C + (1 + D), ?_⟩
    filter_upwards [hC, hD, h₁.remainder P hP 1 one_pos] with n hC hD hR
    have hX₁ : x.F.energy.graphBound P (X₁ n) (1 + D) := by
      simpa only [sub_add_cancel] using graphBound_add_rare hR hD
    have hA₂ := graphBound_smul_rare (q₂ n) hC
    rw [h₂.unit_phase n, one_mul] at hA₂
    have hF₂ := graphBound_smul_rare (-1) (graphBound_free_rare (duration d) hX₁)
    rw [norm_neg, norm_one, one_mul, neg_one_smul] at hF₂
    change x.F.energy.graphBound P (A₂ n (X₁ n) - F (X₁ n)) _
    rw [sub_eq_add_neg]
    exact graphBound_add_rare hA₂ hF₂
  refine ⟨q, ⟨fun n => ?_, hStrong, ?_⟩⟩
  · have hθ : ‖cis (closingListWeylAngle c T z hz u (L n) (b n))‖ = 1 :=
      Complex.norm_exp_I_mul_ofReal _
    simp only [q, norm_mul, h₁.unit_phase, h₂.unit_phase, hθ, mul_one]
  · intro P hP δ hδ
    let Q := (P + 1/2) / 2
    have hPQ : P < Q := by dsimp [Q]; linarith [hP.2]
    have hQ : Q ∈ Ico (0 : ℝ) (1/2) := ⟨hP.1.trans hPQ.le, by dsimp [Q]; linarith [hP.2]⟩
    obtain ⟨C, hC⟩ := hBound hQ
    have hMovingGraph := graph_small_of_norm_of_upper hP.1 hPQ hMoving hC
    have hδ₃ : 0 < δ / 3 := by positivity
    filter_upwards [hpos, h₁.remainder P hP (δ / 3) hδ₃, h₂.remainder P hP (δ / 3) hδ₃,
      hMovingGraph (δ / 3) hδ₃] with n hn hR₁ hR₂ hM
    rw [hError n hn]
    exact graphBound_radius_rare (graphBound_add_rare
      (graphBound_add_rare hR₂ (graphBound_free_rare (duration d) hR₁)) hM) (by ring_nf; exact le_rfl)

private theorem closingList_rareExpansion_free (w : Field x) (d : History) (L b : ℕ → ℝ)
    (hFree : ∀ᶠ n in atTop, ∀ y : x.H.E,
      closingSpectralRun w d (L n) (b n) y = x.F.free (duration d) y) :
    ClosingListRareExpansion w d L b (fun _ => 1) 0 0 := by
  refine ⟨fun _ => norm_one, fun y => tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [hFree] with n hn
    rw [one_smul, hn]
  · intro p hp δ hδ
    filter_upwards [hFree] with n hn
    rw [show closingRareDifference w d L b (fun _ => 1) n - normalizedLeading L b 0 0 n = 0 by
      simp only [closingRareDifference, normalizedLeading, one_smul, smul_zero, add_zero,
        hn, free_vacuum_column, sub_self]]
    exact graphBound_zero_rare p hδ.le

/-- Oriented pulse expansions and the tested suffix carry produce one
oriented spectral vacuum expansion for the full scalar closing history. -/
theorem closingList_rareExpansion_of_pulses (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hPulse : ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)),
      ScalarOnly (amplitude c.hbar z) → ∀ {r : Amp},
      Canonical.ReturnWave B (closingPulse c T z hz) r →
        ∃ q v u, ClosingListRareColumns S (closingPulse c T z hz) r v u ∧
          ClosingListRareExpansion w (closingPulse c T z hz) L b q v u)
    (hCarry : ClosingListRareSuffixCarry w B S L b)
    {d : History} (hd : closing c d) (hs : scalarList c d) {r : Amp}
    (hr : Canonical.ReturnWave B d r) :
    ∃ q v u, ClosingListRareColumns S d r v u ∧ ClosingListRareExpansion w d L b q v u := by
  induction hn : d.length using Nat.strong_induction_on generalizing d r with
  | h n ih =>
    rcases d with _ | ⟨⟨z, T⟩, d⟩
    · refine ⟨fun _ => 1, 0, 0, closingList_rareColumns_zero S (closingList_nil_returnWave B hr)
        (closingList_nil_openLeg c), closingList_rareExpansion_free w [] L b ?_⟩
      exact Eventually.of_forall fun n y => by
        rw [closingSpectralRun_nil, show duration [] = 0 from rfl, free_zero_time]
    rcases d with _ | ⟨⟨u, t⟩, tail⟩
    · refine ⟨fun _ => 1, 0, 0,
        closingList_rareColumns_zero S (closingList_singleton_returnWave B hd hr)
          (closingList_singleton_openLeg hd),
        closingList_rareExpansion_free w [(z, T)] L b ?_⟩
      filter_upwards [hsmall.1.eventually_gt_atTop (0 : ℝ)] with n hn y
      rw [closingSpectralRun_singleton w S hF hd hn, show duration [(z, T)] = T by simp [ScalarModel.duration]]
    · have hz := hd.1 (z, T) (by simp)
      let p := closingPulse c T z hz
      let d := closingRest c T z hz u t tail
      have hd' : closing c d := closingRest_closing hz hd
      have hs' : scalarList c d := closingRest_scalar hz hs
      obtain ⟨r₁, h₁⟩ := returnWave_of_closing B p (closingPulse_closing c T z hz)
      obtain ⟨r₂, h₂⟩ := returnWave_of_closing B d hd'
      have hlt : d.length < n := by
        rw [← hn]
        simp only [d, closingRest, List.length_cons]
        omega
      obtain ⟨q₂, v₂, u₂, hCols₂, hExp₂⟩ := ih d.length hlt hd' hs' h₂ rfl
      obtain ⟨q₁, v₁, u₁, hCols₁, hExp₁⟩ := hPulse T z hz (hs (z, T) (by simp)) h₁
      obtain ⟨q, hExp⟩ := closingList_rareExpansion_peel w B S hF L b hsmall hCarry
        T z hz u t tail hd hs h₁ hCols₁ hExp₁ hExp₂
      exact ⟨q, _, _, closingList_rareColumns_peel S hF T z hz u t tail hCols₁ hCols₂
        (closingList_returnWave B hz hd hr h₁ h₂), hExp⟩

end QG.Scalar.Dynamics.Radiation
