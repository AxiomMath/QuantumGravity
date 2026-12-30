import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalPlane
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalIntervals
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalSmooth
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSeparation
import QG.Scalar.Fields.Newton.Profiles.ShortProfileSeparation
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMasks
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Scalar.Scattering.LowerClock.LowerClockGate

/-! Exact two-sided removal of the global colour cuts on interval-supported
finite-count columns after either physical placement. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Laboratory (newtonColourBand newtonHitPlacement newtonHitQ)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private narrowSquare_borel from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private def intervalTest (c : Constants) (L : ℝ) (V : Set ℝ) (k : Space3) : ℝ :=
  V.indicator id (legEnergy c (L • k))

private theorem intervalTest_measurable (c : Constants) (L : ℝ) {V : Set ℝ}
    (hV : MeasurableSet V) : Measurable (intervalTest c L V) := by
  have hLeg : Measurable (legEnergy c) := (measurable_const.mul measurable_norm).div_const _
  have hScale : Measurable (fun k : Space3 => L • k) := measurable_const_smul L
  exact ((measurable_id.indicator hV).comp hLeg).comp hScale

private theorem intervalTest_fixed (A : ShellObservable ℝ) (t : ℝ) (v : completedHilbert.E) :
    (A.spectral completedSectors).P (Iic t) v = v ↔
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 → A.value m k ≤ t := by
  constructor
  · intro hv m
    filter_upwards [A.spectral_event completedSectors (Iic t) measurableSet_Iic m v] with k hk
    rw [hv] at hk
    intro hne
    by_contra h
    have h' : A.value m k ∉ Iic t := h
    exact hne (hk.trans (ite_eq_right h'))
  · intro hv
    apply completedSectors.ext
    intro m
    filter_upwards [A.spectral_event completedSectors (Iic t) measurableSet_Iic m v, hv m]
      with k hk h
    by_cases h' : A.value m k ∈ Iic t
    · exact hk.trans (ite_eq_left h')
    · exact (hk.trans (ite_eq_right h')).trans (not_ne_iff.mp (fun hne => h' (h hne))).symm

private theorem intervalTest_placement (c : Constants) (s : Schedule) (j n : ℕ) (a : Bool)
    (d t : ℝ) (A : ShellObservable ℝ) (y : completedHilbert.E)
    (hy : (A.spectral completedSectors).P (Iic t) y = y) :
    (A.spectral completedSectors).P (Iic t) (newtonHitPlacement c s j a d (newtonHitQ n y)) =
      newtonHitPlacement c s j a d (newtonHitQ n y) := by
  let P := (A.spectral completedSectors).P (Iic t)
  let E := (base c).F.energy
  have hE (I : Set ℝ) (hI : MeasurableSet I) : Commute P (E.P I) :=
    wickVertexDyadic_observable_event_comp completedSectors A (ShellObservable.charge c.hbar)
      measurableSet_Iic (measurable_fst hI)
  have hQ : Commute P (newtonHitQ n) :=
    wickVertexDyadic_observable_event_comp completedSectors A ShellObservable.number
      measurableSet_Iic measurableSet_Iic
  have hM : Commute P (newtonHitPlacement c s j a d) := by
    unfold newtonHitPlacement
    refine Commute.mul_right ?_ (hE _ measurableSet_Icc)
    cases a
    · exact Commute.one_right P
    · exact bounded_commutes_of_events E P hE (narrowSquare_borel c s j)
  exact (DFunLike.congr_fun (hM.mul_right hQ).eq y).trans
    (congrArg (fun v => newtonHitPlacement c s j a d (newtonHitQ n v)) hy)

variable {N j₀ : ℕ} {c : Constants} {w : SplittingWindows N c} {W : Windows}
    {Ec δ a : ℝ} {B : ℕ → ℕ → Op completedHilbert}

private theorem globalExclusion_agree (hB : NewtonColourProfiles w W Ec δ a B)
    (j i : ℕ) (d : ℝ) {T : Finset (Set ℝ)} {b L : ℝ}
    (hExclude : ∀ {m : ℕ} {k : Shell m}, b * L ≤ energy c k →
      (∀ V ∈ T, (∑ l, intervalTest c L V (k l)) ≤ b * L^2 / 8) →
        ¬ Canonical.CellRegion.carrier c W Ec k)
    (hBand : ∀ {m : ℕ} {k : Shell m}, (freeTotal c.hbar k).1 ∈ newtonColourBand d 10 →
      b * L ≤ energy c k ∧ energy c k ≤ r (w.d+i)^2)
    (v : completedHilbert.E)
    (hv : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
      ∀ V ∈ T, (∑ l, intervalTest c L V (k l)) ≤ b * L^2 / 8)
    (m : ℕ) :
    ∀ᵐ k ∂volume, (freeTotal c.hbar k).1 ∈ newtonColourBand d 10 →
      completedSectors.wave m (B j i v) k =
        completedSectors.wave m (newtonGlobalSmooth c δ a (r j) (r (w.d+i)) (w.J i) v) k := by
  filter_upwards [hB j i m v, newton_global_smooth_wave c δ a (r j) (r (w.d+i)) (w.J i) m v,
    hv m] with k hg hs hvk hk
  rw [hg, hs]
  by_cases hz : completedSectors.wave m v k = 0
  · rw [hz, smul_zero, smul_zero]
  · obtain ⟨hLow, hHigh⟩ := hBand hk
    have hNoCarrier := hExclude hLow (hvk hz)
    simp only [newtonColourGlobal, ite_eq_left hHigh, newtonColourExclusion, hNoCarrier,
      false_and, ite_false, one_mul]

/-- The two masks can be removed as soon as the lower radius condition
holds. This also covers shells beyond the Newton upper truncation. -/
theorem newton_global_exclusion_of_lower {C : WickVertexCubeFamily N} {R : WickShellRamp}
    {ρ : ℝ → ℝ} {U : ℝ → ℕ → Op completedHilbert}
    (hW : Scheduled W j₀ w) (hU : NewtonColourWindows C R ρ w U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hB : NewtonColourProfiles w W Ec δ a B) {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ i, L * (w.J i)^32 ≤ r (w.d+i) →
      ∀ d : ℝ, 2*c.mass*b*L ≤ d → d ≤ A*L →
      ∀ T : Finset (Set ℝ), (∀ V ∈ T, MeasurableSet V) →
      (∀ {m : ℕ} {k : Shell m}, b * L ≤ energy c k →
        (∀ V ∈ T, (∑ l, V.indicator id (legEnergy c (L • k l))) ≤ b * L^2 / 8) →
          ¬ Canonical.CellRegion.carrier c W Ec k) →
      ∀ y : completedHilbert.E,
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m y k ≠ 0 →
          ∀ V ∈ T, (∑ l, V.indicator id (legEnergy c (L • k l))) ≤ b * L^2 / 16) →
      ∀ (s : Schedule) (j j' n : ℕ) (b' : Bool),
        let x := newtonHitPlacement c s j b' d (newtonHitQ n y)
        let F := w.datedShell completedSectors (U (2*d)) i
        let S := newtonGlobalSmooth c δ a (r j') (r (w.d+i)) (w.J i)
        let P := (base c).F.energy.P (newtonColourBand d 10)
        P (B j' i (F (B j' i x))) = P (S (F (S x))) := by
  obtain ⟨jmin, hPlane⟩ := newton_global_plane hW hU hρ hρ₀ hρ₁ hA
  let M := 6*c.hbar/c.mass
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [short_profile_separation hW jmin (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2*A/c.mass),
    eventually_ge_atTop (32*M/b)] with L hSep hL hLarge hSlack
  intro i hi d hdLo hdHi T hT hExclude y hy s j j' n b' x F S P
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd : 0 ≤ d := (by positivity : 0 ≤ 2*c.mass*b*L).trans hdLo
  have hStage : 1 ≤ w.J i := (by norm_num : (1 : ℝ) ≤ 3).trans (w.stage i).1
  have hRadius : L ≤ r (w.d+i) :=
    (le_mul_of_one_le_right hL₀.le (one_le_pow₀ hStage)).trans hi
  have hBand {m : ℕ} {k : Shell m} (hk : (freeTotal c.hbar k).1 ∈ newtonColourBand d 10) :
      b * L ≤ energy c k ∧ energy c k ≤ r (w.d+i)^2 := by
    change d - 10 * (d/1000) ≤ (freeTotal c.hbar k).1 ∧
      (freeTotal c.hbar k).1 ≤ d + 10 * (d/1000) at hk
    constructor
    · apply (le_div_iff₀ hm).mpr
      linarith only [hdLo, hd, hk.1]
    · calc
        energy c k ≤ (2*d)/c.mass :=
          div_le_div_of_nonneg_right (by linarith only [hd, hk.2]) hm.le
        _ ≤ (2*(A*L))/c.mass := div_le_div_of_nonneg_right (by linarith only [hdHi]) hm.le
        _ = (2*A/c.mass)*L := by ring
        _ ≤ L^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hLarge hL₀.le
        _ ≤ r (w.d+i)^2 := pow_le_pow_left₀ hL₀.le hRadius 2
  have hSlack' : b*L^2/16 + 2*M ≤ b*L^2/8 := by
    have hSlack₁ := (div_le_iff₀ hb).mp hSlack
    have hSq : L ≤ L^2 := by rw [pow_two]; exact le_mul_of_one_le_left hL₀.le hL
    have hSlack₂ := mul_le_mul_of_nonneg_left hSq hb.le
    linarith only [hSlack₁, hSlack₂]
  let t := b*L^2/16
  let Test (V : ↥T) := sharpAdditiveObservable (intervalTest c L V.val)
    (intervalTest_measurable c L (hT V.val V.property))
  have hTest (V : ↥T) : ((Test V).spectral completedSectors).P (Iic t) x = x := by
    apply intervalTest_placement
    apply (intervalTest_fixed _ _ _).mpr
    intro m
    filter_upwards [hy m] with k hk
    exact fun hne => hk hne V.val V.property
  have hxTest (m : ℕ) : ∀ᵐ k ∂volume, completedSectors.wave m x k ≠ 0 →
      ∀ V ∈ T, (∑ l, intervalTest c L V (k l)) ≤ t := by
    have hh := ae_all_iff.mpr (fun V : ↥T => (intervalTest_fixed _ _ _).mp (hTest V) m)
    filter_upwards [hh] with k hk hne V hV
    exact hk ⟨V, hV⟩ hne
  have hxBand : (base c).F.energy.P (newtonColourBand d 3) x = x :=
    DFunLike.congr_fun (QG.Scalar.Laboratory.newton_hit_residual_placements c s j n d b').2.2 (newtonHitQ n y)
  have hxCount : finiteCount (base c) n x := by
    have hComm := (QG.Scalar.Laboratory.newton_hit_residual_placements c s j n d b').2.1
    change newtonHitQ n x = x
    exact (DFunLike.congr_fun hComm.symm.eq (newtonHitQ n y)).trans
      (congrArg (newtonHitPlacement c s j b' d) (QG.Scalar.Laboratory.newtonHitQ_count c n y))
  have hInner : B j' i x = S x := by
    have hSmall : t ≤ b*L^2/8 := by
      dsimp only [t]
      linarith only [show 0 ≤ b*L^2 by positivity]
    have hSupport (m : ℕ) := (hxTest m).mono
      (fun _ hk hne V hV => (hk hne V hV).trans hSmall)
    apply completedSectors.ext
    intro m
    have he := energy_wave (x := base c) (measurableSet_Icc
      (a := d - 3*(d/1000)) (b := d + 3*(d/1000))) m x
    change ∀ᵐ k ∂volume, completedSectors.wave m ((base c).F.energy.P (newtonColourBand d 3) x) k =
      if (freeTotal c.hbar k).1 ∈ newtonColourBand d 3 then completedSectors.wave m x k else 0 at he
    rw [hxBand] at he
    filter_upwards [globalExclusion_agree hB j' i d hExclude hBand x hSupport m, he,
      hB j' i m x, newton_global_smooth_wave c δ a (r j') (r (w.d+i)) (w.J i) m x]
      with k hk he' hg hs
    by_cases h3 : (freeTotal c.hbar k).1 ∈ newtonColourBand d 3
    · apply hk
      have hLow : d - 3*(d/1000) ≤ (freeTotal c.hbar k).1 := h3.1
      have hHigh : (freeTotal c.hbar k).1 ≤ d + 3*(d/1000) := h3.2
      exact ⟨by linarith only [hd, hLow], by linarith only [hd, hHigh]⟩
    · have hz := he'.trans (ite_eq_right h3)
      rw [hg, hs, hz, smul_zero, smul_zero]
  have hSCount : finiteCount (base c) n (S x) :=
    (newton_global_smooth_mask c δ a (r j') (r (w.d+i)) (w.J i)).count hxCount
  have hOut (V : ↥T) :
      ((Test V).spectral completedSectors).P (Iic (t+2*M)) (F (S x)) = F (S x) := by
    have hIn : ((Test V).spectral completedSectors).P (Iic t) (S x) = S x := by
      apply (intervalTest_fixed _ _ _).mpr
      intro m
      filter_upwards [newton_global_smooth_wave c δ a (r j') (r (w.d+i)) (w.J i) m x,
        (intervalTest_fixed _ _ _).mp (hTest V) m] with k hWave hBound
      intro hne
      apply hBound
      intro hz
      exact hne (hWave.trans (by rw [hz, smul_zero]))
    refine hPlane i (hSep i hi).1 L hL d ⟨hd, hdHi⟩ hi
      (Test V) (intervalTest c L V.val) (fun _ _ => rfl) ?_ ?_ M ?_ t n (S x) hSCount hIn
    · intro k l hkl
      simp only [intervalTest, legEnergy, norm_smul, hkl]
    · intro k
      by_cases hkV : legEnergy c (L • k) ∈ V.val
      · rw [intervalTest, indicator_of_mem hkV, id_eq, legEnergy]
        exact div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hm.le
      · rw [intervalTest, indicator_of_notMem hkV]
    · intro k hk
      have hk' : L * ‖k‖ ≤ 6 := by
        have hRadius₀ : 0 < r (w.d+i) := hL₀.trans_le hRadius
        calc
          L * ‖k‖ ≤ r (w.d+i) * ‖k‖ := mul_le_mul_of_nonneg_right hRadius (norm_nonneg _)
          _ ≤ 6 := by rwa [mul_comm, ← le_div_iff₀ hRadius₀]
      by_cases hkV : legEnergy c (L • k) ∈ V.val
      · rw [intervalTest, indicator_of_mem hkV, id_eq, legEnergy, norm_smul, Real.norm_of_nonneg hL₀.le]
        apply div_le_div_of_nonneg_right _ hm.le
        calc
          c.hbar * (L * ‖k‖) ≤ c.hbar * 6 := mul_le_mul_of_nonneg_left hk' c.quantum.le
          _ = 6*c.hbar := mul_comm _ _
      · rw [intervalTest, indicator_of_notMem hkV]
        exact div_nonneg (mul_nonneg (by norm_num) c.quantum.le) hm.le
  have hOutSupport (m : ℕ) : ∀ᵐ k ∂volume, completedSectors.wave m (F (S x)) k ≠ 0 →
      ∀ V ∈ T, (∑ l, intervalTest c L V (k l)) ≤ b*L^2/8 := by
    have hh := ae_all_iff.mpr (fun V : ↥T => (intervalTest_fixed _ _ _).mp (hOut V) m)
    filter_upwards [hh] with k hk hne V hV
    exact (hk ⟨V, hV⟩ hne).trans hSlack'
  rw [hInner]
  apply completedSectors.ext
  intro m
  let v := F (S x)
  have hw (u : completedHilbert.E) :
      ∀ᵐ k ∂volume, completedSectors.wave m (P u) k =
        if (freeTotal c.hbar k).1 ∈ newtonColourBand d 10 then
          completedSectors.wave m u k else 0 :=
    energy_wave (x := base c) measurableSet_Icc m u
  filter_upwards [hw (B j' i v), hw (S v),
    globalExclusion_agree hB j' i d hExclude hBand v hOutSupport m] with k h₁ h₂ h₃
  rw [h₁, h₂]
  split
  · exact h₃ ‹_›
  · rfl

/-- The interval certificate from `newton_global_intervals` removes both
discontinuous factors of both profiles, exactly on the output energy band.
The scale threshold is uniform in the two placements, the energy, the surviving
date, the colour, the count cutoff and the choice of certified input. -/
theorem newton_global_exclusion {C : WickVertexCubeFamily N} {R : WickShellRamp}
    {ρ : ℝ → ℝ} {U : ℝ → ℕ → Op completedHilbert}
    (hW : Scheduled W j₀ w) (hU : NewtonColourWindows C R ρ w U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hB : NewtonColourProfiles w W Ec δ a B) {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ z i, newtonProfileRegion w z L i →
      ∀ d : ℝ, 2*c.mass*b*L ≤ d → d ≤ A*L →
      ∀ T : Finset (Set ℝ), (∀ V ∈ T, MeasurableSet V) →
      (∀ {m : ℕ} {k : Shell m}, b * L ≤ energy c k →
        (∀ V ∈ T, (∑ l, V.indicator id (legEnergy c (L • k l))) ≤ b * L^2 / 8) →
          ¬ Canonical.CellRegion.carrier c W Ec k) →
      ∀ y : completedHilbert.E,
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m y k ≠ 0 →
          ∀ V ∈ T, (∑ l, V.indicator id (legEnergy c (L • k l))) ≤ b * L^2 / 16) →
      ∀ (s : Schedule) (j j' n : ℕ) (b' : Bool),
        let x := newtonHitPlacement c s j b' d (newtonHitQ n y)
        let F := w.datedShell completedSectors (U (2*d)) i
        let S := newtonGlobalSmooth c δ a (r j') (r (w.d+i)) (w.J i)
        let P := (base c).F.energy.P (newtonColourBand d 10)
        P (B j' i (F (B j' i x))) = P (S (F (S x))) := by
  exact (newton_global_exclusion_of_lower hW hU hρ hρ₀ hρ₁ hB hA hb).mono
    fun _ h _ i hi => h i hi.2.1

end QG.Scalar.Fields
