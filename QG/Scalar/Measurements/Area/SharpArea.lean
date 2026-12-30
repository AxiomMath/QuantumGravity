import QG.Scalar.Measurements.Area.Focusing.AreaFocus
import QG.Scalar.Measurements.Area.Modular.AreaFlux
import QG.ScalarModel.AreaSlope
import QG.Boson.LegActions
import QG.Boson.Labels

/-! The ordered sharp layer estimate and the finite-menu bound on one physical inverse. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal Classical ComplexConjugate
open scoped Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
variable {H : Harmonics} {I : Band} {w : Field x} {B : Canonical.Null.FlatInverse e H I}

private theorem eventually_modular_div_focus (I : Band) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ Y, smoothList Y I.range →
      smoothList Y (Ioo (I.B-h) I.B) → Y ≠ 0 → |modular I Y / focus I Y - 1| ≤ ε := by
  let δ := min (1/2 : ℝ) (ε/2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hhalf : δ ≤ 1/2 := min_le_left _ _
  have htol : δ ≤ ε/2 := min_le_right _ _
  filter_upwards [eventually_focus_modular I hδ] with h hh Y hY hL hn
  have hm := modular_pos hY hn
  have hf := focus_pos hY hn
  have hr := hh Y hY hL
  have hmf : modular I Y ≤ 2 * focus I Y := by
    have ha := (abs_le.mp hr).1
    have hb := mul_le_mul_of_nonneg_right hhalf hm.le
    linarith
  rw [← div_self hf.ne', ← sub_div, abs_div, abs_of_pos hf, div_le_iff₀ hf, abs_sub_comm]
  calc
    |focus I Y - modular I Y| ≤ δ * modular I Y := hr
    _ ≤ δ * (2 * focus I Y) := mul_le_mul_of_nonneg_left hmf hδ.le
    _ ≤ ε * focus I Y := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hf.le

private theorem eventually_area_error {Y : Profile} {C : ℝ}
    (hArea : ∀ᶠ L in atTop, |B.areaLoss Y L - 8*Real.pi*c.G*focus I Y| ≤ C/L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, |B.areaLoss Y L - 8*Real.pi*c.G*focus I Y| < ε := by
  have hlim : Tendsto (fun L : ℝ => C/L) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
  filter_upwards [hArea, hlim.eventually_lt_const hε] with L hL hεL
  exact hL.trans_lt hεL

/-- At every normalized modular cost, the same inverse admits a monopole and
its rare-prior letters satisfy all three sharp thin-layer estimates. -/
theorem sharp_layer_of_rarePrior {Gm : ℝ} (hG : Gm = c.G)
    (rare : ∀ Y, Y ≠ 0 → B.Admitted Y → ∀ S, chosen S Y →
      Canonical.Null.RarePrior w B S Y Gm) :
    ∀ M > (0:ℝ),
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∃ Y, layer I h M Y ∧ B.Admitted Y ∧
        Canonical.FlatCone.monopole Y) ∧
      ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ Y, layer I h M Y → B.Admitted Y →
        ∀ S, chosen S Y → ∀ a > (0:ℝ), ∀ᶠ L in atTop,
          ∃ s d, Canonical.Null.hiddenLetter w B S Y L s d ∧
            ∀ p ∈ Ioc 0 (L^(-a)), |s p / p - 2*Real.pi*M/c.hbar| < ε ∧
              |B.areaLoss Y L - 8*Real.pi*Gm*M| < ε ∧
              |s p / (p*B.areaLoss Y L) - (4*Gm*c.hbar)⁻¹| < ε := by
  subst Gm
  intro M hM
  constructor
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact exists_admitted_scalar_monopole B hh hM
  intro ε hε
  let A := 8 * Real.pi * c.G
  let κ := (4 * c.G * c.hbar)⁻¹
  have hA : 0 < A := by dsimp [A]; positivity [c.gravity, Real.pi_pos]
  have hκ : 0 < κ := by dsimp [κ]; positivity [c.gravity, c.quantum]
  have hAM := mul_pos hA hM
  have hε₂ : 0 < ε/2 := by positivity
  have hAreaTol := eventually_focus_modular I (div_pos hε₂ hAM)
  have hRatioTol := eventually_modular_div_focus I (div_pos hε₂ hκ)
  filter_upwards [hAreaTol, hRatioTol] with h hArea hRatio
  intro Y hLayer hAdm S hS a ha
  obtain ⟨hY, hThin, hNorm⟩ := hLayer
  have hn : Y ≠ 0 := by
    rintro rfl
    simp [modular] at hNorm
    exact hM.ne' hNorm.symm
  have hAreaFocus : |A * focus I Y - A * M| ≤ ε/2 := by
    have hf := hArea Y hY hThin
    rw [hNorm] at hf
    rw [← mul_sub, abs_mul, abs_of_pos hA]
    calc
      _ ≤ A * (ε/2/(A*M)*M) := mul_le_mul_of_nonneg_left hf hA.le
      _ = ε/2 := by field_simp [hA.ne', hM.ne']
  have hRatioFocus : |κ * (modular I Y / focus I Y) - κ| ≤ ε/2 := by
    calc
      _ = κ * |modular I Y / focus I Y - 1| := by
        rw [show κ * (modular I Y / focus I Y) - κ =
          κ * (modular I Y / focus I Y - 1) by ring, abs_mul, abs_of_pos hκ]
      _ ≤ κ * (ε/2/κ) := mul_le_mul_of_nonneg_left (hRatio Y hY hThin hn) hκ.le
      _ = ε/2 := by field_simp [hκ.ne']
  obtain ⟨_, _, _, s, d, C, _, _, hHidden, hCost, _, hPrior⟩ := rare Y hn hAdm S hS
  obtain ⟨hEntropy, hQuotient⟩ := hPrior a ha
  obtain ⟨D, _, hLogBound⟩ := hEntropy 1
  have hLogLimit : Tendsto (fun L : ℝ => D * (1+Real.log L)⁻¹) atTop (𝓝 0) := by
    have hLogTop : Tendsto (fun L : ℝ => 1+Real.log L) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 Real.tendsto_log_atTop
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp hLogTop).const_mul D
  have hCL := eventually_area_error (hCost.mono fun _ hL => hL.1) hε₂
  filter_upwards [hCL, hLogBound, hLogLimit.eventually_lt_const hε,
    hQuotient (ε/2) hε₂, eventually_gt_atTop (0:ℝ)] with L hCostL hEntL hLogL hQuotL hL
  refine ⟨s L, d L, (hHidden L hL).1, ?_⟩
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · have hb := hEntL p hp
    rw [hNorm] at hb
    have he : 2*Real.pi/c.hbar*M = 2*Real.pi*M/c.hbar := by ring
    rw [he, Int.natCast_one, zpow_neg_one] at hb
    exact hb.trans_lt hLogL
  · change |B.areaLoss Y L - A*M| < ε
    have hTriangle := abs_sub_le (B.areaLoss Y L) (A*focus I Y) (A*M)
    linarith
  · change |s L p / (p*B.areaLoss Y L) - κ| < ε
    have hTriangle := abs_sub_le (s L p / (p*B.areaLoss Y L)) (κ*(modular I Y/focus I Y)) κ
    linarith [hQuotL p hp]

/-- Combine the independent fixed-menu and menu-bound witnesses with the
quantitative sharp layer estimates on the same inverse. -/
theorem sharpSlope_of_menus_and_rarePrior {Gm : ℝ} (hG : Gm = c.G)
    (fixed : Canonical.Null.FixedMenus w B) (menu : Canonical.Null.MenuBound w B Gm)
    (rare : ∀ Y, Y ≠ 0 → B.Admitted Y → ∀ S, chosen S Y →
      Canonical.Null.RarePrior w B S Y Gm) : Canonical.Null.SharpSlope w B Gm :=
  ⟨fixed, menu, sharp_layer_of_rarePrior hG rare⟩

private theorem relative_congr_states {K : Hilbert} {ρ ρ' ω ω' : State K}
    (hρ : SameState ρ ρ') (hω : SameState ω ω') : relative ρ ω = relative ρ' ω' := by
  have hDiag {u v : State K} (h : SameState u v) : Diagonalizes u = Diagonalizes v := by
    funext σ
    unfold Diagonalizes SameState at *
    simp only [h]
  unfold relative
  rw [hDiag hρ, hDiag hω]

private theorem frameRelative_unique {K : Hilbert} {M : Algebra K} {F : Corners K M}
    {ρ ρ' ω ω' : State K} {s s' k k' : ℝ} {D D' : ℝ≥0∞}
    (hρ : SameState ρ ρ') (hω : SameState ω ω') (h : FrameSubtraction F ρ ω s k D)
    (h' : FrameSubtraction F ρ' ω' s' k' D') : D = D' := by
  obtain ⟨r, o, hr, ho, _, _, _, hD, _, _⟩ := h
  obtain ⟨r', o', hr', ho', _, _, _, hD', _, _⟩ := h'
  have hEq : (fun n => relative (r n) (o n)) = fun n => relative (r' n) (o' n) := by
    funext n
    apply relative_congr_states
    · intro A
      rw [hr n A, hr' n A, hρ]
    · intro A
      rw [ho n A, ho' n A, hω]
  rw [hEq] at hD
  exact tendsto_nhds_unique hD hD'

private theorem intervalRead_zero_apply (hY : smoothList (0 : Profile) I.range) {L : ℝ}
    (hL : 0 < L) (v : x.H.E) : Canonical.Null.intervalRead w B L 0 v = v := by
  have htest : B.test 0 =ᵐ[volume] 0 := by
    filter_upwards [B.realLinear 0 0 hY hY 1] with k hk
    change B.test 0 k = 0
    change B.inverse (transformShape (1 • 0 + 0)) k =
      (1 • B.inverse (transformShape 0) + B.inverse (transformShape 0)) k at hk
    simp only [smul_zero, add_zero, one_smul, Pi.add_apply] at hk
    exact add_left_cancel (by simpa only [add_zero] using hk.symm :
      B.inverse (transformShape 0) k + B.inverse (transformShape 0) k =
        B.inverse (transformShape 0) k + 0)
  have hz : dilate L (B.test 0) =ᵐ[volume] 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae htest]
      with k hk
    funext i
    simp [dilate, hk]
  have hAmp : Amplitude (dilate L (B.test 0)) := QG.Boson.dilate_valid hL (B.finite 0 hY).1
  have hLim : L2Limit (atTop : Filter ℕ) (fun _ => (0 : Amp)) (dilate L (B.test 0)) := by
    have hNorm : normAmp (0 - dilate L (B.test 0)) = 0 := by
      unfold normAmp pairAmp
      have hInt : (∫ k, ∑ a, conj ((0 - dilate L (B.test 0)) k a) *
          (0 - dilate L (B.test 0)) k a) = ∫ _ : Space3, (0 : ℂ) := by
        apply integral_congr_ae
        filter_upwards [hz] with k hk
        simp [hk]
      rw [hInt]
      simp
    refine ⟨hAmp, Eventually.of_forall (fun _ => QG.Boson.zero_amplitude), ?_⟩
    simpa only [hNorm] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hW := tendsto_nhds_unique (w.strong _ _ hLim v)
    (tendsto_const_nhds (x := w.W 0 v) (f := (atTop : Filter ℕ)))
  have hKick : x.kick 0 v = v := by
    have h := x.D.S.weyl 0 0 v
    rw [x.C.skew] at h
    have hz : sigma (0 : Label) 0 = 0 := by simp [sigma, flat]
    apply (x.kick 0).injective
    simpa [hz, phase, Realized.kick] using h
  change w.W (dilate L (B.test 0)) v = v
  rw [hW, ← QG.Boson.amplitude_zero_label c.hbar, w.extend, hKick]

private theorem menu_entry_bound_of_rarePrior {S : Set Species} {Y : Profile}
    {ε : ℝ} (hε : 0 < ε) (hY : B.Admitted Y) (hn : Y ≠ 0)
    (hRare : Canonical.Null.RarePrior w B S Y c.G)
    (hRatio : (4*c.G*c.hbar)⁻¹ * (modular I Y / focus I Y) ≤ (4*c.G*c.hbar)⁻¹ + ε/2) :
    ∀ᶠ L in atTop, ∃ σ, Canonical.Null.displaced w B L Y σ ∧ ∃ d,
      Canonical.Null.areaRead w B S L σ 0 d ∧ d ≤ ((4*c.G*c.hbar)⁻¹+ε) * B.areaLoss Y L := by
  obtain ⟨_, _, _, s, d, C, _, _, hHidden, hCost, hTendsto, _⟩ := hRare
  have hf : 0 < 8 * Real.pi * c.G * focus I Y := by
    have := focus_pos hY.1 hn
    positivity [c.gravity, Real.pi_pos]
  have hCostPos := eventually_area_error (hCost.mono fun _ hL => hL.1) hf
  have hStrict := hTendsto.eventually_lt_const (show _ < (4*c.G*c.hbar)⁻¹+ε by linarith)
  filter_upwards [hCostPos, hStrict, eventually_gt_atTop (0:ℝ)] with L hCostL hStrictL hL
  have hAreaPos : 0 < B.areaLoss Y L := by linarith [(abs_lt.mp hCostL).1]
  obtain ⟨σ, hσ, hread, _⟩ := (hHidden L hL).1
  exact ⟨σ, hσ, d L, hread, ((div_lt_iff₀ hAreaPos).1 hStrictL).le⟩

/-- The fixed-menu subtractions give a uniform bound over the menu weights.
At the zero profile only nonnegativity of the matched physical loss is needed. -/
theorem menuBound_of_fixedMenus_and_rarePrior {Gm : ℝ} (hG : Gm = c.G)
    (fixed : Canonical.Null.FixedMenus w B)
    (rare : ∀ Y, Y ≠ 0 → B.Admitted Y → ∀ S, chosen S Y →
      Canonical.Null.RarePrior w B S Y Gm)
    (hZeroArea : ∀ᶠ L in atTop, 0 ≤ B.areaLoss 0 L) :
    Canonical.Null.MenuBound w B Gm := by
  subst Gm
  intro ε hε
  let κ := (4*c.G*c.hbar)⁻¹
  have hκ : 0 < κ := by dsimp [κ]; positivity [c.gravity, c.quantum]
  have hTol : 0 < ε/2/κ := div_pos (by positivity) hκ
  filter_upwards [eventually_modular_div_focus I hTol] with h hThin
  intro n Y S hy
  have hAll : ∀ᶠ L in atTop, ∀ i, Y i ≠ 0 → ∃ σ,
      Canonical.Null.displaced w B L (Y i) σ ∧ ∃ d,
        Canonical.Null.areaRead w B S L σ 0 d ∧ d ≤ (κ+ε) * B.areaLoss (Y i) L := by
    apply Filter.eventually_all.2
    intro i
    by_cases hn : Y i = 0
    · exact Eventually.of_forall fun _ h => (h hn).elim
    have hi := hy i
    have hF := hThin (Y i) hi.2.1.1 hi.2.2 hn
    have hRatio : κ * (modular I (Y i) / focus I (Y i)) ≤ κ + ε/2 := by
      have hm := mul_le_mul_of_nonneg_left
        (le_abs_self (modular I (Y i) / focus I (Y i) - 1)) hκ.le
      have hx := mul_le_mul_of_nonneg_left hF hκ.le
      have hc : κ * (ε/2/κ) = ε/2 := by field_simp [hκ.ne']
      rw [hc] at hx
      linarith
    exact (menu_entry_bound_of_rarePrior hε hi.2.1 hn (rare (Y i) hn hi.2.1 S hi.1)
      hRatio).mono fun _ hL _ => hL
  filter_upwards [hAll, hZeroArea, eventually_gt_atTop (0:ℝ)] with L hLetters hZeroL hL
  intro p hp hpSum D hD
  obtain ⟨entry, ρ, s, k, hBlank, hEntry, hρ, hExists, hFrames⟩ :=
    fixed n Y S (fun i => ⟨(hy i).1, (hy i).2.1.1⟩) L hL p hp hpSum
  have hread : Canonical.Null.areaRead w B S L ρ s k := by
    refine ⟨entry none, hBlank, hExists, fun F hF => ?_⟩
    obtain ⟨_, _, _, hSub, _, _⟩ := hFrames F hF
    exact hSub
  refine ⟨ρ, s, k, ?_, hread, ?_⟩
  · intro A
    rw [hρ A, Fintype.sum_option]
    simp only [Canonical.AreaSource.menuWeight, hBlank]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hEntry i A]
  obtain ⟨F, hF⟩ := hExists
  obtain ⟨d, hd0, hUsed, ⟨dMix, hMix⟩, hk, _⟩ := hFrames F hF
  obtain ⟨_, _, _, _, _, _, _, _, hEntropy⟩ := hMix
  have hSle : s ≤ k := by linarith [ENNReal.toReal_nonneg (a := dMix)]
  have hd (i : Fin n) : (d (some i)).toReal ≤ (κ+ε) * B.areaLoss (Y i) L := by
    by_cases hz : Y i = 0
    · have he : SameState (entry (some i)) (entry none) := by
        intro A
        rw [hEntry i A, hBlank A, hz, intervalRead_zero_apply (hz ▸ (hy i).2.1.1) hL]
      rw [frameRelative_unique he (fun _ => rfl) (hUsed (some i)) (hUsed none), hd0,
        ENNReal.toReal_zero, hz]
      exact mul_nonneg (add_nonneg hκ.le hε.le) hZeroL
    obtain ⟨σ, hσ, cost, ⟨ω, hω, _, hRead⟩, hBound⟩ := hLetters i hz
    obtain ⟨Dσ, hSub⟩ := hRead F hF
    have hCost : cost = Dσ.toReal := by
      obtain ⟨_, _, _, _, _, _, _, _, he⟩ := hSub
      linarith
    have hrel : d (some i) = Dσ := frameRelative_unique
      (fun A => (hEntry i A).trans (hσ A).symm) (fun A => (hBlank A).trans (hω A).symm)
      (hUsed (some i)) hSub
    rwa [hrel, ← hCost]
  refine hSle.trans ?_
  rw [hk, Fintype.sum_option]
  simp only [Canonical.AreaSource.menuWeight, hd0, ENNReal.toReal_zero, mul_zero, zero_add]
  dsimp only [D]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hd i) (hp i)

/-- Assemble the sharp slope once fixed menus and the zero-profile area
bound are available along with the nonzero rare-prior law. -/
theorem sharpSlope_of_fixedMenus_and_rarePrior {Gm : ℝ} (hG : Gm = c.G)
    (fixed : Canonical.Null.FixedMenus w B)
    (rare : ∀ Y, Y ≠ 0 → B.Admitted Y → ∀ S, chosen S Y →
      Canonical.Null.RarePrior w B S Y Gm)
    (hZeroArea : ∀ᶠ L in atTop, 0 ≤ B.areaLoss 0 L) :
    Canonical.Null.SharpSlope w B Gm :=
  sharpSlope_of_menus_and_rarePrior hG fixed
    (menuBound_of_fixedMenus_and_rarePrior hG fixed rare hZeroArea) rare

end QG.Scalar.Laboratory
