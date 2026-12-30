import QG.Scalar.Scattering.Collision.Occupation.FixedTotalIsolatedMixedContinuity
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationGroup
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescribedLimit
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentCoupledLipschitz
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentCoupledZero
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPhysicalSlope

/-! Realize the supported adjustment for the full fixed-total trial evolution. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology NNReal ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Spectral

open private physicalRestCentre physicalRestCentre_massParameter
  mixedAdjustmentIsolatedDefect_zero_of_profile_zero
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private abs_mixedAdjustmentProfile_le_weight from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2

private theorem continuous_physicalRestCentre (c : Constants) :
    Continuous (physicalRestCentre c) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : PositiveMassParameter => (c.mass * Real.sqrt t.val, (0 : Space3)))
  fun_prop

private theorem physicalRestCentre_vertex (c : Constants) (t : PositiveMassParameter) :
    c.vertex * invariantMass (physicalRestCentre c t) = c.vertex * c.mass * Real.sqrt t.val := by
  change c.vertex * invariantMass (c.mass * Real.sqrt t.val, 0) = _
  rw [invariantMass_rest _ (mul_nonneg (planck_pos c).le (Real.sqrt_nonneg _)), mul_assoc]

private theorem mixedAdjustmentProfile_bounded {T : ℝ} (hT : 0 ≤ T) (r : MixedAdjustmentTrial T) :
    ∀ t > 0, |mixedAdjustmentProfile r t| ≤ T ^ (3/2 : ℝ) := by
  intro t ht
  by_cases h : T ≤ t
  · rw [mixedAdjustmentProfile_zero_above r h, abs_zero]
    exact Real.rpow_nonneg hT _
  · exact (abs_mixedAdjustmentProfile_le_weight r ⟨t,ht⟩).trans
      (Real.rpow_le_rpow ht.le (le_of_not_ge h) (by norm_num))

/-- The physical Picard operator and the fixed-total spectra used to
evaluate it. In particular, the distinguished fixed point uses the
very same groups as the successive approximations. -/
structure RealizedMixedPicard (A : CollisionData) (c : Constants) (T : ℝ) where
  spectrum : ∀ (_ : MixedAdjustmentTrial T) (P : futureCone),
    Spectrum (fixedTotalOccupationSumHilbert P P.property)
  group : ∀ (_ : MixedAdjustmentTrial T) (P : futureCone),
    BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)
  entry : ∀ r P, Stone (spectrum r P) (group r P).U ∧
    IsGraphCore (spectrum r P).operator (fixedTotalFiniteOccupations P P.property) ∧
    ∃ hD : fixedTotalFiniteOccupations P P.property ≤ (spectrum r P).operator.domain,
      ∀ u v : fixedTotalFiniteOccupations P P.property,
        ⟪v.val, (spectrum r P).operator ⟨u.val,hD u.property⟩⟫_ℂ =
          fixedTotalOccupationCoreElement (trialPrescribedBlock A c (mixedAdjustmentProfile r)) u v
  continuous : ∀ r (s : ℝ) (u : (fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future).E),
    Continuous (fun P : futureCone => (fixedTotalRestGroup P P.property (group r P)).U s u)
  step : MixedAdjustmentTrial T → MixedAdjustmentTrial T
  contraction : ContractingWith (1/2 : ℝ≥0) step
  update : ∀ r t, (step r).val t = r.val t -
    (mixedAdjustmentIsolatedDefect A c r t + mixedAdjustmentCoupledDefect A c
      (fun q u => group q (physicalRestCentre c u)) r t) /
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t)
  fixed : ∀ r, Function.IsFixedPt step r ↔ ∀ t : PositiveMassParameter,
    fixedTotalMixedDeflection A c (mixedAdjustmentProfile r) (continuousOn_mixedAdjustmentProfile r)
      (physicalRestCentre c t) (group r (physicalRestCentre c t)) =
        deflection (orderedExponential c A t) t

/-- The threshold depends on the reference collision and the prescribed
budgets. Both exit radii can be chosen *after* the mass threshold. -/
theorem exists_realizedMixedPicard_uniform_zero (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (base : CollisionData), base.ratio = ratio →
        ∃ e > (0 : ℝ), ∀ T : ℝ, 0 < T → T < e →
          ∀ widths : CollisionData, (∀ d, widths.R d ≤ R d) → widths.Rs ≤ 1/2 →
          (∀ d ≥ 5, widths.R d ≤ c.vertex * c.mass * Real.sqrt T) →
          widths.Rs ≤ c.vertex * c.mass * Real.sqrt T →
          ∃ P : RealizedMixedPicard (withExitRadii base widths) c T, ‖(P.step 0).val‖ ≤ 1/2 := by
  obtain ⟨R₁, _, hR₁p, hR₁c, hLipschitz⟩ := exists_mixedAdjustmentCoupledDefect_sub_le_uniform cap hcap
  obtain ⟨R₂, _, hR₂p, hR₂c, hZero⟩ := exists_mixedAdjustmentCoupledDefect_zero_le_uniform R₁ hR₁p
  obtain ⟨R₃, _, hR₃p, hR₃c, hRealize⟩ := exists_trialPrescribed_fixedTotal_continuousGroup R₂ hR₂p
  obtain ⟨R, hRanti, hRp, hRc, hColumn⟩ := exists_fixedTotalPhysicalMixedColumnLp R₃ hR₃p
  refine ⟨R, hRanti, hRp, fun d => ((hRc d).trans (hR₃c d)).trans ((hR₂c d).trans (hR₁c d)), ?_⟩
  intro c base hratio
  obtain ⟨K, hK, hPair⟩ := trialPairFibreCore_bound base c
  obtain ⟨eL, heL, hLip⟩ := hLipschitz c base K hK
  obtain ⟨eZ, heZ, hZero⟩ := hZero c base
  obtain ⟨eS, heS, hSlope⟩ := mixedAdjustmentIsolatedDefect_secant base c
  obtain ⟨_, _, _, hColumn⟩ := hColumn c
  let k := c.vertex * c.mass
  have hk : 0 < k := mul_pos (vertex_pos c) (planck_pos c)
  let e := min (k⁻¹ ^ 2) (min eS (min eZ eL))
  have he : 0 < e := lt_min (sq_pos_of_pos (inv_pos.mpr hk)) (lt_min heS (lt_min heZ heL))
  refine ⟨e, he, ?_⟩
  intro T hT hTe widths hA hRs hOrdinary hMarked
  let A := withExitRadii base widths
  have hA₃ (d : ℕ) := (hA d).trans (hRc d)
  have hA₂ (d : ℕ) := (hA₃ d).trans (hR₃c d)
  have hA₁ (d : ℕ) := (hA₂ d).trans (hR₂c d)
  have hTeS : T ≤ eS := hTe.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTeZ : T ≤ eZ := hTe.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hTeL : T ≤ eL := hTe.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hSmallChart (t : PositiveMassParameter) (ht : t.val ≤ T) :
      c.vertex * invariantMass (physicalRestCentre c t) < 1 := by
    rw [physicalRestCentre_vertex]
    change k * Real.sqrt t.val < 1
    have hSqrt := (Real.sqrt_lt' (inv_pos.mpr hk)).mpr
      ((ht.trans_lt hTe).trans_le (min_le_left _ _))
    exact (mul_lt_mul_of_pos_left hSqrt hk).trans_eq (mul_inv_cancel₀ hk.ne')
  have hCut (t : PositiveMassParameter) (ht : T ≤ t.val) :
      k * Real.sqrt T ≤ c.vertex * invariantMass (physicalRestCentre c t) := by
    rw [physicalRestCentre_vertex]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hk.le
  have hRabove (t : PositiveMassParameter) (ht : T ≤ t.val) (d : ℕ) (hd : d ≥ 5) :=
    (hOrdinary d hd).trans (hCut t ht)
  have hRsabove (t : PositiveMassParameter) (ht : T ≤ t.val) := hMarked.trans (hCut t ht)
  choose S G hEntry hRest using fun r : MixedAdjustmentTrial T =>
    hRealize A hA₃ c (mixedAdjustmentProfile r) (measurable_mixedAdjustmentProfile r)
      (continuousOn_mixedAdjustmentProfile r) (mixedAdjustmentProfile_bounded hT.le r) hratio hRs
  let GRest : MixedAdjustmentGroups c T := fun r t => G r (physicalRestCentre c t)
  have hGvariation (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter) :
      ∀ q v, ‖(GRest r t).U q v - (GRest s t).U q v‖ ≤
        |q| * (K * (dist r s * t.val ^ (5/2 : ℝ))) * ‖v‖ := by
    let P := physicalRestCentre c t
    obtain ⟨hStoneS, hCoreS, hDS, hEntryS⟩ := hEntry s P
    obtain ⟨hStoneR, hCoreR, hDR, hEntryR⟩ := hEntry r P
    have hProfile (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) t.val) :
        |mixedAdjustmentProfile r x - mixedAdjustmentProfile s x| ≤ dist r s * x ^ (3/2 : ℝ) :=
      mixedAdjustmentProfile_sub_le r s ⟨x,hx.1⟩
    -- All nonquartic rows cancel in the difference. Use the bound of
    -- the original bump, uniformly over changes of the exit windows.
    let C := K * (dist r s * t.val ^ (5/2 : ℝ))
    have hC : 0 ≤ C := mul_nonneg hK (mul_nonneg dist_nonneg (Real.rpow_nonneg t.property.le _))
    suffices h : ∀ u v : fixedTotalFiniteOccupations P P.property,
        ‖⟪v.val, (S r P).operator ⟨u.val,hDR u.property⟩ -
          (S s P).operator ⟨u.val,hDS u.property⟩⟫_ℂ‖ ≤ C * ‖u‖ * ‖v‖ by
      obtain ⟨_,_,_,_,hVariation⟩ := fullFibreGroup_sub_le_of_common_core (G s P) (G r P)
        hStoneS hStoneR _ (dense_fixedTotalFiniteOccupations P P.property) hDS hDR hCoreS hCoreR hC h
      exact hVariation
    intro u v
    let N := max u.property.choose v.property.choose
    have hi (q : MixedAdjustmentTrial T) := fixedTotalTrialQuarticIntegrable_occupation A c
      (mixedAdjustmentProfile q) (measurable_mixedAdjustmentProfile q)
      (mixedAdjustmentProfile_bounded hT.le q) u.val v.val
    rw [inner_sub_right, hEntryR, hEntryS]
    unfold fixedTotalOccupationCoreElement
    rw [fixedTotalLiftElement_trial_sub A c _ _ P N _ _ (hi r) (hi s)]
    let hu (w : fixedTotalFiniteOccupations P P.property) (n : ℕ) :=
      show fixedTotalOccupation n P P.property from w.val n
    have h := hPair P.property (mixedAdjustmentProfile r) (mixedAdjustmentProfile s)
      (measurable_mixedAdjustmentProfile r) (measurable_mixedAdjustmentProfile s)
      dist_nonneg (physicalRestCentre_massParameter c t).le hProfile (Finset.range (N+1))
      (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val)
      (fun n i => measurable_fixedTotalOccupationWave (hu u n) i)
      (fun n i => measurable_fixedTotalOccupationWave (hu v n) i)
      (fun n σ q i => fixedTotalOccupationWave_perm (hu u n) σ q i)
      (fun n σ q i => fixedTotalOccupationWave_perm (hu v n) σ q i)
    dsimp only [P] at h
    rw [physicalRestCentre_massParameter] at h
    have hmass (w : fixedTotalFiniteOccupations P P.property) :
        (∑ n ∈ Finset.range (N+1), ∫⁻ q, mixedFibreDensity (fixedTotalOccupationSumWave w.val n) q
          ∂occupationFibreMeasure n P) ^ (1/2 : ℝ) ≤ ENNReal.ofReal ‖w‖ := by
      refine (ENNReal.rpow_le_rpow (fixedTotalOccupationSumWave_norm w.val N) (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    have hb := h.trans (mul_le_mul' (mul_le_mul' le_rfl (hmass u)) (hmass v))
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC (norm_nonneg _)),
      ← ofReal_norm] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  have hReference : Continuous (fun t : PositiveMassParameter => deflection (orderedExponential c A t) t) := by
    have h := ((continuous_fixedTotalIsolatedMixedDeflection A c 0 (by fun_prop)).comp
      (continuous_physicalRestCentre c)).norm.pow 2
    exact h.congr (fun t => fixedTotalIsolatedMixedDeflection_zero A c t t.property)
  have hCorrAbove (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) (ht : T ≤ t.val) :
      mixedAdjustmentCorrection A c GRest r t = 0 :=
    fixedTotalMixedDeflectionCorrection_zero_above A c _ _ _ _ (hRabove t ht) (hRsabove t ht)
  have hContinuity (r : MixedAdjustmentTrial T) :
      Continuous (fun t => mixedAdjustmentIsolatedDefect A c r t + mixedAdjustmentCoupledDefect A c GRest r t) := by
    have hIso : Continuous (mixedAdjustmentIsolated A c r) :=
      (continuous_fixedTotalIsolatedMixedDeflection A c _ (continuousOn_mixedAdjustmentProfile r)).comp
        (continuous_physicalRestCentre c)
    have hCorr : Continuous (mixedAdjustmentCorrection A c GRest r) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      by_cases ht : t.val ≤ T
      · exact (continuousAt_fixedTotalMixedDeflectionCorrection A c _ (continuousOn_mixedAdjustmentProfile r)
          (physicalRestCentre c t) (G r) (fun s u => (hRest r s u).continuousAt)
          (hColumn A hA hRs (physicalRestCentre c t) (hSmallChart t ht)).2.1).comp
            (continuous_physicalRestCentre c).continuousAt
      · have ht' : T < t.val := lt_of_not_ge ht
        have hAbove : mixedAdjustmentCorrection A c GRest r =ᶠ[𝓝 t] fun _ => 0 :=
          (continuous_subtype_val.continuousAt.eventually (Ioi_mem_nhds ht')).mono
            (fun x hx => hCorrAbove r x hx.le)
        change Tendsto (mixedAdjustmentCorrection A c GRest r) (𝓝 t)
          (𝓝 (mixedAdjustmentCorrection A c GRest r t))
        rw [hCorrAbove r t ht'.le]
        exact tendsto_const_nhds.congr' hAbove.symm
    exact (hIso.norm.pow 2 |>.sub hReference).add (((hIso.add hCorr).norm.pow 2).sub (hIso.norm.pow 2))
  obtain ⟨Φ,hΦ,hUpdate,hFixed⟩ := exists_fixedTotalMixedAdjustment_picard A c GRest hRabove hRsabove
    hContinuity (fun t ht => hZero widths hA₂ hRs GRest t (ht.trans_le hTeZ)) (hSlope T hTeS)
    (fun r s t ht => hLip widths hA₁ hRs GRest r s t (ht.trans_le hTeL) (hGvariation r s t))
  refine ⟨⟨S,G,hEntry,hRest,Φ,hΦ,hUpdate,hFixed⟩,?_⟩
  change ‖(Φ 0).val‖ ≤ 1/2
  apply (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1/2)).mpr
  intro t
  by_cases ht : T ≤ t.val
  · rw [(Φ 0).property.2 t ht, norm_zero]
    norm_num
  have hI := mixedAdjustmentIsolatedDefect_zero_of_profile_zero A c (0 : MixedAdjustmentTrial T)
    t (by rw [mixedAdjustmentProfile_pos]; exact mul_zero _)
  have hw : 0 < physicalMixedAdjustmentSlope A * mixedProfileWeight t :=
    mul_pos (physicalMixedAdjustmentSlope_pos A) (Real.rpow_pos_of_pos t.property _)
  rw [hUpdate, hI, zero_add, show (0 : MixedAdjustmentTrial T).val t = 0 from rfl,
    zero_sub, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  exact (hZero widths hA₂ hRs GRest t ((lt_of_not_ge ht).trans_le hTeZ)).trans_eq (by ring)

theorem exists_realizedMixedPicard_uniform (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (base : CollisionData), base.ratio = ratio →
        ∃ e > (0 : ℝ), ∀ T : ℝ, 0 < T → T < e →
          ∀ widths : CollisionData, (∀ d, widths.R d ≤ R d) → widths.Rs ≤ 1/2 →
          (∀ d ≥ 5, widths.R d ≤ c.vertex * c.mass * Real.sqrt T) →
          widths.Rs ≤ c.vertex * c.mass * Real.sqrt T →
          Nonempty (RealizedMixedPicard (withExitRadii base widths) c T) := by
  obtain ⟨R,ha,hp,hc,h⟩ := exists_realizedMixedPicard_uniform_zero cap hcap
  refine ⟨R,ha,hp,hc,fun c base hr => ?_⟩
  obtain ⟨e,he,hsolve⟩ := h c base hr
  refine ⟨e,he,fun T hT hs widths hB hC hD hE => ?_⟩
  obtain ⟨P,_⟩ := hsolve T hT hs widths hB hC hD hE
  exact ⟨P⟩

/-- Under compatible ordinary caps and with both exit cutoffs closed at the
chosen small ceiling, realize the physical trial groups on their full finite
occupation graph cores and solve the exact weighted fixed-total equation. -/
theorem existsUnique_realizedFixedTotalMixedAdjustment
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (A : CollisionData), (∀ d, A.R d ≤ R d) →
        A.ratio = ratio → A.Rs ≤ 1/2 →
        ∃ e > (0 : ℝ), ∀ T : ℝ, 0 < T → T < e →
          (∀ d ≥ 5, A.R d ≤ c.vertex * c.mass * Real.sqrt T) →
          A.Rs ≤ c.vertex * c.mass * Real.sqrt T →
          ∃ (S : ∀ (_ : MixedAdjustmentTrial T) (P : futureCone),
                  Spectrum (fixedTotalOccupationSumHilbert P P.property))
            (G : ∀ (_ : MixedAdjustmentTrial T) (P : futureCone),
                  BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)),
            (∀ r P, Stone (S r P) (G r P).U ∧
              IsGraphCore (S r P).operator (fixedTotalFiniteOccupations P P.property) ∧
              ∃ hD : fixedTotalFiniteOccupations P P.property ≤ (S r P).operator.domain,
                ∀ u v : fixedTotalFiniteOccupations P P.property,
                  ⟪(v.val : (fixedTotalOccupationSumHilbert P P.property).E),
                    (S r P).operator ⟨u.val,hD u.property⟩⟫_ℂ =
                      fixedTotalOccupationCoreElement (trialPrescribedBlock A c (mixedAdjustmentProfile r)) u v) ∧
            (∀ r (s : ℝ) (u : (fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future).E),
              Continuous (fun P : futureCone => (fixedTotalRestGroup P P.property (G r P)).U s u)) ∧
            ∃! r : MixedAdjustmentTrial T, ∀ t : PositiveMassParameter,
              fixedTotalMixedDeflection A c (mixedAdjustmentProfile r)
                (continuousOn_mixedAdjustmentProfile r) (physicalRestCentre c t)
                (G r (physicalRestCentre c t)) = deflection (orderedExponential c A t) t := by
  obtain ⟨R, ha, hp, hc, h⟩ := exists_realizedMixedPicard_uniform cap hcap
  refine ⟨R,ha,hp,hc,fun c A hA hr hs => ?_⟩
  obtain ⟨e,he,hPicard⟩ := h c A hr
  refine ⟨e,he,fun T hT hTe hR hRs => ?_⟩
  obtain ⟨D⟩ := hPicard T hT hTe A hA hs hR hRs
  exact ⟨D.spectrum,D.group,D.entry,D.continuous,D.contraction.fixedPoint,
    (D.fixed _).mp D.contraction.fixedPoint_isFixedPt,
    fun r hr => D.contraction.fixedPoint_unique ((D.fixed r).mpr hr)⟩

end QG.Scalar.Scattering
