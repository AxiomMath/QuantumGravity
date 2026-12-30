import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandEvent

/-! A local unitary preserves every additive observable of the untouched
exterior on incident vectors in its exterior Fock subspace. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

private theorem offBand_pair (S : Sectors H) {V : Set Space3} (T : Op H)
    (hT : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      T (S.displacement f v) = S.displacement f (T v))
    {u v : H.E} (hu : u ∈ sharpOffBand S V) (hv : v ∈ sharpOffBand S V) :
    ⟪u,T v⟫_ℂ = ⟪S.vac,T S.vac⟫_ℂ * ⟪u,v⟫_ℂ := by
  let s := ⟪S.vac,T S.vac⟫_ℂ
  let K := sharpOffBand S V
  let D : Op H := T - s • ContinuousLinearMap.id ℂ H.E
  have hD (w : H.E) (hw : w ∈ K) : ⟪D w,w⟫_ℂ = 0 := by
    rw [← inner_conj_symm (D w)]
    change conj ⟪w,T w-s • w⟫_ℂ = 0
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,sharpReturn_offBand_commutant_expect S T hT hw,
      sub_self,map_zero]
  have he : ⟪D v,u⟫_ℂ = 0 := by
    change ⟪D.toLinearMap v,u⟫_ℂ = 0
    rw [inner_map_polarization']
    simp only [ContinuousLinearMap.coe_coe,
      hD _ (K.add_mem hv hu),hD _ (K.sub_mem hv hu),
      hD _ (K.add_mem hv (K.smul_mem Complex.I hu)),
      hD _ (K.sub_mem hv (K.smul_mem Complex.I hu)),
      sub_zero,mul_zero,add_zero,zero_div]
  have he' : ⟪u,D v⟫_ℂ = 0 := by rw [← inner_conj_symm u,he,map_zero]
  change ⟪u,T v-s • v⟫_ℂ = 0 at he'
  rwa [inner_sub_right,inner_smul_right,sub_eq_zero] at he'

private theorem indicator_amp {V : Set Space3} (hV : MeasurableSet V) {g : Amp}
    (hg : Amplitude g) : Amplitude (V.indicator g) := by
  refine ⟨fun i => ?_, ?_⟩
  · convert (hg.1 i).indicator (s := V) hV.nullMeasurableSet using 1
    funext k
    by_cases hk : k ∈ V <;> simp [Set.indicator,hk]
  · filter_upwards [hg.2] with k hk
    by_cases h : k ∈ V
    · simpa only [Set.indicator_of_mem h] using hk
    · rw [Set.indicator_of_notMem h]
      exact screen_zero _

private theorem offBand_exp_mem (S : Sectors H) {V : Set Space3} {g : Amp}
    (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0) :
    S.expVec g ∈ sharpOffBand S V :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,hg,hgV,rfl⟩)

private theorem exterior_pair_zero {V : Set Space3} {f g : Amp}
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0)
    (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0) : pairAmp f g = 0 := by
  rw [pairAmp,← integral_zero (α := Space3) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [hfV,hgV] with k hf hg
  by_cases hk : k ∈ V
  · simp [hg hk]
  · simp [hf hk]

private theorem exterior_coherent_pair (S : Sectors H) {V : Set Space3} (U : Unitary H H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U (S.displacement f v) = S.displacement f (U v))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0)
    (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0) :
    ⟪S.expVec (f+g),U S.vac⟫_ℂ = ⟪S.expVec f,U S.vac⟫_ℂ * ⟪S.expVec g,S.vac⟫_ℂ := by
  let T : Op H := unitaryOp (S.displacement (-f)) * unitaryOp U
  have hT (e : Amp) (he : Amplitude e) (heV : ∀ᵐ k ∂volume, k ∈ V → e k = 0) (u : H.E) :
      T (S.displacement e u) = S.displacement e (T u) := by
    change S.displacement (-f) (U (S.displacement e u)) =
      S.displacement e (S.displacement (-f) (U u))
    have hnV : ∀ᵐ k ∂volume, k ∉ V → (-f) k = 0 := hfV.mono fun k h hk => by simp [h hk]
    rw [hU e he heV,S.displacement_swap (amplitude_neg hf) he,exterior_pair_zero hnV heV]
    simp
  have hv : S.vac ∈ sharpOffBand S V :=
    offBand_exp_mem S zero_amplitude (ae_of_all _ fun _ _ => rfl)
  have hp := offBand_pair S T hT (offBand_exp_mem S hg hgV) hv
  have hp₀ : ⟪S.expVec 0,T S.vac⟫_ℂ = ⟪S.vac,T S.vac⟫_ℂ := rfl
  have hmove (u : H.E) : ⟪u,T S.vac⟫_ℂ = ⟪S.displacement f u,U S.vac⟫_ℂ := by
    change ⟪u,S.displacement (-f) (U S.vac)⟫_ℂ = _
    rw [← S.displacement_symm hf]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      ((S.displacement f).inner_map_map u ((S.displacement f).symm (U S.vac))).symm
  rw [← hp₀,hmove,hmove,S.ordinary hf hg,S.ordinary hf zero_amplitude,
    inner_smul_left,inner_smul_left,add_zero,shiftCoeff,shiftCoeff,
    exterior_pair_zero hfV hgV,show pairAmp f 0 = 0 by simp [pairAmp],mul_assoc] at hp
  exact mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 (Complex.exp_ne_zero _)) hp

private theorem outerPhase_coherent (S : Sectors H) {w : Space3 → ℝ} (hw : Measurable w)
    (t : ℝ) {g : Amp} (hg : Amplitude g) :
    ((sharpAdditiveObservable w hw).spectral S).bounded (wave t) (S.expVec g) =
      S.expVec (sharpMomentumPhase w t g) := by
  apply S.ext
  intro n
  filter_upwards [(sharpAdditiveObservable w hw).spectral_bounded S (waveBB t) n (S.expVec g),
    S.exponential hg n, S.exponential (sharpMomentumPhase_valid hw t hg) n] with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  funext σ
  have hprod : wave t ((sharpAdditiveObservable w hw).value n k) = ∏ j, wave t (w (k j)) := by
    simp only [wave,sharpAdditiveObservable,Finset.mul_sum,Complex.ofReal_sum,Complex.exp_sum]
  simp only [exponentialSector,Pi.smul_apply,smul_eq_mul,sharpMomentumPhase,Finset.prod_mul_distrib,
    ← mul_div_assoc,hprod]

/-- Exterior momentum phases commute with a local unitary on every
exterior packet. The weight can be any measurable function zero on the
active band. -/
theorem sharpReturn_localKick_outside_phase (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {w : Space3 → ℝ} (hw : Measurable w)
    (hwV : ∀ k ∈ V, w k = 0) (U : Unitary H H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U (S.displacement f v) = S.displacement f (U v))
    (t : ℝ) {v : H.E} (hv : v ∈ sharpOffBand S V) :
    let A := (sharpAdditiveObservable w hw).spectral S
    A.bounded (wave t) (U v) = U (A.bounded (wave t) v) := by
  intro A
  let Q (s : ℝ) := A.bounded (wave s)
  have hQadj : (Q t).adjoint = Q (-t) := by
    change (A.bounded (wave t)).adjoint = A.bounded (wave (-t))
    rw [boundedAdj A (waveBB t),← waveNeg]
  have hVac (s : ℝ) : Q s S.vac = S.vac := by
    have hzero : sharpMomentumPhase w s (0 : Amp) = 0 := by
      funext k i
      simp [sharpMomentumPhase]
    simpa only [Sectors.vac,hzero] using outerPhase_coherent S hw s zero_amplitude
  have hfixed : Q t (U S.vac) = U S.vac := by
    apply eqByTotal S.total
    rintro ⟨g,hg⟩
    let p := V.indicator g
    let q := Vᶜ.indicator g
    have hp : Amplitude p := indicator_amp hV hg
    have hq : Amplitude q := indicator_amp hV.compl hg
    have hpV : ∀ᵐ k ∂volume, k ∉ V → p k = 0 :=
      ae_of_all _ fun _ hk => Set.indicator_of_notMem hk _
    have hqV (s : ℝ) : ∀ᵐ k ∂volume, k ∈ V → sharpMomentumPhase w s q k = 0 := by
      exact ae_of_all _ fun k hk => by simp [sharpMomentumPhase,q,hk]
    have hqV₀ : ∀ᵐ k ∂volume, k ∈ V → q k = 0 :=
      ae_of_all _ fun k hk => Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hk) _
    have hs : g = p+q := by
      funext k
      by_cases hk : k ∈ V <;> simp [p,q,Set.indicator,hk]
    have hφ : sharpMomentumPhase w (-t) (p+q) = p + sharpMomentumPhase w (-t) q := by
      funext k
      by_cases hk : k ∈ V
      · simp [sharpMomentumPhase,p,q,Set.indicator,hk,hwV k hk,wave]
      · simp [sharpMomentumPhase,p,q,Set.indicator,hk]
    change ⟪S.expVec g,Q t (U S.vac)⟫_ℂ = ⟪S.expVec g,U S.vac⟫_ℂ
    rw [← (Q t).adjoint_inner_left,hQadj,outerPhase_coherent S hw (-t) hg,hs,hφ,
      exterior_coherent_pair S U hU hp (sharpMomentumPhase_valid hw (-t) hq) hpV (hqV (-t)),
      exterior_coherent_pair S U hU hp hq hpV hqV₀]
    congr 1
    rw [← outerPhase_coherent S hw (-t) hq]
    change ⟪Q (-t) (S.expVec q),S.vac⟫_ℂ = ⟪S.expVec q,S.vac⟫_ℂ
    rw [← hQadj,(Q t).adjoint_inner_left,hVac]
  let D : Op H := (Q t).comp (unitaryOp U) - (unitaryOp U).comp (Q t)
  have hK : sharpOffBand S V ≤ D.ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,hgV,rfl⟩
      have hgv : ∀ᵐ k ∂volume, k ∈ V → sharpMomentumPhase w t g k = 0 :=
        hgV.mono fun k hk h => by simp [sharpMomentumPhase,hk h]
      have hc := sharpMomentumPhase_valid hw t hg
      have hcomm : Q t (U (S.displacement g S.vac)) =
          U (Q t (S.displacement g S.vac)) := by
        change A.bounded (wave t) (U (S.displacement g S.vac)) =
          U (A.bounded (wave t) (S.displacement g S.vac))
        rw [hU g hg hgV,sharpAdditiveObservable_phase_covariance S hw t hg,
          sharpAdditiveObservable_phase_covariance S hw t hg,hU _ hc hgv]
        change S.displacement (sharpMomentumPhase w t g) (Q t (U S.vac)) =
           S.displacement (sharpMomentumPhase w t g) (U (Q t S.vac))
        rw [hfixed,hVac]
      have hmap : D (S.displacement g S.vac) = 0 := sub_eq_zero.mpr hcomm
      rw [Sectors.vac,S.displacement_vac hg,map_smul] at hmap
      exact (smul_eq_zero.mp hmap).resolve_left (Complex.exp_ne_zero _)
    · exact D.isClosed_ker
  exact sub_eq_zero.mp (hK hv)

/-- The exact law of any exterior additive weight is unchanged by the local
unitary on an exterior packet. -/
theorem sharpReturn_localKick_outside_law (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {w : Space3 → ℝ} (hw : Measurable w)
    (hwV : ∀ k ∈ V, w k = 0) (U : Unitary H H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U (S.displacement f v) = S.displacement f (U v))
    {v : H.E} (hv : v ∈ sharpOffBand S V) :
    let A := (sharpAdditiveObservable w hw).spectral S
    A.law (U v) = A.law v := by
  intro A
  let := A.finite (U v)
  let := A.finite v
  apply Measure.ext_of_charFun
  funext t
  simp only [← waveChar, ← boundedDiag _ (waveBB t)]
  rw [sharpReturn_localKick_outside_phase S hV hw hwV U hU t hv, U.inner_map_map]

end QG.Scalar.Fields
