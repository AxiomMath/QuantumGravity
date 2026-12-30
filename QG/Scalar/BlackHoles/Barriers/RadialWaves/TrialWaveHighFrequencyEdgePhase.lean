import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencyOscillation
import QG.Scalar.BlackHoles.Barriers.RadialWaves.ExteriorWaveTaper
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveGluingChart

/-! Frequency decay of the localized nonstationary terms in the mode expansion. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.TrialFamily
open scoped ContDiff Interval Topology

namespace QG.Scalar.Barriers

private def phaseAmplitude (φ : ℝ → ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  g t/((deriv φ t : ℝ) : ℂ)

private theorem phaseAmplitude_smooth {a b : ℝ} {φ : ℝ → ℝ} {g : ℝ → ℂ}
    (hφ : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ φ t)
    (hφ' : ∀ t ∈ uIcc a b, deriv φ t ≠ 0)
    (hg : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ g t) :
    ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (phaseAmplitude φ g) t := by
  intro t ht
  have hd : ContDiffAt ℝ ∞ (fun s => ((deriv φ s : ℝ) : ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t ((hφ t ht).derivWithin (m := ∞) (by simp))
  change ContDiffAt ℝ ∞ (fun x => g x/((deriv φ x : ℝ) : ℂ)) t
  simp_rw [div_eq_mul_inv]
  exact (hg t ht).mul (hd.fun_inv (Complex.ofReal_ne_zero.mpr (hφ' t ht)))

private theorem phaseAmplitude_flat {φ : ℝ → ℝ} {g : ℝ → ℂ} {a : ℝ}
    (ha : g =ᶠ[𝓝 a] fun _ => 0) : phaseAmplitude φ g =ᶠ[𝓝 a] fun _ => 0 :=
  ha.mono (fun t ht => by simp [phaseAmplitude,ht])

private theorem phaseAmplitude_deriv_flat {φ : ℝ → ℝ} {g : ℝ → ℂ} {a : ℝ}
    (ha : g =ᶠ[𝓝 a] fun _ => 0) : deriv (phaseAmplitude φ g) =ᶠ[𝓝 a] fun _ => 0 :=
  (phaseAmplitude_flat (φ := φ) ha).deriv.mono (fun t ht => ht.trans (deriv_const t 0))

/-- An endpoint expansion of order `n` after extracting the upper
endpoint phase. The recurrence records the normalized amplitude and
its derivative, with the inverse oscillatory frequency supplied as `r`. -/
def trialWavePhaseEndpoint (φ : ℝ → ℝ) (b : ℝ) (r : ℂ) : ℕ → (ℝ → ℂ) → ℂ
  | 0, _ => 0
  | n+1, g => r * (phaseAmplitude φ g b - trialWavePhaseEndpoint φ b r n (deriv (phaseAmplitude φ g)))

/-- The amplitude left under the integral after `n` integrations by parts. -/
def trialWavePhaseResidual (φ : ℝ → ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, g => g
  | n+1, g => trialWavePhaseResidual φ n (deriv (phaseAmplitude φ g))

/-- The two endpoint symbols and the oriented remainder are exact at any
order. Keeping the remainder as an integral gives a uniform estimate as
soon as the residual amplitude has a uniform bound. -/
theorem trialWave_phase_endpoint_expansion {a b k : ℝ} {φ : ℝ → ℝ} {g : ℝ → ℂ}
    (hk : 0 < k) (hφ : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ φ t)
    (hφ' : ∀ t ∈ uIcc a b, deriv φ t ≠ 0)
    (hg : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ g t) (n : ℕ) :
    let r := (Complex.I*(k : ℂ))⁻¹
    (∫ t in a..b, g t*cis (k*φ t)) =
      trialWavePhaseEndpoint φ b r n g*cis (k*φ b) -
      trialWavePhaseEndpoint φ a r n g*cis (k*φ a) +
      (-r)^n * (∫ t in a..b, trialWavePhaseResidual φ n g t*cis (k*φ t)) := by
  dsimp only
  induction n generalizing g with
  | zero => simp only [trialWavePhaseEndpoint, trialWavePhaseResidual, zero_mul, sub_self,
      pow_zero, one_mul, zero_add]
  | succ n ih =>
      let G := phaseAmplitude φ g
      have hG := phaseAmplitude_smooth hφ hφ' hg
      have heq : (∫ t in a..b, g t*cis (k*φ t)) =
          ∫ t in a..b, ((deriv φ t : ℝ) : ℂ)*G t*cis (k*φ t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        rw [show ((deriv φ t : ℝ) : ℂ)*G t = g t by
          dsimp only [G,phaseAmplitude]
          field_simp [Complex.ofReal_ne_zero.mpr (hφ' t ht)] ]
      rw [heq, trialWave_phase_integral_parts hk hφ hG,
        ih (fun t ht => (hG t ht).derivWithin (m := ∞) (by simp))]
      simp only [trialWavePhaseEndpoint, trialWavePhaseResidual, pow_succ]
      ring

/-- A bound on the residual amplitude works uniformly in the phase,
amplitude, and both endpoints of the oriented integration interval. -/
theorem trialWave_phase_endpoint_error {a b k C : ℝ} {φ : ℝ → ℝ} {g : ℝ → ℂ}
    (hk : 0 < k) (hφ : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ φ t)
    (hφ' : ∀ t ∈ uIcc a b, deriv φ t ≠ 0)
    (hg : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ g t) (n : ℕ)
    (hC : ∀ t ∈ uIoc a b, ‖trialWavePhaseResidual φ n g t‖ ≤ C) :
    let r := (Complex.I*(k : ℂ))⁻¹
    ‖(∫ t in a..b, g t*cis (k*φ t)) -
      (trialWavePhaseEndpoint φ b r n g*cis (k*φ b) -
        trialWavePhaseEndpoint φ a r n g*cis (k*φ a))‖ ≤ C*|b-a|/k^n := by
  dsimp only
  rw [trialWave_phase_endpoint_expansion hk hφ hφ' hg n, add_sub_cancel_left,
    norm_mul, norm_pow, norm_neg, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hk.le]
  have hbound : ‖∫ t in a..b, trialWavePhaseResidual φ n g t*cis (k*φ t)‖ ≤ C*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    simpa only [norm_mul, norm_cis, mul_one] using hC t ht
  convert mul_le_mul_of_nonneg_left hbound (pow_nonneg (inv_nonneg.mpr hk.le) n) using 1
  rw [inv_pow, div_eq_mul_inv, mul_comm]

/-- If the lower endpoint lies in a zero collar, the nonstationary
integral has an arbitrary-order symbol at the upper endpoint alone.
The lower edge contributes no terms to the expansion. -/
theorem trialWave_edge_phase_symbol {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ φ t)
    (hφ' : ∀ t ∈ uIcc a b, deriv φ t ≠ 0) (n : ℕ) {g : ℝ → ℂ}
    (hg : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ g t) (ha : g =ᶠ[𝓝 a] fun _ => 0) :
    ∃ C ≥ (0:ℝ), ∀ k > 0,
      ‖(∫ t in a..b, g t*cis (k*φ t)) -
        trialWavePhaseEndpoint φ b (Complex.I*(k : ℂ))⁻¹ n g*cis (k*φ b)‖ ≤ C/k^n := by
  induction n generalizing g with
  | zero =>
      have hgc : ContinuousOn g (uIcc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
      obtain ⟨B,hB⟩ := isCompact_uIcc.bddAbove_image hgc.norm
      refine ⟨(max 0 B)*|b-a|,by positivity,fun k _ => ?_⟩
      simp only [trialWavePhaseEndpoint,zero_mul,sub_zero,pow_zero,div_one]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      simpa only [norm_mul,norm_cis,mul_one] using
        (hB ⟨t,uIoc_subset_uIcc ht,rfl⟩).trans (le_max_right 0 B)
  | succ n ih =>
      let G := phaseAmplitude φ g
      have hG := phaseAmplitude_smooth hφ hφ' hg
      have hGa := phaseAmplitude_flat (φ := φ) ha
      obtain ⟨B,hB,hest⟩ := ih (fun t ht => (hG t ht).derivWithin (m := ∞) (by simp))
        (phaseAmplitude_deriv_flat (φ := φ) ha)
      refine ⟨B,hB,fun k hk => ?_⟩
      have heq : (∫ t in a..b, g t*cis (k*φ t)) =
          ∫ t in a..b, ((deriv φ t : ℝ) : ℂ)*G t*cis (k*φ t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        rw [show ((deriv φ t : ℝ) : ℂ)*G t = g t by
          dsimp only [G,phaseAmplitude]
          field_simp [Complex.ofReal_ne_zero.mpr (hφ' t ht)] ]
      rw [heq,trialWave_phase_integral_parts hk hφ hG,hGa.eq_of_nhds]
      simp only [trialWavePhaseEndpoint,zero_mul,sub_zero]
      set r := (Complex.I*(k : ℂ))⁻¹
      have he : r * (G b*cis (k*φ b) - ∫ t in a..b, deriv G t*cis (k*φ t)) -
          r * (G b-trialWavePhaseEndpoint φ b r n (deriv G))*cis (k*φ b) =
          -r*((∫ t in a..b, deriv G t*cis (k*φ t)) -
            trialWavePhaseEndpoint φ b r n (deriv G)*cis (k*φ b)) := by ring
      rw [he,norm_mul,norm_neg]
      have hr : ‖r‖ = k⁻¹ := by
        simp only [r,norm_inv,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hk.le]
      rw [hr]
      exact (mul_le_mul_of_nonneg_left (hest k hk) (inv_nonneg.mpr hk.le)).trans_eq
        (by simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]; ring)

private theorem phaseEndpoint_flat {φ : ℝ → ℝ} {g : ℝ → ℂ} {b : ℝ} (r : ℂ) (n : ℕ)
    (hb : g =ᶠ[𝓝 b] fun _ => 0) : trialWavePhaseEndpoint φ b r n g = 0 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
      rw [trialWavePhaseEndpoint,(phaseAmplitude_flat hb).eq_of_nhds,
        ih (phaseAmplitude_deriv_flat hb),sub_zero,mul_zero]

/-- Localized amplitudes whose endpoint contributions vanish gain any
number of inverse powers of frequency. The phase need only have nonzero
derivative on the integration interval. -/
theorem trialWave_localized_phase_rapid {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ φ t)
    (hφ' : ∀ t ∈ uIcc a b, deriv φ t ≠ 0) (n : ℕ) {g : ℝ → ℂ}
    (hg : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ g t)
    (ha : g =ᶠ[𝓝 a] fun _ => 0) (hb : g =ᶠ[𝓝 b] fun _ => 0) :
    ∃ C ≥ (0:ℝ), ∀ k > 0, ‖∫ t in a..b, g t*cis (k*φ t)‖ ≤ C/k^n := by
  obtain ⟨C,hC,h⟩ := trialWave_edge_phase_symbol hφ hφ' n hg ha
  refine ⟨C,hC,fun k hk => ?_⟩
  simpa only [phaseEndpoint_flat _ _ hb,zero_mul,sub_zero] using h k hk

/-- A smooth amplitude compactly supported between the endpoints meets
the localized rapid decay hypotheses uniformly for all positive
frequencies. -/
theorem trialWave_compact_phase_rapid {a b : ℝ} {φ : ℝ → ℝ}
    (hab : a ≤ b) (hφ : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ φ t)
    (hφ' : ∀ t ∈ Icc a b, deriv φ t ≠ 0) (n : ℕ) {g : ℝ → ℂ}
    (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ g t) (hs : tsupport g ⊆ Ioo a b) :
    ∃ C ≥ (0:ℝ), ∀ k > 0, ‖∫ t : ℝ, g t*cis (k*φ t)‖ ≤ C/k^n := by
  have hzero (t : ℝ) (ht : t ∉ Ioo a b) : g =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isClosed_tsupport g |>.isOpen_compl.mem_nhds (show t ∉ tsupport g from
      fun h => ht (hs h))] with s hs'
    exact Function.notMem_support.mp (fun h => hs' (subset_closure h))
  obtain ⟨C,hC,h⟩ := trialWave_localized_phase_rapid
    (fun t ht => hφ t (uIcc_of_le hab ▸ ht)) (fun t ht => hφ' t (uIcc_of_le hab ▸ ht)) n
    (fun t ht => hg t (uIcc_of_le hab ▸ ht)) (hzero a (by simp)) (hzero b (by simp))
  refine ⟨C,hC,fun k hk => ?_⟩
  have hs' : Function.support (fun t => g t*cis (k*φ t)) ⊆ Ioc a b := by
    intro t ht
    exact Ioo_subset_Ioc_self (hs (subset_closure (show t ∈ Function.support g from fun hz =>
      ht (by simp [hz]))))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs']
  exact h k hk

/-- The canonical tapered potential vanishes near the moving cut in
incoming coordinates once the design mass floor is met at its image. -/
theorem trialWave_physical_cut_potential_flat {d : Taper} {S : Static d} {l : Tag}
    (H : QG.Canonical.BH.Trial S l) :
    ∃ M₀ > (0:ℝ), ∀ s ∈ Icc H.start (H.η (M l*(last l+2))),
      M₀ ≤ H.m (H.u (s,d.D)).1 → ContinuousAt H.u (s,d.D) →
      ∀ᶠ p in 𝓝 ((s,d.D) : Plane), ∀ i : Multiplet,
        H.B p * potential d.ζ i.1 i.2 (background S H.m) Prod.snd (H.u p)/2 = 0 := by
  obtain ⟨M₀,hM₀,hzero⟩ := exteriorPotential_vanishes_near S
  refine ⟨M₀,hM₀,fun s hs hm hu => ?_⟩
  have hx : (s,d.D) ∈ source d H.start (H.η (M l*(last l+2))) :=
    ⟨hs,(by linarith only [d.limits.1,d.limits.2.2]),le_rfl⟩
  have hr : d.D ≤ pos H.m (H.u (s,d.D)) := (H.coordinates.radius (s,d.D) hx).ge
  have hms : ContDiff ℝ ∞ H.m := contDiff_infty.mpr H.pre.2.2.2.1
  have he : ∀ᶠ p in 𝓝 ((s,d.D) : Plane), ∀ i : Multiplet,
      potential d.ζ i.1 i.2 (background S H.m) Prod.snd (H.u p) = 0 :=
    hu.tendsto.eventually (hzero H.m (H.u (s,d.D)) hm hr hms.continuous.continuousAt)
  exact he.mono fun p hp i => (congrArg (fun v : ℝ => H.B p * v / 2) (hp i)).trans
    ((congrArg (fun v : ℝ => v / 2) (mul_zero (H.B p))).trans (zero_div 2))

/-- The radial coupling of the outgoing affine phase has no moving-cut
endpoint term at any inverse-frequency order under the strict taper
margin. The coefficients retained at the observation radius are those
of the actual potential. The bound is for a fixed stamp and radius. -/
theorem trialWave_physical_cut_radial_symbol {d : Taper} {S : Static d} {l : Tag}
    (H : QG.Canonical.BH.Trial S l) {lo : ℝ}
    (J : TrialOutgoingChart H.start (M l) H.speed
      (Icc H.start (H.η (M l*(last l+2))) ×ˢ Icc lo d.D)) :
    ∃ M₀ > (0:ℝ), ∀ s ∈ Icc H.start (H.η (M l*(last l+2))),
      M₀ ≤ H.m (H.u (s,d.D)).1 → ContinuousAt H.u (s,d.D) →
      ∀ (i : Multiplet) (x : ℝ) (n : ℕ),
        let φ (y : ℝ) := -J.label (s,y)
        let L (y : ℝ) : ℂ := (H.B (s,y) *
          potential d.ζ i.1 i.2 (background S H.m) Prod.snd (H.u (s,y))/2 : ℝ)
        (∀ y ∈ uIcc d.D x, ContDiffAt ℝ ∞ L y) →
        ∃ C ≥ (0:ℝ), ∀ k > 0,
          ‖(∫ y in d.D..x, L y*cis (k*φ y)) -
            trialWavePhaseEndpoint φ x (Complex.I*(k : ℂ))⁻¹ n L*cis (k*φ x)‖ ≤ C/k^n := by
  obtain ⟨M₀,hM₀,hzero⟩ := trialWave_physical_cut_potential_flat H
  refine ⟨M₀,hM₀,fun s hs hm hu i x n => ?_⟩
  dsimp only
  intro hL
  let φ (y : ℝ) := -J.label (s,y)
  let L (y : ℝ) : ℂ := (H.B (s,y) *
    potential d.ζ i.1 i.2 (background S H.m) Prod.snd (H.u (s,y))/2 : ℝ)
  have hφ : ContDiff ℝ ∞ φ :=
    (J.labelSmooth.comp (contDiff_const.prodMk contDiff_id)).neg
  have hφ' (y : ℝ) : deriv φ y ≠ 0 := by
    have hd := ((J.labelSmooth.differentiable (by simp) (s,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y s).prodMk (hasDerivAt_id' y))).neg
    change HasDerivAt φ (-dr J.label (s,y)) y at hd
    rw [hd.deriv]
    exact neg_ne_zero.mpr (J.decreasing (s,y)).ne
  have hflat : L =ᶠ[𝓝 d.D] fun _ => 0 := by
    have hpath : ContinuousAt (fun y : ℝ => (s,y)) d.D :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hpath.tendsto (hzero s hs hm hu)] with y hy
    simp only [L,hy i,Complex.ofReal_zero]
  exact trialWave_edge_phase_symbol (fun _ _ => hφ.contDiffAt) (fun y _ => hφ' y) n hL hflat

end QG.Scalar.Barriers
