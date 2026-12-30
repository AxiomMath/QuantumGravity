import QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondAnnulus
import QG.Scalar.Fields.Returns.Sharp.SharpReturnPhysicalFrozenPairing
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBraContinuity

/-! The positive pairing uses the actual bounded-count spectral projection
of the interacting closing kick and a uniform vacuum modulus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- Consume the exact bounded-annular-count test supplied by a chosen
localized annulus. This applies to the soft witness and to the general
bounded-annulus witness. -/
theorem sharpReturn_physical_pairing_of_annularTests
    (S : Sectors x.H) (w : Field x) (z : Label)
    (hAnn : Annular (amplitude c.hbar z)) {L : ℝ} (hL : 0 < L) {b : ℝ}
    {l r : ℝ} (hlr : l < r) {V : Set Space3} (hV : MeasurableSet V) (K : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hTests : SharpReturnAnnularTests S w z L b (Icc l r) V hV K μ)
    {R : Radius} {p : Body.Calibration R} {F : Factors x} (M : Body.Assignment F p)
    (v ξ : ℕ → x.H.E) {β : ℝ} (hβ : 0 < β)
    (hRows : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ‖v i‖ = 1 ∧ M.fixed (v i) = v i ∧
      M.compressed.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) (v i) = v i)
    (hExterior : ∀ᶠ i in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (v i) k σ ≠ 0 → ∀ j, k j ∉ V)
    (hfirst : ∀ᶠ i in atTop, w.W ((L*b) • dilate L (amplitude c.hbar z)) (x.J (v i)) =
      (β : ℂ) • x.J (v i) + ξ i)
    (hlow : Tendsto (fun i : ℕ => ‖x.D.energy.P (Iic (2*(c.mass*(i:ℝ)^4))) (ξ i)‖)
      atTop (𝓝 0)) :
    let Q := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
    let P := carry x.J Q
    ∀ᶠ i in atTop, ∃ t ∈ Icc l r, β*μ^2/4 ≤
      ‖⟪P (sharpReturnSecond w z L b t (x.J (v i))),
        exitRun w (closingPulse c t z hAnn) L b (x.J (v i))⟫_ℂ‖ := by
  obtain ⟨hnorm,hbra,_,hcont⟩ := hTests
  let E := Ioc (0:ℝ) (K:ℝ)
  let C := (sharpBandCount V hV).spectral S
  let Q := C.P E
  let P := carry x.J Q
  let U := sharpReturnSecond w z L b
  have hQ : Body.project Q := by
    refine ⟨C.symm E measurableSet_Ioc,?_⟩
    exact (C.inter E E measurableSet_Ioc measurableSet_Ioc).symm.trans
      (congrArg C.P (inter_self E))
  have hP : Body.project P := by
    refine ⟨?_,?_⟩
    · change IsSelfAdjoint (carry x.J Q)
      rw [ContinuousLinearMap.isSelfAdjoint_iff', ← carryAdj, hQ.1.adjoint_eq]
    · change carry x.J Q * carry x.J Q = carry x.J Q
      ext u
      simp only [mul_apply_eq_comp,carryApply,x.J.symm_apply_apply]
      exact congrArg x.J (DFunLike.congr_fun hQ.2 (x.J.symm u))
  have hContract (u : x.H.E) : ‖P u‖ ≤ ‖u‖ := by
    dsimp only [P]
    rw [carryApply,LinearIsometryEquiv.norm_map]
    have hU := C.mass (x.J.symm u) univ MeasurableSet.univ
    rw [C.unit,one_apply_eq_self,LinearIsometryEquiv.norm_map] at hU
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← C.mass _ E measurableSet_Ioc, ← hU]
    let := C.finite (x.J.symm u)
    exact measureReal_mono (subset_univ E)
  have hLower : ∀ᶠ i in atTop, ∀ t ∈ Icc l r, μ ≤ ‖P (U t (x.J (v i)))‖ := by
    filter_upwards [hRows,hExterior] with i hi he t ht
    dsimp only [P]
    rw [carryApply,LinearIsometryEquiv.norm_map]
    exact hnorm t ht (v i) hi.1 he
  let bra (t : ℝ) (u : x.H.E) := (U t).symm (P (U t u))
  have hVac : Continuous (fun t => bra t (x.J S.vac)) :=
    sharpReturn_conjugateProjection_continuous U hcont P _
  have hMod (ρ : ℝ) (hρ : 0 < ρ) :
      ∃ ε > (0:ℝ), ∀ᶠ i : ℕ in atTop,
        ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, dist s t < ε →
          ‖bra t (x.J (v i)) - bra s (x.J (v i))‖ ≤ ρ := by
    obtain ⟨ε,hε,hm⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hVac.continuousOn) ρ hρ
    refine ⟨ε,hε,?_⟩
    filter_upwards [hRows,hExterior] with i hi he s hs t ht hst
    have hts : dist t s < ε := by rwa [dist_comm]
    have hh := hbra t s (v i) hi.1 (sharpOffBand_mem_of_wave S hV he)
    have he : dist (bra t (x.J (v i))) (bra s (x.J (v i))) =
        dist (bra t (x.J S.vac)) (bra s (x.J S.vac)) := by
      simpa only [bra,P,carryApply,U] using hh
    rw [← dist_eq_norm,he]
    exact (hm t ht s hs hts).le
  have hBound : ∀ᶠ i in atTop, ∀ t ∈ Icc l r, ‖P (U t (x.J (v i)))‖ ≤ 1 := by
    filter_upwards [hRows] with i hi t _
    exact (hContract _).trans (by rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,hi.1])
  exact sharp_closing_pairing_on_interval_of_modulus w z hAnn hL hlr M v ξ hβ hμ hRows hfirst hlow
    (fun _ => P) (fun _ => hP) hLower hMod zero_le_one hBound

theorem sharpReturn_boundedPhysical_pairing
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) (hz : commutingShift z = 0)
    (hAnn : Annular (amplitude c.hbar z)) (hgN : 0 < normAmp (amplitude c.hbar z))
    (hflight : Continuous fun t : ℝ => ampLp (freeFlight t (amplitude c.hbar z)))
    {L : ℝ} (hL : 0 < L) {b : ℝ} (hb : b ≠ 0) {l r : ℝ} (hl : 0 < l) (hlr : l < r)
    {R : Radius} {p : Body.Calibration R} {F : Factors x} (M : Body.Assignment F p)
    (v ξ : ℕ → x.H.E) {β : ℝ} (hβ : 0 < β)
    (hRows : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ‖v i‖ = 1 ∧ M.fixed (v i) = v i ∧
      M.compressed.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) (v i) = v i)
    (hSoft : ∀ δ > (0:ℝ), ∀ᶠ i in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (v i) k σ ≠ 0 → ∀ j, ‖k j‖ < δ)
    (hfirst : ∀ᶠ i in atTop, w.W ((L*b) • dilate L (amplitude c.hbar z)) (x.J (v i)) =
      (β : ℂ) • x.J (v i) + ξ i)
    (hlow : Tendsto (fun i : ℕ => ‖x.D.energy.P (Iic (2*(c.mass*(i:ℝ)^4))) (ξ i)‖)
      atTop (𝓝 0)) :
    ∃ a₀ > (0:ℝ), ∃ a₁ : ℝ, a₀ ≤ a₁ ∧
      let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ a₁}
      ∃ hV : MeasurableSet V, ∃ K : ℕ, ∃ μ > (0:ℝ),
        let Q := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
        let P := carry x.J Q
        (∀ t (g : Amp), Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
          ∀ u : x.H.E, let U := (x.J.trans (sharpReturnSecond w z L b t)).trans x.J.symm
          U (S.displacement g u) = S.displacement g (U u)) ∧
        ∀ᶠ i in atTop, ∃ t ∈ Icc l r, β*μ^2/4 ≤
          ‖⟪P (sharpReturnSecond w z L b t (x.J (v i))),
            exitRun w (closingPulse c t z hAnn) L b (x.J (v i))⟫_ℂ‖ := by
  have hI : Icc l r ⊆ Ioi (0:ℝ) := fun _ ht => hl.trans_le ht.1
  obtain ⟨a₀,ha₀,a₁,ha₁,hV,K,μ,hμ,hnorm,hbra,hlocal,hcont⟩ :=
    sharpReturn_secondPhysical_boundedAnnular_local A S B hx w z hz hAnn hgN hflight hL hb
      isCompact_Icc ⟨l,le_rfl,hlr.le⟩ hI
  refine ⟨a₀,ha₀,a₁,ha₁,hV,K,μ,hμ,hlocal,?_⟩
  let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ a₁}
  have hExterior : ∀ᶠ i in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (v i) k σ ≠ 0 → ∀ j, k j ∉ V :=
    (hSoft a₀ ha₀).mono fun _ h n => (h n).mono fun _ hk σ hn j hj =>
      (hk σ hn j).not_ge hj.1
  exact sharpReturn_physical_pairing_of_annularTests S w z hAnn hL hlr hV K hμ
    ⟨hnorm,hbra,hlocal,hcont⟩ M v ξ hβ hRows hExterior hfirst hlow

end QG.Scalar.Fields
