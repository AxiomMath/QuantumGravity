import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTLabel

/-! The unchanged reciprocal list supplies the raw TT input, the
two signed envelope profile and the installed-span consumer. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Canonical Canonical.StationSources

set_option autoImplicit false

def grazingLiteralReciprocalTT {I : Type} (χ : ContDiffBump (0 : Space3))
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖)
    (n : I → Fin 3 → ℤ) (p : I × Bool) : TT :=
  grazingLiteralTT χ b hH hb z (grazingReciprocalSite (2 * Real.pi / d) (n p.1)) hd K w p.2 hann

/-- Same exact rescaled envelope profile used in the infrared theorem, now for actual TT
labels on the original reciprocal sites. -/
theorem grazingLiteralReciprocalTT_envelopes (χ : ContDiffBump (0 : Space3))
    (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (Z V J : ℝ) (hJ : 0 ≤ J) :
    ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧
      ∀ {I : Type} (z : Space3) {d K w : ℝ} (hd : 0 < d)
        (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖)
        (n : I → Fin 3 → ℤ), ‖z‖ ≤ Z → d ≤ 1 → 0 < K → 1 ≤ K * d →
        0 < w → d ≤ J * w →
        (∀ i, ‖grazingReciprocalSite (2 * Real.pi / d) (n i)‖ ≤ V * K) →
        let ξ := fun p : I × Bool => grazingReciprocalSite (2 * Real.pi / d) (n p.1)
        let T := grazingLiteralReciprocalTT χ b hH hb z hd K w hann n
        ∃ ePlus eMinus : I × Bool → Axis → Axis → 𝓢(Space3, ℂ),
          (∀ p i j q, schwartzSeminormFamily ℝ Space3 ℂ q (ePlus p i j) ≤ S q / d) ∧
          (∀ p i j q, schwartzSeminormFamily ℝ Space3 ℂ q (eMinus p i j) ≤ S q / d) ∧
          ∀ p i j (x : Space3), ((T p).val i j (z + d • x) : ℂ) =
            (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) *
              (grazingCarrierPhase (ξ p) (d • x) * ePlus p i j x +
                grazingCarrierPhase (-ξ p) (d • x) * eMinus p i j x) := by
  obtain ⟨S, hS, hBound⟩ := grazingRawRealTensorComponent_envelopes χ b hH hb Z V J hJ
  refine ⟨S, hS, ?_⟩
  intro I z d K w hd hann n hz hd₁ hK hKd hw hdw hξ ξ T
  choose p m hp hm hprofile using fun p : I × Bool =>
    hBound z (ξ p) hz (hξ p.1) hd hd₁ hK hKd hw hdw p.2
  refine ⟨p, m, hp, hm, fun a i j x => ?_⟩
  change ((grazingLiteralTT χ b hH hb z (ξ a) hd K w a.2 hann).val i j (z + d • x) : ℂ) = _
  rw [grazingLiteralTT_component]
  exact hprofile a i j x

/-- The actual TT synthesis has the lower Fourier Gram on the
literal list, without a component-matching premise. -/
theorem grazingLiteralReciprocalTT_rawGram
    (χ : ContDiffBump (0 : Space3)) {r ρ α Z V U : ℝ} (J : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hα : 0 < α)
    (hZ : 0 ≤ Z) (hV : 0 ≤ V) (hU : 0 ≤ U) :
    ∃ g > 0, ∃ C ≥ 0, ∃ L ≥ 0, ∀ {I : Type} [Fintype I] (n : I → Fin 3 → ℤ),
      Function.Injective n → (∀ i j, n i ≠ -n j) →
      ∀ (a : Fin 3 → ℝ) {d K w : ℝ} (hd : 0 < d), 1 ≤ K → 0 < w → w + Real.sqrt w ≤ 1 →
      3 * (C * Real.sqrt w + L / (K * w)) ≤ (r ^ 2 * ρ * α ^ 2) / 2 →
      let μ := (volume : Measure Space3).restrict (grazingOriginalCube a d)
      let ξ := fun p : I × Bool => grazingReciprocalSite (2 * Real.pi / d) (grazingSignedSite n p)
      ∀ (b : Test) {H : Set Space3} (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0) (z : Space3)
        (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖),
        z ∈ Metric.closedBall 0 Z → r ≤ ‖z‖ → χ.rOut ≤ ‖z‖ →
        (∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 Z ∧ ‖x - z‖ ≤ J * w ∧ χ.rOut ≤ ‖x‖) →
        (∀ᵐ x ∂μ, (fun y => b (d⁻¹ • (y - z))) =ᶠ[𝓝 x] (fun _ => 1)) →
        (∀ p, ρ * K ≤ ‖ξ p‖ ∧ ‖ξ p‖ ≤ V * K) →
        (∀ p, α * K * Real.sqrt w ≤ ‖grazingAngularPart z (ξ p)‖ ∧
          ‖grazingAngularPart z (ξ p)‖ ≤ U * K * Real.sqrt w) →
        let T := grazingLiteralReciprocalTT χ b hH hb z hd K w hann n
        ∀ c : I × Bool → ℝ,
          g * grazingSlotNorm c ≤ normAmp (fourierSlice (∑ p, c p • ((T p, 0) : Slice))) := by
  obtain ⟨g, hg, C, hC, L, hL, hGram⟩ := grazingReciprocalRawGram_uniform χ J hr hρ hα hZ hV hU
  refine ⟨g, hg, C, hC, L, hL, ?_⟩
  intro I _ n hn hopp a d K w hd hK hw small precision μ ξ b H hH hb z hann hz hzr hzχ
    hμ hBump hξ hang T c
  refine hGram n hn hopp a hd hK hw small precision b z T hz hzr hzχ hμ hBump hξ hang ?_ c
  exact fun p v => Filter.Eventually.of_forall fun x =>
    grazingLiteralTT_component χ b hH hb z _ hd K w p.2 hann v.1 v.2 x

/-- A supplied span inclusion for the installed axes gives the exact
linear synthesis equality used for Gram correction. -/
theorem grazingInstalled_correction_of_span {c : Constants} {x : Realized c} {w : Field x}
    (E : BumpFrame w) (T : Fin E.n → TT)
    (span : ∀ j, ((E.tensor j, 0) : Slice) ∈ Submodule.span ℝ (Set.range fun i => ((T i, 0) : Slice))) :
    ∃ correct : (Fin E.n → ℝ) →ₗ[ℝ] (Fin E.n → ℝ),
      ∀ a, grazingTensorSlice E a = ∑ i, correct a i • ((T i, 0) : Slice) := by
  classical
  choose c h using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (span j)
  let col (j : Fin E.n) : (Fin E.n → ℝ) →ₗ[ℝ] (Fin E.n → ℝ) :=
    (LinearMap.toSpanSingleton ℝ (Fin E.n → ℝ) (c j)).comp (LinearMap.proj j)
  refine ⟨∑ j, col j, fun a => ?_⟩
  have he (i : Fin E.n) : ((∑ j, col j) a) i = ∑ j, a j * c j i := by
    simp [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [grazingTensorSlice, ← h]
  simp_rw [he, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- Transfer the two-phase bank estimates to a frame whose tensor columns lie
in that bank's real span. The installed axes supply the normalization of the
correcting coefficients through their existing skew pairing. -/
theorem grazingInstalled_infrared_of_reciprocalSpan
    (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) {η B g : ℝ}
    (hη : 0 < η) (hB : 0 ≤ B) (hg : 0 < g) :
    ∃ R ≥ 0, ∀ {c : Constants} {x : Realized c} {w : Field x}
      (E : BumpFrame w) {I : Type} [Fintype I] (_ : (I × Bool) ≃ Fin E.n)
      (T : I × Bool → TT) (n : I → Fin 3 → ℤ) {L K d : ℝ},
      Function.Injective n → 0 < L → 0 < K → 0 < d → d ≤ 1 → 1 ≤ K * d ^ 2 →
      (∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)) →
      (∀ j, ((E.tensor j, 0) : Slice) ∈
        Submodule.span ℝ (Set.range fun p => ((T p, 0) : Slice))) →
      (∀ a : I × Bool → ℝ,
        g * grazingSlotNorm a ≤ normAmp (fourierSlice (∑ p, a p • ((T p, 0) : Slice)))) →
      let ξ := fun p : I × Bool => grazingReciprocalSite (2 * Real.pi / d) (n p.1)
      ∀ (κ z : Space3) (ePlus eMinus : I × Bool → Axis → Axis → 𝓢(Space3, ℂ)),
      (∀ p, ‖ξ p - κ‖ ≤ B * K * d) →
      (∀ p, 2 * η * K ≤ ‖ξ p‖) →
      (∀ p i j q, schwartzSeminormFamily ℝ Space3 ℂ q (ePlus p i j) ≤ S q / d) →
      (∀ p i j q, schwartzSeminormFamily ℝ Space3 ℂ q (eMinus p i j) ≤ S q / d) →
      (∀ p i j (y : Space3), ((T p).val i j (z + d • y) : ℂ) =
        (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          (grazingCarrierPhase (ξ p) (d • y) * ePlus p i j y +
            grazingCarrierPhase (-ξ p) (d • y) * eMinus p i j y)) →
      GrazingTensorInfrared E K R := by
  obtain ⟨R, hR, bound⟩ :=
    grazingTensorInfrared_of_reciprocalBank S hS (δ := 2 * Real.pi)
      (by positivity) hη hB hg
  refine ⟨R, hR, ?_⟩
  intro c x w E I _ index T n L K d hn hL hK hd hd₁ hScale axes span lower
    ξ κ z ePlus eMinus cover carrier plus minus profile
  have span' (j : Fin E.n) : ((E.tensor j, 0) : Slice) ∈
      Submodule.span ℝ (Set.range fun k => (((T ∘ index.symm) k, 0) : Slice)) := by
    have range_eq : (Set.range fun p => ((T p, 0) : Slice)) =
        Set.range (fun k => (((T ∘ index.symm) k, 0) : Slice)) :=
      (index.symm.surjective.range_comp (fun p => ((T p, 0) : Slice))).symm
    rw [← range_eq]
    exact span j
  obtain ⟨correct, installation⟩ := grazingInstalled_correction_of_span E (T ∘ index.symm) span'
  let label (j : Fin E.n) := (n (index.symm j).1, (index.symm j).2)
  have label_injective : Function.Injective label := by
    intro a b hab
    apply index.symm.injective
    exact Prod.ext (hn (congrArg Prod.fst hab))
      (congrArg (fun p : (Fin 3 → ℤ) × Bool => p.2) hab)
  exact bound E (T ∘ index.symm) hL hK hd hd₁ hScale axes (grazingRawGram_reindex index T lower)
    correct installation label label_injective κ z (ePlus ∘ index.symm) (eMinus ∘ index.symm)
    (fun j => cover (index.symm j)) (fun j => carrier (index.symm j))
    (fun j => plus (index.symm j)) (fun j => minus (index.symm j)) (fun j => profile (index.symm j))

end QG.Scalar.Laboratory.NativePilotAdmission
