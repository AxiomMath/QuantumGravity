import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalHighBank

/-! Uniform high-frequency estimates for an installed frame on the same
reciprocal grid, preserving both physical oscillator axes. -/

noncomputable section

open scoped SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem grazingInstalled_high_of_reciprocalSpan
    (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) {V B g : ℝ}
    (hV : 0 ≤ V) (hB : 0 ≤ B) (hg : 0 < g) (m : ℕ) :
    ∃ M ≥ 0, ∃ D ≥ 0, ∀ {c : Constants} {x : Realized c} {w : Field x}
      (E : BumpFrame w) {I : Type} [Fintype I] (_ : (I × Bool) ≃ Fin E.n)
      (T : I × Bool → TT) (n : I → Fin 3 → ℤ) {L K d : ℝ},
      Function.Injective n → 0 < L → 1 ≤ K → 0 < d → d ≤ 1 → 1 ≤ K * d ^ 2 →
      (∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)) →
      (∀ j, ((E.tensor j, 0) : Slice) ∈
        Submodule.span ℝ (Set.range fun p => ((T p, 0) : Slice))) →
      (∀ a : I × Bool → ℝ,
        g * grazingSlotNorm a ≤ normAmp (fourierSlice (∑ p, a p • ((T p, 0) : Slice)))) →
      let ξ := fun p : I × Bool => grazingReciprocalSite (2 * Real.pi / d) (n p.1)
      ∀ (κ z : Space3) (ePlus eMinus : I × Bool → Axis → Axis → 𝓢(Space3, ℂ)),
      (∀ p, ‖ξ p - κ‖ ≤ B * K * d) →
      (∀ p, ‖ξ p‖ ≤ V * K) →
      (∀ p i j q, schwartzSeminormFamily ℝ Space3 ℂ q (ePlus p i j) ≤ S q / d) →
      (∀ p i j q, schwartzSeminormFamily ℝ Space3 ℂ q (eMinus p i j) ≤ S q / d) →
      (∀ p i j (y : Space3), ((T p).val i j (z + d • y) : ℂ) =
        (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          (grazingCarrierPhase (ξ p) (d • y) * ePlus p i j y +
            grazingCarrierPhase (-ξ p) (d • y) * eMinus p i j y)) →
      GrazingTensorHigh E K M ∧
        GrazingTensorHighTail E K (V + 1) (D / (K * d ^ 2)^m) := by
  let C := Real.sqrt ((8 * Real.pi / 3) * (2 * B / (2 * Real.pi) + 2) ^ 3)
  obtain ⟨D₀, hD₀, bound₀⟩ :=
    grazingTensorHighTail_of_modulatedBank S hS hV (C := C) (Real.sqrt_nonneg _) hg 0
  obtain ⟨D, hD, bound⟩ :=
    grazingTensorHighTail_of_modulatedBank S hS hV (C := C) (Real.sqrt_nonneg _) hg m
  refine ⟨Real.sqrt (Real.sqrt ((1 + (V + 1)^2)^2 + D₀^2)), Real.sqrt_nonneg _, D, hD, ?_⟩
  intro c x w E I _ index T n L K d hn hL hK hd hd₁ hScale axes span lower
    ξ κ z ePlus eMinus cover carrier plus minus profile
  have span' (j : Fin E.n) : ((E.tensor j, 0) : Slice) ∈
      Submodule.span ℝ (Set.range fun k => (((T ∘ index.symm) k, 0) : Slice)) := by
    have range_eq : (Set.range fun p => ((T p, 0) : Slice)) =
        Set.range (fun k => (((T ∘ index.symm) k, 0) : Slice)) :=
      (index.symm.surjective.range_comp (fun p => ((T p, 0) : Slice))).symm
    rw [← range_eq]
    exact span j
  obtain ⟨correct, install⟩ := grazingInstalled_correction_of_span E (T ∘ index.symm) span'
  let label (j : Fin E.n) := (n (index.symm j).1, (index.symm j).2)
  have injective : Function.Injective label := by
    intro a b hab
    apply index.symm.injective
    exact Prod.ext (hn (congrArg Prod.fst hab))
      (congrArg (fun p : (Fin 3 → ℤ) × Bool => p.2) hab)
  have count := grazingReciprocalSlots_card label injective κ (δ := 2 * Real.pi)
    (by positivity) hB (zero_lt_one.trans_le hK) hd hScale (fun j => cover (index.symm j))
  have lower' := grazingRawGram_reindex index T lower
  have hTail₀ := bound₀ E (T ∘ index.symm) hL hK hd hd₁ hScale axes count lower' correct install
    z (ξ ∘ index.symm) (ePlus ∘ index.symm) (eMinus ∘ index.symm)
    (fun j => carrier (index.symm j)) (fun j => plus (index.symm j))
    (fun j => minus (index.symm j)) (fun j => profile (index.symm j))
  have hTail := bound E (T ∘ index.symm) hL hK hd hd₁ hScale axes count lower' correct install
    z (ξ ∘ index.symm) (ePlus ∘ index.symm) (eMinus ∘ index.symm)
    (fun j => carrier (index.symm j)) (fun j => plus (index.symm j))
    (fun j => minus (index.symm j)) (fun j => profile (index.symm j))
  exact ⟨grazingTensorHigh_of_tail E hL hK axes (by simpa only [pow_zero, div_one] using hTail₀),
    hTail⟩

end QG.Scalar.Laboratory.NativePilotAdmission
