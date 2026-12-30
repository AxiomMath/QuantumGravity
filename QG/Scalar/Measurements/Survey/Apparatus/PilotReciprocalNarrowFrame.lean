import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalNarrowBank

/-! Narrow paired-carrier leakage for the installed reciprocal frame. -/

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem grazingInstalled_pairedTail_of_reciprocalSpan
    (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) {V B g η Q : ℝ}
    (hV : 0 ≤ V) (hB : 0 ≤ B) (hg : 0 < g) (hη : 0 < η) (hQ : 0 ≤ Q) (m : ℕ) :
    ∃ D ≥ 0, ∀ {c : Constants} {x : Realized c} {w : Field x}
      (E : BumpFrame w) {I : Type} [Fintype I] (_ : (I × Bool) ≃ Fin E.n)
      (T : I × Bool → TT) (n : I → Fin 3 → ℤ) {L K d : ℝ},
      Function.Injective n → 0 < L → 1 ≤ K → 0 < d → d ≤ 1 → 1 ≤ K * d ^ 2 →
      d⁻¹ ≤ Q * (K * d ^ 2)^4 →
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
      ∀ radius, (B + η) * K * d ≤ radius →
      GrazingTensorPairedTail E K κ radius (D / (K * d ^ 2)^m) := by
  let C := Real.sqrt ((8 * Real.pi / 3) * (2 * B / (2 * Real.pi) + 2) ^ 3)
  obtain ⟨D, hD, bound⟩ :=
    grazingTensorSeparatedTail_of_modulatedBank S hS hV (C := C) (Real.sqrt_nonneg _) hg hη hQ m
  refine ⟨D, hD, ?_⟩
  intro c x w E I _ index T n L K d hn hL hK hd hd₁ hScale hLoss axes span lower
    ξ κ z ePlus eMinus cover carrier plus minus profile radius hRadius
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
  let U := (pairedCarriers κ radius)ᶜ
  have hU : MeasurableSet U := (measurableSet_ball.union measurableSet_ball).compl
  have sep (j : Fin E.n) (k : Space3) (hk : k ∈ U) :
      η * (K * d ^ 2) ≤ d * ‖k - ξ (index.symm j)‖ ∧
      η * (K * d ^ 2) ≤ d * ‖k + ξ (index.symm j)‖ := by
    let ν := ξ (index.symm j)
    have hnear : ‖ν - κ‖ ≤ B * K * d := cover (index.symm j)
    have hnear' : ‖κ - ν‖ ≤ B * K * d := by rwa [norm_sub_rev]
    have hp : radius ≤ ‖k - κ‖ :=
      le_of_not_gt fun hh => hk (Or.inl (Metric.mem_ball.mpr hh))
    have hm : radius ≤ ‖k + κ‖ := by
      rw [← sub_neg_eq_add]
      exact le_of_not_gt fun hh => hk (Or.inr (Metric.mem_ball.mpr hh))
    have hp' : ‖k - κ‖ ≤ ‖k - ν‖ + ‖ν - κ‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (k - ν) (ν - κ)
    have hm' : ‖k + κ‖ ≤ ‖k + ν‖ + ‖κ - ν‖ := by
      simpa only [show (k + ν) + (κ - ν) = k + κ by abel] using norm_add_le (k + ν) (κ - ν)
    have h₁ : η * K * d ≤ ‖k - ν‖ := by linarith only [hRadius, hp, hp', hnear]
    have h₂ : η * K * d ≤ ‖k + ν‖ := by linarith only [hRadius, hm, hm', hnear']
    have he : η * (K * d^2) = d * (η * K * d) := by ring
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_left h₁ hd.le, mul_le_mul_of_nonneg_left h₂ hd.le⟩
  exact bound E (T ∘ index.symm) hL hK hd hd₁ hScale hLoss axes count lower' correct install
    z (ξ ∘ index.symm) (ePlus ∘ index.symm) (eMinus ∘ index.symm)
    (fun j => carrier (index.symm j)) (fun j => plus (index.symm j))
    (fun j => minus (index.symm j)) (fun j => profile (index.symm j)) U hU sep

/-- At a fixed positive fraction of the published carrier scale and
a fixed positive fraction of the cube scale, the fourth power pays
the full inverse cube width. -/
theorem grazingPilotScale_envelopeFee {N K d σ δ : ℝ}
    (hN : 0 < N) (hσ : 0 < σ) (hδ : 0 < δ)
    (hK : σ * N^(9/4 : ℝ) ≤ K) (hd : δ / N ≤ d) :
    d⁻¹ ≤ (σ^4 * δ^9)⁻¹ * (K * d^2)^4 := by
  have hdpos := (div_pos hδ hN).trans_le hd
  have hKpos := (mul_pos hσ (Real.rpow_pos_of_pos hN _)).trans_le hK
  have hPow : (N^(9/4 : ℝ))^4 = N^9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have hBound : σ^4 * δ^9 ≤ K^4 * d^9 := by
    calc
      _ = (σ * N^(9/4 : ℝ))^4 * (δ / N)^9 := by
        rw [mul_pow, hPow, div_pow]
        field_simp
      _ ≤ _ := by
        gcongr
  have hMul : d * (K * d^2)^4 = K^4 * d^9 := by ring
  rw [inv_eq_one_div d]
  apply (div_le_iff₀ hdpos).2
  calc
    1 = (σ^4 * δ^9)⁻¹ * (σ^4 * δ^9) := by
      rw [inv_mul_cancel₀ (by positivity : σ^4 * δ^9 ≠ 0)]
    _ ≤ (σ^4 * δ^9)⁻¹ * (K^4 * d^9) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by rw [← hMul]; ring

end QG.Scalar.Laboratory.NativePilotAdmission
