import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateLatticeVolume
import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

/-! Counting the two real phases at the selected reciprocal sites of
one endpoint cube, with an arbitrary frequency centre. -/

noncomputable section
open WithLp
open scoped SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel Canonical Canonical.StationSources

set_option autoImplicit false

def grazingReciprocalSite (s : ℝ) (n : Fin 3 → ℤ) : Space3 :=
  toLp 2 (fun i => s * (n i : ℝ))

private theorem grazingReciprocalSite_sub (s : ℝ) (n m : Fin 3 → ℤ) :
    grazingReciprocalSite s (n - m) =
      grazingReciprocalSite s n - grazingReciprocalSite s m := by
  ext i
  change s * ((n i - m i : ℤ) : ℝ) = s * (n i : ℝ) - s * (m i : ℝ)
  rw [Int.cast_sub, mul_sub]

/-- The fixed shift of a reciprocal selection costs at most a factor
of two on its radius. The cell volume is unchanged. -/
theorem grazingReciprocalSites_card (S : Finset (Fin 3 → ℤ)) (ξ : Space3) {s r : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (cover : ∀ n ∈ S, ‖grazingReciprocalSite s n - ξ‖ ≤ r) :
    (S.card : ℝ) * s ^ 3 ≤ (4 * Real.pi / 3) * (2 * r + 2 * s) ^ 3 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hS
    let A := S.image (fun n => n - n₀)
    have hCard : A.card = S.card := by
      apply Finset.card_image_of_injective
      intro a b h
      simpa only [sub_add_cancel] using congrArg (fun n => n + n₀) h
    rw [← hCard]
    apply oneDate_latticeBall_card_bound A hs (by positivity)
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    change ‖grazingReciprocalSite s (m - n₀)‖ ≤ 2 * r
    rw [grazingReciprocalSite_sub, ← sub_sub_sub_cancel_right]
    exact (norm_sub_le _ _).trans (by linarith [cover m hm, cover n₀ hn₀])
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

/-- At lattice spacing `δ/d`, any selected slots in a ball of radius
`B K d` have count at most a fixed multiple of `(K d²)³`. Each site
may supply at most its two real phases. -/
theorem grazingReciprocalSlots_card {n : ℕ} (label : Fin n → (Fin 3 → ℤ) × Bool)
    (injective : Function.Injective label) (ξ : Space3) {δ B K d : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) (hK : 0 < K) (hd : 0 < d) (hScale : 1 ≤ K * d ^ 2)
    (cover : ∀ j, ‖grazingReciprocalSite (δ / d) (label j).1 - ξ‖ ≤ B * K * d) :
    (n : ℝ) ≤
      (Real.sqrt ((8 * Real.pi / 3) * (2 * B / δ + 2) ^ 3)) ^ 2 * (K * d ^ 2) ^ 3 := by
  classical
  let S := Finset.univ.image (fun j => (label j).1)
  let s := δ / d
  have hs : 0 < s := div_pos hδ hd
  have hCount : n ≤ S.card * 2 := by
    have h := Finset.card_le_card_of_injOn label
      (s := (Finset.univ : Finset (Fin n))) (t := S ×ˢ (Finset.univ : Finset Bool))
      (fun j _ => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
        Finset.mem_univ _⟩) injective.injOn
    simpa only [Finset.card_univ, Fintype.card_fin, Finset.card_product, Fintype.card_bool] using h
  have hCover : ∀ j ∈ S, ‖grazingReciprocalSite s j - ξ‖ ≤ B * K * d := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    exact cover a
  have hVol := grazingReciprocalSites_card S ξ hs (by positivity) hCover
  have hRatio : 2 * (B * K * d) + 2 * s = (2 * B / δ * (K * d ^ 2) + 2) * s := by
    dsimp only [s]
    field_simp
  rw [hRatio, mul_pow, ← mul_assoc] at hVol
  have hCard := le_of_mul_le_mul_right hVol (pow_pos hs 3)
  have hR : 2 * B / δ * (K * d ^ 2) + 2 ≤ (2 * B / δ + 2) * (K * d ^ 2) := by
    linarith
  have hReal : (n : ℝ) ≤ (S.card : ℝ) * 2 := by exact_mod_cast hCount
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (S.card : ℝ) * 2 := hReal
    _ ≤ ((4 * Real.pi / 3) * (2 * B / δ * (K * d ^ 2) + 2) ^ 3) * 2 :=
      mul_le_mul_of_nonneg_right hCard (by norm_num)
    _ ≤ ((4 * Real.pi / 3) * ((2 * B / δ + 2) * (K * d ^ 2)) ^ 3) * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hR 3) (by positivity)) (by norm_num)
    _ = _ := by rw [mul_pow]; ring

/-- Supply the infrared synthesis premise on a selected reciprocal
lattice with both real phases. The lattice count follows from the
carrier ball and the distinct site-phase labels. -/
theorem grazingTensorInfrared_of_reciprocalBank
    (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) {δ η B g : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hB : 0 ≤ B) (hg : 0 < g) :
    ∃ R ≥ 0, ∀ {c : Constants} {x : Realized c} {w : Field x}
      (E : BumpFrame w) (T : Fin E.n → TT) {L K d : ℝ},
      0 < L → 0 < K → 0 < d → d ≤ 1 → 1 ≤ K * d ^ 2 →
      (∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)) →
      (∀ a, g * grazingSlotNorm a ≤ normAmp (rawTensorFourier T a)) →
      ∀ (correct : (Fin E.n → ℝ) →ₗ[ℝ] (Fin E.n → ℝ)),
      (∀ a, grazingTensorSlice E a = ∑ j, correct a j • ((T j, 0) : Slice)) →
      ∀ (label : Fin E.n → (Fin 3 → ℤ) × Bool), Function.Injective label →
      let ξ := fun j => grazingReciprocalSite (δ / d) (label j).1
      ∀ (κ z : Space3) (ePlus eMinus : Fin E.n → Axis → Axis → 𝓢(Space3, ℂ)),
      (∀ j, ‖ξ j - κ‖ ≤ B * K * d) →
      (∀ j, 2 * η * K ≤ ‖ξ j‖) →
      (∀ j a b i, schwartzSeminormFamily ℝ Space3 ℂ i (ePlus j a b) ≤ S i / d) →
      (∀ j a b i, schwartzSeminormFamily ℝ Space3 ℂ i (eMinus j a b) ≤ S i / d) →
      (∀ j a b (y : Space3), ((T j).val a b (z + d • y) : ℂ) =
        ((d * Real.sqrt d)⁻¹ : ℝ) *
          (grazingCarrierPhase (ξ j) (d • y) * ePlus j a b y +
            grazingCarrierPhase (-ξ j) (d • y) * eMinus j a b y)) →
      GrazingTensorInfrared E K R := by
  let C := Real.sqrt ((8 * Real.pi / 3) * (2 * B / δ + 2) ^ 3)
  obtain ⟨R, hR, bound⟩ :=
    grazingTensorInfrared_of_modulatedBank S hS hη (C := C) (Real.sqrt_nonneg _) hg 0
  refine ⟨R, hR, ?_⟩
  intro c x w E T L K d hL hK hd hd₁ hScale axes lower correct installation
    label injective ξ κ z ePlus eMinus cover carrier plus minus profile
  have hKd : 1 ≤ K * d :=
    hScale.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_of_le_one_right hd.le hd₁]) hK.le)
  exact bound E T hL hK hd hd₁ hKd axes
    (grazingReciprocalSlots_card label injective κ hδ hB hK hd hScale cover)
    lower correct installation z ξ ePlus eMinus carrier plus minus profile

end QG.Scalar.Laboratory.NativePilotAdmission
