import QG.Scalar.Fields.Returns.Sharp.SharpReturnShearAnnulus
import QG.Scalar.Fields.Returns.Sharp.SharpReturnSupportedSymbol

/-! The diagonal of a symmetric trilinear form identifies the actual
cutoff contraction, independently of its kernel presentation. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson WhiteSymbol

private theorem trilinear_eq_of_diagonal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : RealTrilinear E)
    (hAB : ∀ u, A u u u = B u u u)
    (hA₁ : ∀ u v w, A u v w = A v u w) (hA₂ : ∀ u v w, A u v w = A u w v)
    (hB₁ : ∀ u v w, B u v w = B v u w) (hB₂ : ∀ u v w, B u v w = B u w v) : A = B := by
  have even (D : RealTrilinear E) (h₁ : ∀ u v w, D u v w = D v u w)
      (h₂ : ∀ u v w, D u v w = D u w v) (u v : E) :
      D (u+v) (u+v) (u+v) + D (u-v) (u-v) (u-v) - 2 * D u u u = 6 * D u v v := by
    simp only [map_add, map_sub, add_apply, sub_apply]
    simp only [h₂ v v u, h₁ v u v]
    ring
  have hdiag (u v : E) : A u v v = B u v v := by
    have hh := even A hA₁ hA₂ u v
    simp only [hAB] at hh
    linarith only [hh, even B hB₁ hB₂ u v]
  ext u v w
  have h := hdiag u (v+w)
  simp only [map_add, add_apply, hA₂ u w v, hB₂ u w v] at h
  linarith only [h, hdiag u v, hdiag u w]

set_option maxHeartbeats 1400000 in
private theorem shear_with_weight_support (c : Constants) :
    ∃ C : ℝ, 0 < C ∧ ∀ cut, ∃ a : Shear c, a.cut = cut ∧ a.C = C ∧
      (∀ k s, cut.weight k = 0 → a.K k s = 0) := by
  obtain ⟨C, hc, h⟩ := sharpReturn_supported_white_symbol c
  refine ⟨C, hc, fun cut => ?_⟩
  obtain ⟨K, hk, hp, hb, hz, hi⟩ := h cut
  obtain ⟨A, hA, h₁, h₂, hs⟩ :=
    spin_form hk hp ((shellMajorant_mem cut.first).const_mul C) hb
  have heq : (Fintype.card (Spins 3) : ℝ)^2 * (∫ k, (C * shellMajorant cut.first k)^2) =
      contractionCost C / 2 ^ cut.first := by
    simp only [mul_pow, integral_const_mul, shellMajorant_sq cut.first, contractionCost]
    ring
  refine ⟨⟨cut, C, hc, K, hk, hb, A, hA, h₁, h₂, ?_, fun f hf => (hi f hf).1, ?_⟩,
    rfl, rfl, hz⟩
  · intro b u
    rw [← heq]
    exact hs b u
  intro u
  rw [primitive, (hi _ (frameRep_real u).1).2]
  exact (hA u u u).symm

set_option maxHeartbeats 1000000 in
private theorem shear_contraction_support {c : Constants} (A : Shear c)
    {P Q : Set Space3}
    (hband : ∀ k : Shell 3, A.cut.weight k ≠ 0 → k 0 ∈ P → k 1 ∈ Q)
    (d u v : realFrameSpace)
    (hdV : ∀ᵐ k ∂volume, k ∉ P → frameRep d k = 0)
    (huV : ∀ᵐ k ∂volume, k ∈ Q → frameRep u k = 0) : A.A d u v = 0 := by
  obtain ⟨C, _, hex⟩ := shear_with_weight_support c
  obtain ⟨B, hcut, _, hK⟩ := hex A.cut
  have hab : A.A = B.A := trilinear_eq_of_diagonal A.A B.A
    (fun u => (A.diagonal u).symm.trans (hcut ▸ B.diagonal u))
    A.swap₁ A.swap₂ B.swap₁ B.swap₂
  let K := B.K
  rw [hab, B.eval]
  change (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => K k a) (frameRep d) (frameRep u) (frameRep v) p).re = 0
  have hz (a : Spins 3) : ∫ p, spinTriple (a 0) (a 1) (a 2)
      (fun k => K k a) (frameRep d) (frameRep u) (frameRep v) p = 0 := by
    rw [← integral_zero (α := Space3 × Space3) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hdV,
      (plane_leg_quasiMeasurePreserving 1).ae huV] with p hp hq
    let k := planeTriple p
    change K k a * frameRep d (k 0) (a 0) * frameRep u (k 1) (a 1) *
      frameRep v (k 2) (a 2) = 0
    by_cases hw : A.cut.weight k = 0
    · have hz : K k a = 0 := hK k a hw
      rw [hz, zero_mul, zero_mul, zero_mul]
    by_cases hk : k 0 ∈ P
    · have h0 : frameRep u (k 1) (a 1) = 0 := congrFun (hq (hband k hw hk)) (a 1)
      rw [h0, mul_zero, zero_mul]
    · have h0 : frameRep d (k 0) (a 0) = 0 := congrFun (hp hk) (a 0)
      rw [h0, mul_zero, zero_mul, zero_mul]
  simp [hz]

set_option maxHeartbeats 1000000 in
/-- A uniform annulus contains the two free legs of the actual contracted
shear. The contracted direction may vary as long as it has the same
positive lower frequency. -/
theorem sharpReturn_shear_annulus {c : Constants} (A : Shear c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ d u v : realFrameSpace,
      (∀ᵐ k ∂volume, ‖k‖ < δ → frameRep d k = 0) →
      (∀ᵐ k ∂volume, ε ≤ ‖k‖ ∧ ‖k‖ ≤ 2 / (2 : ℝ)^A.cut.first → frameRep u k = 0) →
      A.A d u v = 0 := by
  obtain ⟨ε, hε, hband⟩ := sharpReturn_shearCut_annulus A.cut hδ
  refine ⟨ε,hε,fun d u v hd hu => ?_⟩
  exact shear_contraction_support A
    (P := {k | δ ≤ ‖k‖}) (Q := {k | ε ≤ ‖k‖ ∧ ‖k‖ ≤ 2/(2:ℝ)^A.cut.first})
    (fun k hw hk => hband k 0 hk hw 1) d u v
      (hd.mono fun _ ha hn => ha (lt_of_not_ge hn)) hu

/-- A sufficiently soft contracted leg confines both remaining legs
below a prescribed upper radius, while the positive lower radius of
the contracted leg keeps the two remaining legs away from zero. -/
theorem sharpReturn_shear_soft_annulus {c : Constants} (A : Shear c)
    {η : ℝ} (hη : 0 < η) :
    ∃ e > (0:ℝ), ∀ {δ : ℝ}, 0 < δ →
      ∃ ε > (0:ℝ), ∀ d u v : realFrameSpace,
        (∀ᵐ k ∂volume, k ∉ {k : Space3 | δ ≤ ‖k‖ ∧ ‖k‖ < e} → frameRep d k = 0) →
        (∀ᵐ k ∂volume, ε ≤ ‖k‖ ∧ ‖k‖ ≤ η → frameRep u k = 0) → A.A d u v = 0 := by
  obtain ⟨e,he,hupper⟩ := sharpReturn_shearCut_annulus A.cut hη
  refine ⟨min e η,lt_min he hη,fun {δ} hδ => ?_⟩
  obtain ⟨ε,hε,hlower⟩ := sharpReturn_shearCut_annulus A.cut hδ
  refine ⟨min ε η,lt_min hε hη,fun d u v hd hu => ?_⟩
  apply shear_contraction_support A
    (P := {k : Space3 | δ ≤ ‖k‖ ∧ ‖k‖ < min e η})
    (Q := {k : Space3 | min ε η ≤ ‖k‖ ∧ ‖k‖ ≤ η}) _ d u v hd hu
  intro k hw hk
  have hs : ‖k 1‖ < η := by
    by_contra! hg
    exact (hk.2.trans_le (min_le_left _ _)).not_ge (hupper k 1 hg hw 0).1
  exact ⟨(min_le_left _ _).trans (hlower k 0 hk.1 hw 1).1,hs.le⟩

end QG.Scalar.Fields
