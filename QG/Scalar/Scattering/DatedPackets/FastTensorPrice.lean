import QG.Scalar.Scattering.DatedPackets.FastTensorContract

/-! Pointwise gap bounds for the contracted tensor splitting row. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests Fields
open scoped Matrix.Norms.Elementwise

open private tensorSplitMomenta tensorSplitSigns signedMomentumJet tensorSplitJet
  tensorSplitNormalization tensorSplitRadialFactor tensorSplitRadialFactor_le tensorSplit_sum
  signedMomentumJet_norm tensorSplitSigns_norm from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private tensorScreen_coord_bound from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen
open private tensorSpan tensorEntries_tensorSpan from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairCurvatureRotation
open private screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private legJet from QG.Boson.Symbol.PlaneJet

/-- The cancellation estimate for the normalized, screened tensor jet. -/
def FastTensorJetPrice : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Space3 × Space3),
    z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 → ∀ (a b : Component) (w : Fibre),
    Screen (z.1 + z.2) w → (∀ i j, ‖w (tt i j)‖ ≤ 2) →
    let k := tensorSplitMomenta z
    let K := momentumRadius k
    let J := fun j => normalizedLeg K (k j) (![screenCoordinate a z.1, screenCoordinate b z.2, w] j)
    ‖tensorSplitJet (fun j => signedMomentumJet (tensorSplitSigns j) (J j)) +
      (rareSplitGap z / K : ℝ) * tensorSplitJet J‖ ≤
      C * (rareSplitGap z / rareReturn_splitLeastLeg z)

private theorem tensorLeg_le {k : Shell 3} (hk : 0 < momentumRadius k) (j : Fin 3)
    (w : Fibre) (hw : ∀ i l, ‖w (tt i l)‖ ≤ 2) :
    ‖normalizedLeg (momentumRadius k) (k j) w‖ ≤ 2 := by
  have hleg : normalizedLeg (momentumRadius k) (k j) (tensorSpan w) =
      normalizedLeg (momentumRadius k) (k j) w := by
    simp only [normalizedLeg_apply, legJet, tensorEntries_tensorSpan]
  rw [← hleg]
  refine (norm_normalizedLeg_le hk j _).trans ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_)
  intro a
  rcases a with ⟨i, l⟩ | ⟨⟩
  · have hi := congrArg (fun M : MetricMatrix => M i l) (tensorEntries_tensorSpan w)
    change tensorSpan w (tt i l) = w (tt i l) at hi
    change ‖tensorSpan w (tt i l)‖ ≤ 2
    rw [hi]
    exact hw i l
  · simp [tensorSpan, symbolUnit, tt]

private theorem tensorJet_uniform_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : Space3 × Space3) (a b : Component) (w : Fibre),
      0 < momentumRadius (tensorSplitMomenta z) → (∀ i j, ‖w (tt i j)‖ ≤ 2) →
      let k := tensorSplitMomenta z
      let K := momentumRadius k
      let J := fun j => normalizedLeg K (k j) (![screenCoordinate a z.1, screenCoordinate b z.2, w] j)
      ‖tensorSplitJet (fun j => signedMomentumJet (tensorSplitSigns j) (J j)) +
        (rareSplitGap z / K : ℝ) * tensorSplitJet J‖ ≤ B := by
  obtain ⟨D, hD, hjet⟩ := tensorSplitJet.bound
  refine ⟨16 * D, by positivity, ?_⟩
  intro z a b w hk hw k K J
  have hJ (j : Fin 3) : ‖J j‖ ≤ 2 := by
    apply tensorLeg_le hk
    intro i l
    fin_cases j
    · change ‖screenCoordinate a z.1 (tt i l)‖ ≤ 2
      rw [screenCoordinate_symmetric a (tt i l) z.1]
      exact tensorScreen_coord_bound i l a z.1
    · change ‖screenCoordinate b z.2 (tt i l)‖ ≤ 2
      rw [screenCoordinate_symmetric b (tt i l) z.2]
      exact tensorScreen_coord_bound i l b z.2
    · exact hw i l
  have hbound (F : Fin 3 → CubicJet) (hF : ∀ j, ‖F j‖ ≤ 2) :
      ‖tensorSplitJet F‖ ≤ 8 * D := by
    calc
      _ ≤ D * ∏ j, ‖F j‖ := hjet F
      _ ≤ D * ∏ _ : Fin 3, (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => norm_nonneg (F j))
          (fun j _ => hF j)) hD.le
      _ = _ := by rw [Fin.prod_univ_three]; ring
  have hδ : 0 ≤ rareSplitGap z := sub_nonneg.mpr (norm_add_le _ _)
  have hδK : rareSplitGap z ≤ K := by
    change rareSplitGap z ≤ momentumRadius k
    rw [tensorSplit_sum]
    change ‖z.1‖ + ‖z.2‖ - ‖z.1 + z.2‖ ≤ ‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖
    linarith only [norm_nonneg (z.1 + z.2)]
  have hratio : ‖((rareSplitGap z / K : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hδ hk.le)]
    exact (div_le_one hk).mpr hδK
  have hsign (j : Fin 3) : ‖signedMomentumJet (tensorSplitSigns j) (J j)‖ ≤ 2 := by
    rw [signedMomentumJet_norm _ (tensorSplitSigns_norm j)]
    exact hJ j
  calc
    _ ≤ ‖tensorSplitJet (fun j => signedMomentumJet (tensorSplitSigns j) (J j))‖ +
        ‖((rareSplitGap z / K : ℝ) : ℂ) * tensorSplitJet J‖ := norm_add_le _ _
    _ ≤ 8 * D + 8 * D := add_le_add (hbound _ hsign) (by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hratio).trans (hbound J hJ))
    _ = _ := by ring

/-- The gap-cancelled tensor row has a global bound and a sharper bound
when the incident momentum is shorter than a quarter of the longest leg. -/
theorem fastTensor_price (c : Constants) (h : FastTensorJetPrice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Space3 × Space3),
      z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 → ∀ (a b : Component) (w : Fibre),
      Screen (z.1 + z.2) w → (∀ i j, ‖w (tt i j)‖ ≤ 2) →
      let u := rareReturn_splitLeastLeg z
      let v := rareReturn_splitGreatestLeg z
      let q := ‖z.1 + z.2‖
      let T := ‖(∑ ij : Axis × Axis,
        rareReturn_tensorTensorScreened c ij.1 ij.2 a b z * w (tt ij.1 ij.2)) / (rareSplitGap z : ℂ)‖
      T ≤ C * v / (u * Real.sqrt u) ∧ (q < v / 4 → T ≤ C / Real.sqrt q) := by
  obtain ⟨A, hA, hcancel⟩ := h
  obtain ⟨B, hB, huniform⟩ := tensorJet_uniform_bound
  let N := |tensorSplitNormalization c|
  let C := 18 * N * max A (2 * B)
  have hN : 0 ≤ N := abs_nonneg _
  have hC : 0 ≤ C := mul_nonneg (by positivity) (hA.trans (le_max_left _ _))
  have hCA : 18 * N * A ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hCB : 36 * N * B ≤ C := by
    calc
      _ = 18 * N * (2 * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro z hz hp hsum a b w hscreen hw u v q T
  let x := ‖z.1‖
  let y := ‖z.2‖
  let δ := rareSplitGap z
  let k := tensorSplitMomenta z
  let K := momentumRadius k
  let J := fun j => normalizedLeg K (k j) (![screenCoordinate a z.1, screenCoordinate b z.2, w] j)
  let E := tensorSplitJet (fun j => signedMomentumJet (tensorSplitSigns j) (J j)) +
    (δ / K : ℝ) * tensorSplitJet J
  have hx : 0 < x := norm_pos_iff.mpr hz
  have hy : 0 < y := norm_pos_iff.mpr hp
  have hq : 0 < q := norm_pos_iff.mpr hsum
  have hu : 0 < u := lt_min hx (lt_min hy hq)
  have hv : 0 < v := hx.trans_le (le_max_left _ _)
  have hK : 0 < K := by
    change 0 < momentumRadius k
    rw [tensorSplit_sum]
    exact add_pos (add_pos hx hy) hq
  have hδ : 0 ≤ δ := sub_nonneg.mpr (norm_add_le _ _)
  have hrad : 0 ≤ tensorSplitRadialFactor z := by
    unfold tensorSplitRadialFactor
    positivity
  have hrad_bound : tensorSplitRadialFactor z ≤ 18 * v / Real.sqrt u :=
    tensorSplitRadialFactor_le z hx hy hq
  have hT : T = N * tensorSplitRadialFactor z * ‖E‖ / δ := by
    dsimp only [T]
    rw [fastTensor_contract]
    change ‖((tensorSplitNormalization c * tensorSplitRadialFactor z : ℝ) : ℂ) * E / (δ : ℂ)‖ = _
    simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrad,
      abs_of_nonneg hδ, N]
  constructor
  · by_cases hδzero : δ = 0
    · rw [hT, hδzero, div_zero]
      positivity
    have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδzero)
    have hE : ‖E‖ ≤ A * (δ / u) := hcancel z hz hp hsum a b w hscreen hw
    calc
      T ≤ N * tensorSplitRadialFactor z * (A * (δ / u)) / δ := hT.trans_le (by gcongr)
      _ = N * tensorSplitRadialFactor z * A / u := by field_simp [hδpos.ne', hu.ne']
      _ ≤ N * (18 * v / Real.sqrt u) * A / u := by gcongr
      _ = (18 * N * A) * v / (u * Real.sqrt u) := by ring
      _ ≤ C * v / (u * Real.sqrt u) := by gcongr
  · intro hsmall
    have hqxy : q ≤ x + y := norm_add_le _ _
    have hyxq : y ≤ x + q := by
      simpa only [neg_add_cancel_left, norm_neg] using norm_add_le (-z.1) (z.1 + z.2)
    have hxyq : x ≤ y + q := by
      simpa only [add_neg_cancel_right, norm_neg, add_comm ‖z.1 + z.2‖] using
        norm_add_le (z.1 + z.2) (-z.2)
    have hvxy : v ≤ x + y := max_le (le_add_of_nonneg_right hy.le)
      (max_le (le_add_of_nonneg_left hx.le) hqxy)
    have hvxq : v ≤ x + q := max_le (le_add_of_nonneg_right hq.le)
      (max_le hyxq (le_add_of_nonneg_left hx.le))
    have hvyq : v ≤ y + q := max_le hxyq
      (max_le (le_add_of_nonneg_right hq.le) (le_add_of_nonneg_left hy.le))
    have hu_eq : u = q := by
      change min x (min y q) = q
      rw [min_eq_right (show q ≤ y by linarith only [hsmall, hvyq, hq.le]),
        min_eq_right (show q ≤ x by linarith only [hsmall, hvxq, hq.le])]
    have hgap : v / 2 ≤ δ := by
      change v / 2 ≤ x + y - q
      linarith only [hsmall, hvxy, hv.le]
    have hE : ‖E‖ ≤ B := huniform z a b w hK hw
    rw [hu_eq] at hrad_bound
    calc
      T ≤ N * (18 * v / Real.sqrt q) * B / (v / 2) := hT.trans_le (by gcongr)
      _ = (36 * N * B) / Real.sqrt q := by
        field_simp [hv.ne']
        ring
      _ ≤ C / Real.sqrt q := by gcongr

/-- The contracted physical Wick row obeys the same two bounds in energy units. -/
theorem fastTensor_physical_price (c : Constants) (h : FastTensorJetPrice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Space3 × Space3),
      z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 → ∀ (i j l m : Axis) (w : Fibre),
      Screen (z.1 + z.2) w → (∀ r s, ‖w (tt r s)‖ ≤ 2) →
      let u := rareReturn_splitLeastLeg z
      let v := rareReturn_splitGreatestLeg z
      let q := ‖z.1 + z.2‖
      let T := ‖(∑ rs : Axis × Axis,
        relativeEntry_wickShell_physicalVertex c (tt i j) (tt l m) (tt rs.1 rs.2)
          (wickVertexPlane z) * w (tt rs.1 rs.2)) / (rareSplitGap z : ℂ)‖
      T ≤ C * v / (u * Real.sqrt u) ∧ (q < v / 4 → T ≤ C / Real.sqrt q) := by
  obtain ⟨C, hC, hprice⟩ := fastTensor_price c h
  refine ⟨c.hbar * C, mul_nonneg c.quantum.le hC, ?_⟩
  intro z hz hp hsum i j l m w hscreen hw u v q T
  let V := ∑ rs : Axis × Axis,
    rareReturn_tensorTensorScreened c rs.1 rs.2 (tt i j) (tt l m) z * w (tt rs.1 rs.2)
  have hscale : (∑ rs : Axis × Axis,
      relativeEntry_wickShell_physicalVertex c (tt i j) (tt l m) (tt rs.1 rs.2)
        (wickVertexPlane z) * w (tt rs.1 rs.2)) = (c.hbar : ℂ) * V := by
    simp only [V, relativeEntry_wickShell_physicalTensor_plane, mul_assoc, Finset.mul_sum]
  have hT : T = c.hbar * ‖V / (rareSplitGap z : ℂ)‖ := by
    dsimp only [T]
    rw [hscale, mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg c.quantum.le]
  obtain ⟨hglobal, hsmall⟩ := hprice z hz hp hsum (tt i j) (tt l m) w hscreen hw
  change ‖V / (rareSplitGap z : ℂ)‖ ≤ C * v / (u * Real.sqrt u) at hglobal
  change q < v / 4 → ‖V / (rareSplitGap z : ℂ)‖ ≤ C / Real.sqrt q at hsmall
  rw [hT]
  constructor
  · calc
      _ ≤ c.hbar * (C * v / (u * Real.sqrt u)) := mul_le_mul_of_nonneg_left hglobal c.quantum.le
      _ = _ := by ring
  · intro hq
    calc
      _ ≤ c.hbar * (C / Real.sqrt q) := mul_le_mul_of_nonneg_left (hsmall hq) c.quantum.le
      _ = _ := by ring

end QG.Scalar.Scattering
