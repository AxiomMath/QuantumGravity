import QG.Scalar.Measurements.Area.Synthesis.SlotWickIdentity
import QG.Scalar.Measurements.Area.LowBlock.PairSquare

/-! Exterior Wick cylinder approximants in one fixed white basis. -/

noncomputable section

open Filter MeasureTheory Finset Set QG.ScalarModel QG.Boson QG.Boson.Gaussian QG.Recognition
open QG.Scalar.Measurements.Area.LowBlock
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

set_option maxHeartbeats 1200000

private def wickPrefixProjection (b : WhiteBasis) (n : ℕ) : realFrameSpace →L[ℝ] realFrameSpace :=
  ∑ i : Fin n, (innerSL ℝ (b i.val)).smulRight (b i.val)

private theorem clm_sum_apply {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] (f : ι → E →L[ℝ] F) (x : E) :
    (∑ i, f i) x = ∑ i, f i x :=
  _root_.sum_apply _ _ _

private theorem bilinear_sum_smul {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (B : E →L[ℝ] E →L[ℝ] ℝ) (e : ι → E) (a c : ι → ℝ) :
    B (∑ i, a i • e i) (∑ j, c j • e j) = ∑ i, ∑ j, B (e i) (e j) * (a i * c j) := by
  rw [map_sum B, clm_sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_apply, map_sum, Finset.smul_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul]; simp only [smul_eq_mul]; ring

private theorem wickPrefixProjection_apply (b : WhiteBasis) (n : ℕ) (x : realFrameSpace) :
    wickPrefixProjection b n x = project b n x := by
  exact clm_sum_apply (fun i : Fin n => (innerSL ℝ (b i.val)).smulRight (b i.val)) x

private theorem wickPrefixProjection_basis (b : WhiteBasis) (n j : ℕ) :
    wickPrefixProjection b n (b j) = if j < n then b j else 0 := by
  classical
  rw [wickPrefixProjection_apply, project, QG.Boson.assemble]
  have h (i : Fin n) : readout b n (b j) i = if i.val = j then 1 else 0 := by
    simp only [readout, orthonormal_iff_ite.mp b.orthonormal]
  simp only [h, ite_smul, one_smul, zero_smul]
  by_cases hj : j < n
  · rw [ite_eq_left hj, sum_eq_single ⟨j,hj⟩]
    · simp
    · intro i _ hi
      have hn : i.val ≠ j := fun hh => hi (Fin.ext hh)
      simp only [hn, ↓reduceIte]
    · exact fun hi => (hi (mem_univ _)).elim
  · rw [ite_eq_right hj]
    exact sum_eq_zero fun i _ => by
      have hn : i.val ≠ j := fun hh => hj (hh ▸ i.isLt)
      simp only [hn, ↓reduceIte]

private def squareRadius (D : WhiteBilinear) (b : WhiteBasis) : ℝ :=
  Real.sqrt (∑' p : ℕ × ℕ, D (b p.1) (b p.2)^2)

private theorem squareBound_of_summable (D : WhiteBilinear) (b : WhiteBasis)
    (hD : Summable (fun p : ℕ × ℕ => D (b p.1) (b p.2)^2)) :
    SquareBound b D (squareRadius D b) :=
  ⟨Real.sqrt_nonneg _, hD, (Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)).ge⟩

private def bilinearSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B C : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  B - C

@[simp] private theorem bilinearSub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B C : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) :
    bilinearSub B C x y = B x y - C x y := by
  simp only [bilinearSub, sub_apply]

private theorem bilinearComp_apply_real (B : WhiteBilinear) (P Q : realFrameSpace →L[ℝ] realFrameSpace)
    (x y : realFrameSpace) : B.bilinearComp P Q x y = B (P x) (Q y) := rfl

private def projectionTail (b : WhiteBasis) (Q : WickForm) (n : ℕ) : WhiteBilinear :=
  bilinearSub Q.B (Q.B.bilinearComp (wickPrefixProjection b n) (wickPrefixProjection b n))

private theorem projectionTail_entry (b : WhiteBasis) (Q : WickForm) (n : ℕ)
    (p : ℕ × ℕ) :
    projectionTail b Q n (b p.1) (b p.2) =
      if p.1 < n ∧ p.2 < n then 0 else Q.matrix b p.1 p.2 := by
  rw [projectionTail, bilinearSub_apply, bilinearComp_apply_real,
    wickPrefixProjection_basis, wickPrefixProjection_basis]
  by_cases h₁ : p.1 < n <;> by_cases h₂ : p.2 < n <;> simp [h₁, h₂, WickForm.matrix]

private theorem projectionTail_square_tendsto (b : WhiteBasis) (Q : WickForm) :
    Tendsto (fun n => squareRadius (projectionTail b Q n) b) atTop (𝓝 0) := by
  let f (p : ℕ × ℕ) := Q.matrix b p.1 p.2 ^ 2
  let cut (n : ℕ) : Finset (ℕ × ℕ) := (Finset.Iio n) ×ˢ (Finset.Iio n)
  have hCut : Tendsto cut atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (s.sup (fun p => max p.1 p.2) + 1)] with n hn p hp
    have hh := (Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_Iio.mpr (by omega), Finset.mem_Iio.mpr (by omega)⟩
  have hSum : Tendsto (fun n => ∑ p ∈ cut n, f p) atTop (𝓝 (∑' p, f p)) :=
    (Q.hs b).hasSum.comp hCut
  have hTail (n : ℕ) :
      (∑' p : ℕ × ℕ, projectionTail b Q n (b p.1) (b p.2)^2) =
        (∑' p, f p) - ∑ p ∈ cut n, f p := by
    have hIndicator (p : ℕ × ℕ) :
        projectionTail b Q n (b p.1) (b p.2)^2 = f p - (cut n : Set (ℕ × ℕ)).indicator f p := by
      by_cases hp : p ∈ cut n
      · have ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
        rw [projectionTail_entry, ite_eq_left ⟨Finset.mem_Iio.mp h₁, Finset.mem_Iio.mp h₂⟩,
          Set.indicator_of_mem hp, sub_self]
        norm_num
      · have h' : ¬ (p.1 < n ∧ p.2 < n) := fun h => hp
          (Finset.mem_product.mpr ⟨Finset.mem_Iio.mpr h.1, Finset.mem_Iio.mpr h.2⟩)
        rw [projectionTail_entry, ite_eq_right h', Set.indicator_of_notMem hp, sub_zero]
    simp_rw [hIndicator]
    have hFin : Summable ((cut n : Set (ℕ × ℕ)).indicator f) :=
      summable_of_ne_finset_zero (s := cut n) fun p hp => Set.indicator_of_notMem hp f
    rw [Summable.tsum_sub (show Summable f from Q.hs b) hFin, ← sum_eq_tsum_indicator]
  have h := (tendsto_const_nhds.sub hSum :
    Tendsto (fun n => (∑' p, f p) - ∑ p ∈ cut n, f p) atTop (𝓝 ((∑' p, f p) - ∑' p, f p)))
  rw [sub_self] at h
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  exact hs.congr (fun n => by rw [squareRadius, hTail])

private def exteriorPrefixForm (X : Submodule ℝ realFrameSpace) [X.HasOrthogonalProjection]
    (b : WhiteBasis) (Q : WickForm) (n : ℕ) : WickForm where
  B := Q.B.bilinearComp ((wickPrefixProjection b n).comp X.starProjection)
    ((wickPrefixProjection b n).comp X.starProjection)
  L := 0
  r := 0
  symm x y := Q.symm (((wickPrefixProjection b n).comp X.starProjection) x)
    (((wickPrefixProjection b n).comp X.starProjection) y)
  hs a := (squareBound_of_summable Q.B a (Q.hs a)).comp
    (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _) |>.summable

private theorem exterior_kernel_projection (X : Submodule ℝ realFrameSpace) [X.HasOrthogonalProjection]
    (Q : WickForm) (hX : ∀ v ∈ Xᗮ, ∀ w, Q.B v w = 0) (v w : realFrameSpace) :
    Q.B v w = Q.B (X.starProjection v) (X.starProjection w) := by
  have h₁ := hX (v - X.starProjection v) (X.sub_starProjection_mem_orthogonal v) w
  have h₂ := hX (w - X.starProjection w) (X.sub_starProjection_mem_orthogonal w) (X.starProjection v)
  simp only [map_sub, sub_apply] at h₁ h₂
  rw [Q.symm w (X.starProjection v), Q.symm (X.starProjection w) (X.starProjection v)] at h₂
  exact (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂)

private def wickDifferenceForm (P Q : WickForm) : WickForm where
  B := bilinearSub P.B Q.B
  L := 0
  r := 0
  symm x y := by simp only [bilinearSub_apply, P.symm x y, Q.symm x y]
  hs b := ((squareBound_of_summable P.B b (P.hs b)).sub
    (squareBound_of_summable Q.B b (Q.hs b))).summable

private theorem wickDifference_random (b : WhiteBasis) (P Q : WickForm) :
    (wickDifferenceForm P Q).quadraticPart.random b =
      P.quadraticPart.random b - Q.quadraticPart.random b := by
  let forms : Bool ⊕ Unit → WickForm :=
    Sum.elim (fun t => if t then Q else P) fun _ => wickDifferenceForm P Q
  let coef : Bool ⊕ Unit → ℝ :=
    Sum.elim (fun t => if t then -1 else 1) fun _ => -1
  have hB (x y : realFrameSpace) : (∑ j, coef j * (forms j).B x y) =
      ∑ i : Fin 0, (0 : ℝ) * ((⟪(0 : realFrameSpace),x⟫_ℝ * ⟪(0 : realFrameSpace),y⟫_ℝ +
        ⟪(0 : realFrameSpace),x⟫_ℝ * ⟪(0 : realFrameSpace),y⟫_ℝ) / 2) := by
    simp [Fintype.sum_sum_type, coef, forms, wickDifferenceForm]
  refine Lp.ext ?_
  filter_upwards [slot_Wick_kernel_ae b forms coef (fun _ : Fin 0 => 0) (fun _ => 0) (fun _ => 0) hB,
    Lp.coeFn_sub (P.quadraticPart.random b) (Q.quadraticPart.random b)] with y h hSub
  simp [Fintype.sum_sum_type, coef, forms] at h
  rw [hSub, Pi.sub_apply]
  linarith only [h]

private theorem exteriorPrefix_tendsto (X : Submodule ℝ realFrameSpace) [X.HasOrthogonalProjection]
    (b : WhiteBasis) (Q : WickForm) (hX : ∀ v ∈ Xᗮ, ∀ w, Q.B v w = 0) :
    Tendsto (fun n => (exteriorPrefixForm X b Q n).quadraticPart.random b) atTop
      (𝓝 (Q.quadraticPart.random b)) := by
  have hBound (n : ℕ) : SquareBound b (wickDifferenceForm Q (exteriorPrefixForm X b Q n)).B
      (squareRadius (projectionTail b Q n) b) := by
    have hS : Summable (fun p : ℕ × ℕ => projectionTail b Q n (b p.1) (b p.2)^2) :=
      (Q.hs b).of_nonneg_of_le (fun _ => sq_nonneg _) fun p => by
      rw [projectionTail_entry]
      by_cases h : p.1 < n ∧ p.2 < n <;> simp [h, WickForm.matrix, sq_nonneg]
    have h := (squareBound_of_summable _ b hS).comp X.starProjection_norm_le X.starProjection_norm_le
    simp only [one_mul] at h
    exact h.congr fun v w => by
      have hProj := exterior_kernel_projection X Q hX v w
      change (projectionTail b Q n).bilinearComp X.starProjection X.starProjection v w =
        bilinearSub Q.B (Q.B.bilinearComp ((wickPrefixProjection b n).comp X.starProjection)
          ((wickPrefixProjection b n).comp X.starProjection)) v w
      simp only [bilinearComp_apply_real, projectionTail, bilinearSub_apply]
      exact congrArg (fun z => z - _) hProj.symm
  have hDist (n : ℕ) : dist ((exteriorPrefixForm X b Q n).quadraticPart.random b) (Q.quadraticPart.random b) ≤
      2 * squareRadius (projectionTail b Q n) b := by
    let D := wickDifferenceForm Q (exteriorPrefixForm X b Q n)
    rw [dist_eq_norm, norm_sub_rev, ← wickDifference_random]
    have hEq : ‖D.quadraticPart.random b‖^2 = 2 * ∑' p : ℕ × ℕ, D.B (b p.1) (b p.2)^2 := by
      simpa [WickForm.matrix, WickForm.linear, WickForm.quadraticPart] using
        (D.quadraticPart.random_limit b).2
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
    rw [hEq]
    have hCost := (hBound n).cost
    change (∑' p : ℕ × ℕ, D.B (b p.1) (b p.2)^2) ≤ _ at hCost
    change 2 * (∑' p : ℕ × ℕ, D.B (b p.1) (b p.2)^2) ≤ (2*squareRadius (projectionTail b Q n) b)^2
    nlinarith only [hCost, sq_nonneg (squareRadius (projectionTail b Q n) b)]
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) hDist (by
    simpa only [mul_zero] using (projectionTail_square_tendsto b Q).const_mul 2)

/-- A centred Wick quadratic whose kernel annihilates the white
orthogonal complement is the limit of measurable exterior cylinders.
The finite projected coordinates are all drawn from the included
closed subspace, while convergence uses the original fixed basis. -/
theorem slot_exterior_wick_approx (X : Submodule ℝ realFrameSpace) [X.HasOrthogonalProjection]
    (b : WhiteBasis) (Q : WickForm) (hX : ∀ v ∈ Xᗮ, ∀ w, Q.B v w = 0) :
    ∃ g : ℕ → Lp ℝ 2 Gaussian.law, ∃ φ : ℕ → (X → ℝ) → ℝ,
      Tendsto g atTop (𝓝 (Q.quadraticPart.random b)) ∧
      (∀ n, Measurable (φ n)) ∧
      ∀ n, ∀ᵐ y ∂Gaussian.law, g n y = φ n (whiteVariables b (fun t : X => t.val) y) := by
  classical
  let e (i : ℕ) := X.orthogonalProjectionOnto (b i)
  let φ (n : ℕ) (a : X → ℝ) := ∑ i : Fin n, ∑ j : Fin n,
    Q.matrix b i.val j.val * (a (e i.val) * a (e j.val) - ⟪(e i.val : realFrameSpace),e j.val⟫_ℝ)
  refine ⟨fun n => (exteriorPrefixForm X b Q n).quadraticPart.random b, φ,
    exteriorPrefix_tendsto X b Q hX, ?_, ?_⟩
  · intro n
    unfold φ
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.mul (((measurable_pi_apply (e i.val)).mul
      (measurable_pi_apply (e j.val))).sub measurable_const)
  · intro n
    let P := exteriorPrefixForm X b Q n
    have hProj (v : realFrameSpace) :
        wickPrefixProjection b n (X.starProjection v) = ∑ i : Fin n, ⟪(e i.val : realFrameSpace),v⟫_ℝ • b i.val := by
      rw [wickPrefixProjection_apply, project, QG.Boson.assemble]
      change (∑ i : Fin n, ⟪b i.val, X.starProjection v⟫_ℝ • b i.val) =
        ∑ i : Fin n, ⟪X.starProjection (b i.val), v⟫_ℝ • b i.val
      exact sum_congr rfl fun i _ => by rw [X.inner_starProjection_left_eq_right]
    have hMatrix (v w : realFrameSpace) : P.B v w =
        ∑ i : Fin n, ∑ j : Fin n, Q.matrix b i.val j.val *
          (⟪(e i.val : realFrameSpace),v⟫_ℝ * ⟪(e j.val : realFrameSpace),w⟫_ℝ) := by
      change Q.B (wickPrefixProjection b n (X.starProjection v))
        (wickPrefixProjection b n (X.starProjection w)) = _
      rw [hProj, hProj]
      exact bilinear_sum_smul Q.B (fun i : Fin n => b i.val)
        (fun i => ⟪(e i.val : realFrameSpace),v⟫_ℝ) (fun i => ⟪(e i.val : realFrameSpace),w⟫_ℝ)
    have hB (v w : realFrameSpace) : (∑ _ : Unit, (1 : ℝ) * P.B v w) =
      ∑ t : Fin n × Fin n, Q.matrix b t.1.val t.2.val *
        ((⟪(e t.1.val : realFrameSpace),v⟫_ℝ * ⟪(e t.2.val : realFrameSpace),w⟫_ℝ +
          ⟪(e t.2.val : realFrameSpace),v⟫_ℝ * ⟪(e t.1.val : realFrameSpace),w⟫_ℝ) / 2) := by
      simp only [Fintype.sum_unique, one_mul, Fintype.sum_prod_type]
      rw [hMatrix]
      simp only [add_div, mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
      have hS : (∑ i : Fin n, ∑ j : Fin n, Q.matrix b i.val j.val *
          (⟪(e j.val : realFrameSpace),v⟫_ℝ * ⟪(e i.val : realFrameSpace),w⟫_ℝ)) =
          ∑ i : Fin n, ∑ j : Fin n, Q.matrix b i.val j.val *
          (⟪(e i.val : realFrameSpace),v⟫_ℝ * ⟪(e j.val : realFrameSpace),w⟫_ℝ) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          rw [WickForm.matrix, Q.symm, ← WickForm.matrix]
      rw [hS]
      ring
    filter_upwards [slot_Wick_kernel_ae b (fun _ : Unit => P) (fun _ => 1)
      (fun t : Fin n × Fin n => (e t.1.val : realFrameSpace)) (fun t => (e t.2.val : realFrameSpace))
      (fun t => Q.matrix b t.1.val t.2.val) hB] with y hy
    simpa only [Fintype.sum_unique, one_mul, Fintype.sum_prod_type, φ, whiteVariables] using hy

end QG.Scalar.Measurements.Area.Synthesis
