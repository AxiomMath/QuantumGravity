import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

/-! The scalar exterior Hilbert–Schmidt tail on the actual marked catch span. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical InnerProductSpace

namespace QG.Scalar.Binding.ReceiptFarScalarExterior

open ScalarModel ScalarModel.BH ScalarModel.BH.Body ScalarModel.Null Boson
open ReceiptWhiteProjection (whiteSpan)
open ReceiptWickModeCosts (quadrature quadrature_valid packet_shift_support_of_band)
open ReceiptWickExteriorSlice (maskedShear maskedShear_physical_square)
open ReceiptMemoryRead (unitPrice)
open private whiteVector frameRep_sum from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWhiteProjection
open private negative_whiteAxis from QG.Scalar.Geometry.Normalization.RecenterShear
open private physicalLength_pos from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFrame
open private scalar_shift from QG.Scalar.BlackHoles.Binding.Receipts.AxialWickParity

set_option maxHeartbeats 650000

variable {F : Barrier} {s : Span F} {R T a₀ a₁ : ℝ}

/-- The literal real and imaginary white axes at scalar addresses of the catch. -/
def scalarWhiteSpan (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) : Submodule ℝ realFrameSpace :=
  Submodule.span ℝ (Set.range
    (fun j : {j : Fin L.count × Bool // (s.tags (L.address j.1).1).type = .scalar} =>
      whiteVector L c H hR j))

theorem scalarWhiteSpan_le_whiteSpan (L : Catch s R T a₀ a₁) (c : Constants)
    (H : Harmonics) (hR : 0 < R) : scalarWhiteSpan L c H hR ≤ whiteSpan L c H hR := by
  unfold scalarWhiteSpan whiteSpan
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨j.val, rfl⟩

/-- On an entirely scalar catch the scalar span is the whole marked white span. -/
theorem scalarWhiteSpan_eq_whiteSpan (L : Catch s R T a₀ a₁) (c : Constants)
    (H : Harmonics) (hR : 0 < R)
    (hScalar : ∀ i, (s.tags (L.address i).1).type = .scalar) :
    scalarWhiteSpan L c H hR = whiteSpan L c H hR := by
  refine le_antisymm (scalarWhiteSpan_le_whiteSpan L c H hR) ?_
  unfold scalarWhiteSpan whiteSpan
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨j, hScalar j.1⟩, rfl⟩

private theorem scalar_quadrature (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (j : Fin L.count × Bool) (hj : (s.tags (L.address j.1).1).type = .scalar) :
    ScalarOnly (quadrature L c H j) := by
  apply ae_of_all
  intro k i l
  unfold quadrature
  split <;> simp [Catch.packet, dilate, mode, angularFiber, hj, tt]

private theorem whiteVector_rep_shift (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) :
    frameRep (whiteVector L c H hR j) =ᵐ[volume] -frameRep (shift (quadrature L c H j)) := by
  have hRep : frameRep (whiteVector L c H hR j) =ᵐ[volume] ReceiptWhiteProjection.axis L c H j :=
    realFrameOfAmp_rep _ (ReceiptWhiteProjection.axis_real L c H hR j)
  have hAxis : ReceiptWhiteProjection.axis L c H j = -shiftAmp (quadrature L c H j) := by
    simpa only [ReceiptWhiteProjection.axis, quadrature, neg_neg] using
      congrArg Neg.neg (negative_whiteAxis (quadrature L c H j))
  rw [hAxis] at hRep
  exact hRep.trans (shift_rep (quadrature_valid L c H hR j)).neg.symm

/-- A superposition of marked scalar quadratures stays scalar and inherits
any one closed crossing annulus containing their registered band edges. -/
theorem scalarWhiteSpan_supported (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) {δ M : ℝ}
    (hBand : ∀ i, (s.tags (L.address i).1).type = .scalar →
      δ ≤ (s.edges (L.address i).1).A ∧ (s.edges (L.address i).1).B ≤ M)
    {d : realFrameSpace} (hd : d ∈ scalarWhiteSpan L c H hR) :
    ScalarOnly (frameRep d) ∧
      (∀ᵐ k ∂volume, ¬(δ ≤ ‖length c R • k‖ ∧ ‖length c R • k‖ ≤ M) → frameRep d k = 0) := by
  let Index := {j : Fin L.count × Bool // (s.tags (L.address j.1).1).type = .scalar}
  let u (j : Index) := whiteVector L c H hR j
  have hL := physicalLength_pos c hR
  have hu (j : Index) : ∀ᵐ k ∂volume,
      (∀ i l, frameRep (u j) k (tt i l) = 0) ∧
      (¬(δ ≤ ‖length c R • k‖ ∧ ‖length c R • k‖ ≤ M) → frameRep (u j) k = 0) := by
    obtain ⟨hδ, hM⟩ := hBand j.val.1 j.property
    filter_upwards [whiteVector_rep_shift L c H hR j.val,
      scalar_shift (quadrature_valid L c H hR j.val) (scalar_quadrature L c H j.val j.property),
      packet_shift_support_of_band L c H hR j.val hδ hM] with k hRep hSc hSupp
    refine ⟨fun i l => by simp [u, hRep, hSc i l], ?_⟩
    intro hOut
    have hOut' : ¬(δ / length c R ≤ ‖k‖ ∧ ‖k‖ ≤ M / length c R) := by
      intro hk
      apply hOut
      rw [norm_smul, Real.norm_of_nonneg hL.le, mul_comm (length c R)]
      exact ⟨(div_le_iff₀ hL).mp hk.1, (le_div_iff₀ hL).mp hk.2⟩
    simp [u, hRep, hSupp hOut']
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hd
  let D : realFrameSpace := ∑ j : Index, a j • u j
  change D = d at ha
  rw [← ha]
  have hD : frameRep D =ᵐ[volume] ∑ j : Index, a j • frameRep (u j) :=
    frameRep_sum Finset.univ a u
  have hSum : ∀ᵐ k ∂volume,
      (∀ i l, frameRep D k (tt i l) = 0) ∧
      (¬(δ ≤ ‖length c R • k‖ ∧ ‖length c R • k‖ ≤ M) → frameRep D k = 0) := by
    filter_upwards [hD, eventually_all.mpr hu] with k hk hv
    rw [hk]
    refine ⟨fun i l => ?_, fun hOut => ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, fun j => (hv j).1 i l, smul_zero, Finset.sum_const_zero]
    · simp only [Finset.sum_apply, Pi.smul_apply, fun j => (hv j).2 hOut, smul_zero, Finset.sum_const_zero]
  exact ⟨hSum.mono fun _ hk => hk.1, hSum.mono fun _ hk => hk.2⟩

set_option maxHeartbeats 1800000 in
/-- The squared Hilbert–Schmidt tail on the actual scalar catches. The
constant depends on the enclosing crossing annulus and physical constants.
The estimate uses Lebesgue momentum and holds in every real white basis. -/
theorem scalarWhiteSpan_exterior_square {δ M : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Shear c) {R q : ℝ}, 1 ≤ q → 2 * M ≤ q → 2 / q ≤ δ →
      ∀ {O : Set Space3} (hO : MeasurableSet O) (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O)
        {F : Barrier} {s : Span F} {T a₀ a₁ : ℝ} (L : Catch s R T a₀ a₁)
        (H : Harmonics) (hR : 0 < R),
      (∀ i, (s.tags (L.address i).1).type = .scalar →
        δ ≤ (s.edges (L.address i).1).A ∧ (s.edges (L.address i).1).B ≤ M) →
      ∀ (d : scalarWhiteSpan L c H hR) (b : WhiteBasis),
      let K (ij : ℕ × ℕ) := maskedShear A hO hEven (length c R) q d (b ij.1) (b ij.2) ^ 2
      Summable K ∧ (∑' ij, K ij) ≤ C / (q * R^2) * ‖d‖^2 := by
  obtain ⟨C, hC, hBound⟩ := maskedShear_physical_square (M := M) hδ c
  refine ⟨C, hC, ?_⟩
  intro A R q hq hHi hLo O hO hEven F s T a₀ a₁ L H hR hBand d b
  obtain ⟨hScalar, hSupport⟩ := scalarWhiteSpan_supported L c H hR hBand d.property
  exact hBound A hR hq hHi hLo hO hEven d b hScalar hSupport

private theorem orthonormal_combination_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ι : Type*} [Fintype ι] (e : ι → X) (he : Orthonormal ℝ e) (a : ι → ℝ) :
    ‖∑ i, a i • e i‖^2 = ∑ i, a i ^ 2 := by
  calc
    _ = ⟪∑ i, a i • e i, ∑ i, a i • e i⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = _ := by simpa [pow_two] using he.inner_sum a a Finset.univ

/-- The slice bound converts to an ℓ² coefficient bound on every finite
orthonormal family in the marked span. This applies with the constant
`C / (q * R²)` supplied by `scalarWhiteSpan_exterior_square`. -/
theorem scalar_superposition_exterior_square {E : Submodule ℝ realFrameSpace}
    (Aout : RealTrilinear realFrameSpace) (b : WhiteBasis) {C : ℝ}
    (hSlice : ∀ d : E, Summable (fun p : ℕ × ℕ => Aout d (b p.1) (b p.2) ^ 2) ∧
      (∑' p : ℕ × ℕ, Aout d (b p.1) (b p.2) ^ 2) ≤ C * ‖d‖^2)
    {ι : Type*} [Fintype ι] (e : ι → realFrameSpace) (he : Orthonormal ℝ e)
    (hMem : ∀ i, e i ∈ E) (a : ι → ℝ) :
    let K (p : ℕ × ℕ) := (∑ i, a i * Aout (e i) (b p.1) (b p.2)) ^ 2
    Summable K ∧ (∑' p, K p) ≤ C * ∑ i, a i ^ 2 := by
  let z : realFrameSpace := ∑ i, a i • e i
  let d : E := ⟨z, E.sum_mem (fun i _ => E.smul_mem (a i) (hMem i))⟩
  have hNorm : ‖d‖ ^ 2 = ∑ i, a i ^ 2 := by
    change ‖z‖ ^ 2 = _
    exact orthonormal_combination_sq e he a
  have hEval (p : ℕ × ℕ) : Aout d (b p.1) (b p.2) =
      ∑ i, a i * Aout (e i) (b p.1) (b p.2) := by
    change Aout (∑ i, a i • e i) (b p.1) (b p.2) = _
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  obtain ⟨hSum, hMass⟩ := hSlice d
  exact ⟨by simpa only [hEval] using hSum, by simpa only [hEval, hNorm] using hMass⟩

/-- The slice inputs of `caught_exterior_covariance_of_occupation` on a catch
whose marked addresses are all scalar. The same estimate on a mixed catch
is available on `scalarWhiteSpan`. -/
theorem whiteSpan_exterior_inputs {δ M : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Shear c) {R q : ℝ}, 1 ≤ q → 2 * M ≤ q → 2 / q ≤ δ →
      ∀ {O : Set Space3} (hO : MeasurableSet O) (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O)
        {F : Barrier} {s : Span F} {T a₀ a₁ : ℝ} (L : Catch s R T a₀ a₁)
        (H : Harmonics) (hR : 0 < R) (b : WhiteBasis),
      (∀ i, (s.tags (L.address i).1).type = .scalar) →
      (∀ i, δ ≤ (s.edges (L.address i).1).A ∧ (s.edges (L.address i).1).B ≤ M) →
      let Aout := maskedShear A hO hEven (length c R) q
      (∀ x : whiteSpan L c H hR, Summable (fun p : ℕ × ℕ => Aout x (b p.1) (b p.2) ^ 2)) ∧
      (∀ x : whiteSpan L c H hR,
        (∑' p : ℕ × ℕ, Aout x (b p.1) (b p.2) ^ 2) ≤ C / (q * R^2) * ‖x‖^2) := by
  obtain ⟨C, hC, hSquare⟩ := scalarWhiteSpan_exterior_square (M := M) hδ c
  refine ⟨C, hC, ?_⟩
  intro A R q hq hHi hLo O hO hEven F s T a₀ a₁ L H hR b hScalar hBand
  have hCast (x : whiteSpan L c H hR) : (x : realFrameSpace) ∈ scalarWhiteSpan L c H hR := by
    rw [scalarWhiteSpan_eq_whiteSpan L c H hR hScalar]
    exact x.property
  have h (x : whiteSpan L c H hR) := hSquare A hq hHi hLo hO hEven L H hR
    (fun i _ => hBand i) ⟨x, hCast x⟩ b
  exact ⟨fun x => (h x).1, fun x => (h x).2⟩

/-- Scalar covariance columns from any catch meet the finite exterior Wick
bound with the actual occupation bill, including both retained contractions. -/
theorem scalarWhiteSpan_exterior_covariance_of_occupation {δ M : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Shear c) {R q : ℝ}, 1 ≤ q → 2 * M ≤ q → 2 / q ≤ δ →
      ∀ {O : Set Space3} (hO : MeasurableSet O) (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O)
        {F : Barrier} {s : Span F} {T a₀ a₁ : ℝ} (L : Catch s R T a₀ a₁)
        (H : Harmonics) (hR : 0 < R) (b : WhiteBasis),
      (∀ i, (s.tags (L.address i).1).type = .scalar →
        δ ≤ (s.edges (L.address i).1).A ∧ (s.edges (L.address i).1).B ≤ M) →
      ∀ {ι : Type*} [Fintype ι] (d : ι → scalarWhiteSpan L c H hR)
        (V U : realFrameSpace →L[ℝ] realFrameSpace), ‖V‖ ≤ 1 → ‖U‖ ≤ 1 →
      ∀ {δocc Cvac Cocc B : ℝ}, 0 < δocc → 0 ≤ Cocc →
      (∀ i, δocc ≤ (s.edges (L.address i).1).A) →
      ∀ (m : Fin L.count → ℝ), (∀ i, 0 ≤ m i) →
      (∑ a, ‖d a‖^2) ≤ Cvac * (L.count : ℝ) + Cocc * ∑ i, m i →
      (∑ i, unitPrice L c i * m i) ≤ B → ∀ n : ℕ,
      let Aout := maskedShear A hO hEven (length c R) q
      (∑ a, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, Aout (d a) (V (b j)) (U (b k)) ^ 2) ≤
        C / (q * R^2) * (Cvac * (L.count : ℝ) + Cocc * (R * B / (c.mass * δocc))) := by
  obtain ⟨C, hC, hBound⟩ := ReceiptWickExteriorSlice.maskedShear_covariance_of_occupation (M := M) hδ c
  refine ⟨C, hC, ?_⟩
  intro A R q hq hHi hLo O hO hEven F s T a₀ a₁ L H hR b hBand ι _ d V U hV hU
    δocc Cvac Cocc B hδocc hCocc hEdge m hm hTrace hBill n
  let E := scalarWhiteSpan L c H hR
  have hSupp (x : E) := scalarWhiteSpan_supported L c H hR hBand x.property
  exact hBound A hR hq hHi hLo hO hEven b E (fun x => (hSupp x).1) (fun x => (hSupp x).2) L
    (ι := ι) d V U hV hU hδocc hCocc hEdge m hm hTrace hBill n

/-- The design used for the scalar receipt branch has only scalar marked axes. -/
theorem scalarReceiptSpan_whiteSpan (F : Barrier) (L : Catch (scalarReceiptSpan F) R T a₀ a₁)
    (c : Constants) (H : Harmonics) (hR : 0 < R) :
    scalarWhiteSpan L c H hR = whiteSpan L c H hR := by
  apply scalarWhiteSpan_eq_whiteSpan
  intro i
  by_contra h
  exact scalarReceiptSpan_noTensor F ⟨(L.address i).1, h⟩

open private gridTiles from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMenu

/-- The scalar-only design uses the stage-zero radial bands, uniformly in the
barrier. These bounds supply both the scalar annulus and the occupation floor. -/
theorem scalarReceiptSpan_band (F : Barrier) (j : Fin (scalarReceiptSpan F).n) :
    (100 : ℝ)⁻¹ ≤ ((scalarReceiptSpan F).edges j).A ∧ ((scalarReceiptSpan F).edges j).B ≤ 101 := by
  let : Nonempty (Fin (receiptGridCount 0)) := ⟨⟨0, receiptGridCount_pos 0⟩⟩
  obtain ⟨i, _, hi⟩ :=
    (gridTiles 0 (ι := Unit) (fun _ => (.scalar, 0))
      (fun _ => by simp [validMode]) (fun _ _ _ => Subsingleton.elim _ _)).span_entry F j
  change (scalarReceiptSpan F).edges j = receiptGridBand 0 i.2 at hi
  let m : ModeIndex := ⟨.scalar, 0, 0, by simp⟩
  obtain ⟨k, _, _, hk⟩ := receiptMenu_tile F 0 m (by decide) i.2
  rw [hi, ← hk]
  simpa only [Nat.cast_zero, zero_add] using
    And.intro (receiptMenu_edge_lower F 0 k) (receiptMenu_edge_le F 0 k)


end QG.Scalar.Binding.ReceiptFarScalarExterior
