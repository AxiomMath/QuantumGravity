import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMemoryRead
import QG.Scalar.Integration.Operations.Admission

/-! The physical receipt leaves the post-swap memory law unchanged by the field phase. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.ReceiptPhysicalMemory

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Witness
open QG.Scalar.Binding.ReceiptMemoryRead
open private occupation_price_eq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMemoryRead
open QG.Canonical.ExchangeAdmission (finishNorm)
open private liftPhase liftPhaseAdjoint from QG.Canonical.BlackHoles.ExchangeAdmission
open private splitPull_commute from QG.Scalar.Integration.Operations.Admission
open private swapBasis from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
open QG.Scalar.Binding.ReceiptFreeCharge (coordinates coordinates_pair)

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {L : Catch s R T a₁ a₂} {H : Harmonics}
  (W : Swap x H L)

theorem finish_true_eq (v : x.H.E) :
    W.finish true v = liftPhase W.kit.split W.phase (W.finish false (W.phase.symm v)) := by
  simp only [Swap.finish, ite_true, liftPhaseAdjoint, Swap.start]
  rw [W.kit.split.first]
  rfl

/-- The post-swap field phase preserves every actual memory observable. -/
theorem physical_memory_read (v : x.H.E) (A : Op W.kit.equipment) :
    ev (W.finish true v) (W.kit.split.right.pull A) =
      ev (W.finish false (W.phase.symm v)) (W.kit.split.right.pull A) := by
  let u := W.finish false (W.phase.symm v)
  let U := liftPhase W.kit.split W.phase
  let B := W.kit.split.right.pull A
  have he : B (U u) = U (B u) :=
    (DFunLike.congr_fun (splitPull_commute W.kit.split (unitaryOp W.phase) A) u).symm
  rw [finish_true_eq]
  change ⟪U u, B (U u)⟫_ℂ = ⟪u, B u⟫_ℂ
  rw [he, U.inner_map_map]

/-- A normalized physical output has precisely the same reduced memory
states as the ordinary output on the inverse-phase input. -/
theorem physical_vectorInput_iff (v : x.H.E) (τ : State W.kit.equipment) :
    VectorInput W.kit.split.right.pull (W.finish true v) τ ↔
      VectorInput W.kit.split.right.pull (W.finish false (W.phase.symm v)) τ := by
  simp only [VectorInput, finishNorm, LinearIsometryEquiv.norm_map, physical_memory_read]

/-- The reduced-memory probability laws agree on all measurable events. -/
theorem physical_reduced_law (v : x.H.E) (τ ρ : State W.kit.equipment)
    (hτ : VectorInput W.kit.split.right.pull (W.finish true v) τ)
    (hρ : VectorInput W.kit.split.right.pull (W.finish false (W.phase.symm v)) ρ) :
    stateLaw τ W.kit.A = stateLaw ρ W.kit.A := by
  apply finiteMeasureExt
  intro D hD
  apply Complex.ofReal_injective
  rw [← readProjection τ W.kit.A hD, ← readProjection ρ W.kit.A hD, hτ.2, hρ.2,
    physical_memory_read]

/-- The same law identity on arbitrary vectors, before normalization. -/
theorem physical_resolution_law (v : x.H.E) :
    (resolution W).law (W.finish true v) =
      (resolution W).law (W.finish false (W.phase.symm v)) := by
  let := (resolution W).finite (W.finish true v)
  let := (resolution W).finite (W.finish false (W.phase.symm v))
  apply finiteMeasureExt
  intro D hD
  apply Complex.ofReal_injective
  rw [← indIntegral _ hD, ← indIntegral _ hD, ← boundedDiag _ (indBB hD),
    ← boundedDiag _ (indBB hD), boundedInd _ hD, resolution_pull W hD]
  exact physical_memory_read W v (W.kit.A.P D)

/-- Extended price of the physical output on its actual memory leg. -/
def physicalPrice (v : x.H.E) : ℝ≥0∞ := priceForm W (W.finish true v)

theorem physicalPrice_eq (v : x.H.E) :
    physicalPrice W v = ordinaryPrice W (W.phase.symm v) := by
  rw [physicalPrice, ordinaryPrice, priceForm_lintegral, priceForm_lintegral,
    physical_resolution_law]

theorem physicalPrice_mean (v : x.H.E) (τ : State W.kit.equipment)
    (hτ : VectorInput W.kit.split.right.pull (W.finish true v) τ) :
    τ.mean W.kit.A = physicalPrice W v := by
  rw [physicalPrice_eq]
  exact ordinaryPrice_mean W _ τ ((physical_vectorInput_iff W v τ).mp hτ)

theorem physicalPrice_occupation (v : x.H.E) :
    physicalPrice W v =
      ∑' n : Fin L.count → ℕ,
        ENNReal.ofReal ((c.mass * L.charge n) * ‖ordinaryColumn W n (W.phase.symm v)‖ ^ 2) := by
  rw [physicalPrice_eq, ordinaryPrice_occupation]

/-- A normalized coherent column transported by the physical phase has
the exact lower-edge price of the corresponding ordinary input. -/
theorem physical_coherent_mean {f : Amp} (hf : Amplitude f) (k : ℂ) (τ : State W.kit.equipment)
    (hτ : VectorInput W.kit.split.right.pull (W.finish true (W.phase (k • x.J (x.F.expVec f)))) τ) :
    τ.mean W.kit.A = ENNReal.ofReal
      (coherentPrice L c (fun i => pairAmp (L.packet c H i) f)) := by
  have h := (physical_vectorInput_iff W _ τ).mp hτ
  rw [W.phase.symm_apply_apply] at h
  exact ordinary_coherent_mean W hf k τ h

/-- The finite-price domain of the physical branch is the exact phase image
of the finite-price domain of the ordinary branch. -/
theorem finite_physicalPrice_iff (v : x.H.E) :
    physicalPrice W v ≠ ⊤ ↔ v ∈ (finitePriceDomain W).map W.phase.toLinearEquiv.toLinearMap := by
  rw [physicalPrice_eq]
  constructor
  · intro hv
    exact Submodule.mem_map.mpr ⟨W.phase.symm v, hv, W.phase.apply_symm_apply v⟩
  · rintro ⟨u, hu, rfl⟩
    change ordinaryPrice W (W.phase.symm (W.phase u)) ≠ ⊤
    rw [W.phase.symm_apply_apply]
    exact hu

/-- Every finite coherent superposition still has finite actual memory
price when the corresponding input is transported by the physical phase. -/
theorem finite_physicalPrice_phase_coherentSpan {v : x.H.E}
    (hv : v ∈ Submodule.span ℂ (range (fun f : {f : Amp // Amplitude f} => x.J (x.F.expVec f.1)))) :
    physicalPrice W (W.phase v) ≠ ⊤ := by
  rw [physicalPrice_eq, W.phase.symm_apply_apply]
  exact coherentSpan_le_finitePriceDomain W hv

private theorem column_left (U : Unitary x.H x.H) (v : W.kit.H.E) (n : Fin L.count → ℕ) :
    column W (liftPhase W.kit.split U v) n = U (column W v n) := by
  let C := coordinates W.kit.split (swapBasis W)
  have h : W.kit.split.left.pull (unitaryOp U) = (firstChannel C).pull (unitaryOp U) := by
    apply onTotal (pairTotal W.kit.split)
    rintro ⟨u, w⟩
    apply C.injective
    rw [W.kit.split.first, firstChannelApply, C.apply_symm_apply]
    apply lp.ext
    funext j
    change coordinates W.kit.split (swapBasis W) (W.kit.split.pair (U u) w) j =
      U (coordinates W.kit.split (swapBasis W) (W.kit.split.pair u w) j)
    rw [coordinates_pair, coordinates_pair, map_smul]
  change C (W.kit.split.left.pull (unitaryOp U) v) n = U (C v n)
  rw [h, firstChannelApply, C.apply_symm_apply]
  rfl

/-- Each individual occupation column is carried by the same output field
phase. This retains the occupations even if distinct prices coincide. -/
theorem physicalColumn_eq (v : x.H.E) (n : Fin L.count → ℕ) :
    column W (W.finish true v) n = W.phase (ordinaryColumn W n (W.phase.symm v)) := by
  rw [finish_true_eq, column_left, ordinaryColumn_apply]

section MenuBounds

private theorem edge_pos (j : Fin s.n) : 0 < (s.edges j).A :=
  sub_pos.mpr (s.edges j).inside.2

private theorem upper_edge_pos (j : Fin s.n) : 0 < (s.edges j).B :=
  add_pos ((s.edges j).inside.1.trans (s.edges j).inside.2) (s.edges j).inside.1

private theorem span_nonempty (s : Span F) : (Finset.univ : Finset (Fin s.n)).Nonempty :=
  ⟨⟨0, s.present⟩, Finset.mem_univ _⟩

/-- The smallest lower edge of the frozen menu, including unused addresses. -/
def lowerEdge (s : Span F) : ℝ :=
  Finset.univ.inf' (span_nonempty s) (fun j => (s.edges j).A)

/-- The largest upper edge of the frozen menu, including unused addresses. -/
def upperEdge (s : Span F) : ℝ :=
  Finset.univ.sup' (span_nonempty s) (fun j => (s.edges j).B)

theorem lowerEdge_pos : 0 < lowerEdge s := by
  rw [lowerEdge, Finset.lt_inf'_iff]
  exact fun j _ => edge_pos j

theorem upperEdge_pos : 0 < upperEdge s :=
  (upper_edge_pos ⟨0, s.present⟩).trans_le (Finset.le_sup' (fun j => (s.edges j).B) (Finset.mem_univ _))

/-- The upper-edge comparison price of one quantum at an address. -/
def upperUnitPrice (L : Catch s R T a₁ a₂) (c : Constants) (i : Fin L.count) : ℝ :=
  c.mass * (s.edges (L.address i).1).B / R

private theorem mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

/-- The stated band edges and relative width bound every address of the
frozen menu, independently of the occupied date and occupation. -/
theorem unitPrice_bounds (hR : 0 < R) (i : Fin L.count) :
    c.mass * lowerEdge s / R ≤ unitPrice L c i ∧
      unitPrice L c i ≤ upperUnitPrice L c i ∧
      upperUnitPrice L c i ≤ c.mass * upperEdge s / R ∧
      upperUnitPrice L c i ≤ (51 / 50 : ℝ) * unitPrice L c i := by
  let j := (L.address i).1
  have lo : lowerEdge s ≤ (s.edges j).A :=
    Finset.inf'_le (fun j => (s.edges j).A) (Finset.mem_univ j)
  have hi : (s.edges j).B ≤ upperEdge s :=
    Finset.le_sup' (fun j => (s.edges j).B) (Finset.mem_univ j)
  have hab : (s.edges j).A ≤ (s.edges j).B := by
    unfold Band.A Band.B
    linarith [(s.edges j).inside.1]
  have hwidth : (s.edges j).B ≤ (51 / 50 : ℝ) * (s.edges j).A := by
    linarith [(s.supports j).2.2.1]
  have hm : Monotone (fun e : ℝ => c.mass * e / R) :=
    fun _ _ h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (mass_pos c).le) hR.le
  refine ⟨hm lo, hm hab, hm hi, ?_⟩
  change c.mass * (s.edges j).B / R ≤ (51 / 50 : ℝ) * (c.mass * (s.edges j).A / R)
  convert hm hwidth using 1
  ring

private def occupationNumber (n : Fin L.count → ℕ) : ℝ := ∑ i, (n i : ℝ)

/-- The upper-edge energy comparison of an occupation. -/
def upperOccupationPrice (L : Catch s R T a₁ a₂) (c : Constants) (n : Fin L.count → ℕ) : ℝ :=
  ∑ i, upperUnitPrice L c i * (n i : ℝ)

/-- Uniform number-to-money bounds on the spectrum of actual occupations. -/
theorem occupation_bounds (hR : 0 < R) (n : Fin L.count → ℕ) :
    (c.mass * lowerEdge s / R) * occupationNumber n ≤ c.mass * L.charge n ∧
      c.mass * L.charge n ≤ upperOccupationPrice L c n ∧
      upperOccupationPrice L c n ≤ (c.mass * upperEdge s / R) * occupationNumber n ∧
      upperOccupationPrice L c n ≤ (51 / 50 : ℝ) * (c.mass * L.charge n) := by
  rw [occupation_price_eq]
  simp only [occupationNumber, upperOccupationPrice, Finset.mul_sum, ← mul_assoc]
  refine ⟨Finset.sum_le_sum (fun i _ => ?_), Finset.sum_le_sum (fun i _ => ?_),
    Finset.sum_le_sum (fun i _ => ?_), Finset.sum_le_sum (fun i _ => ?_)⟩
  · exact mul_le_mul_of_nonneg_right (unitPrice_bounds hR i).1 (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (unitPrice_bounds hR i).2.1 (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (unitPrice_bounds hR i).2.2.1 (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (unitPrice_bounds hR i).2.2.2 (Nat.cast_nonneg _)

private def occupationForm (v : x.H.E) (q : (Fin L.count → ℕ) → ℝ) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (q n * ‖column W (W.finish true v) n‖ ^ 2)

/-- Total occupation mean on the physical memory, before multiplying by an energy. -/
def numberMean (v : x.H.E) : ℝ≥0∞ := occupationForm W v occupationNumber

/-- The upper-edge comparison to the physical memory price. -/
def upperPrice (v : x.H.E) : ℝ≥0∞ := occupationForm W v (upperOccupationPrice L c)

private theorem occupationForm_mono (v : x.H.E) {p q : (Fin L.count → ℕ) → ℝ}
    (h : ∀ n, p n ≤ q n) : occupationForm W v p ≤ occupationForm W v q :=
  ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h n) (sq_nonneg _))

private theorem occupationForm_scale (v : x.H.E) {a : ℝ} (ha : 0 ≤ a)
    (q : (Fin L.count → ℕ) → ℝ) :
    occupationForm W v (fun n => a * q n) = ENNReal.ofReal a * occupationForm W v q := by
  unfold occupationForm
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [mul_assoc, ENNReal.ofReal_mul ha]

/-- The physical memory has the same uniform lower-edge, upper-edge and
relative-width bounds at every dated catch of the frozen menu. The bounds
hold for all inputs and allow infinite number or energy means. -/
theorem physicalPrice_bounds (hR : 0 < R) (v : x.H.E) :
    ENNReal.ofReal (c.mass * lowerEdge s / R) * numberMean W v ≤ physicalPrice W v ∧
      physicalPrice W v ≤ upperPrice W v ∧
      upperPrice W v ≤ ENNReal.ofReal (c.mass * upperEdge s / R) * numberMean W v ∧
      upperPrice W v ≤ ENNReal.ofReal (51 / 50 : ℝ) * physicalPrice W v := by
  change _ ≤ occupationForm W v (fun n => c.mass * L.charge n) ∧
    occupationForm W v (fun n => c.mass * L.charge n) ≤ _ ∧ _ ∧ _
  unfold numberMean upperPrice
  have hlo : 0 ≤ c.mass * lowerEdge s / R :=
    (div_pos (mul_pos (mass_pos c) lowerEdge_pos) hR).le
  have hhi : 0 ≤ c.mass * upperEdge s / R :=
    (div_pos (mul_pos (mass_pos c) upperEdge_pos) hR).le
  rw [← occupationForm_scale W v hlo, ← occupationForm_scale W v hhi]
  change _ ∧ _ ∧ _ ∧
    occupationForm W v (upperOccupationPrice L c) ≤
      ENNReal.ofReal (51 / 50 : ℝ) * occupationForm W v (fun n => c.mass * L.charge n)
  rw [← occupationForm_scale W v (by norm_num : (0 : ℝ) ≤ 51 / 50)]
  exact ⟨occupationForm_mono W v (fun n => (occupation_bounds hR n).1),
    occupationForm_mono W v (fun n => (occupation_bounds hR n).2.1),
    occupationForm_mono W v (fun n => (occupation_bounds hR n).2.2.1),
    occupationForm_mono W v (fun n => (occupation_bounds hR n).2.2.2)⟩

end MenuBounds

end QG.Scalar.Binding.ReceiptPhysicalMemory
