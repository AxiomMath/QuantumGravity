import QG.Scalar.Laboratory.Controls.LabFrameColumnComparison
import QG.Scalar.Laboratory.Controls.LabPilotConfidence
import QG.Scalar.Laboratory.Communication.Controllers.OutputPrice

/-! Transfer squared projection failures on the ideal columns through the
signed comparison to the original physical waits and both opening flags. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace ComplexOrder Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition Witness Boson

open private bareColumn_read split_twoFlags_inner positive_register_read_le
  from QG.Scalar.Laboratory.Communication.Controllers.OutputPrice
open private QG.Scalar.Laboratory.PathPeak.positive_iff_quadratic QG.Scalar.Laboratory.PathPeak.channel_positive
  from QG.Scalar.Laboratory.Paths.PathPeak

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

/-- Keep the original stock band and the two physical errors while
charging the tighter supplied position-column comparison. -/
theorem labCostThrough_of_columnBudget (U : Canonical.Timing.StockBand A j ε)
    (hj : 2 ≤ j)
    {q : ℕ} {a : ℝ} {v b' z : ℕ → x.H.E} {u : ℕ → Forty → x.H.E}
    (hc : costThrough U q a v u) {η : ℝ≥0∞}
    (hz : (∑' i, ∫⁻ X, ENNReal.ofReal (‖u i X - packet U.E j X • z i‖ ^ 2)) ≤ η)
    (hIdeal : ∀ i, highColumn U.labels (fun X => packet U.E j X • z i) (b' i)) :
    let φ := cis (-baseMass j * (a + physicalS j))
    (∑' i, ENNReal.ofReal (‖v i - x.J (φ • b' i)‖ ^ 2)) ≤
      3 * (ENNReal.ofReal ((j : ℝ) ^ (-2 * (q : ℤ))) +
        ENNReal.ofReal ((physicalS j) ^ (-4 : ℤ)) + η) := by
  dsimp only
  let φ := cis (-baseMass j * (a + physicalS j))
  obtain ⟨b, h, _, hLeak, hCost⟩ := hc
  let E₁ (i : ℕ) := ‖x.J.symm (v i) - φ • U.P (b i)‖
  let E₂ (i : ℕ) := ‖U.P (b i) - b i‖
  let E₃ (i : ℕ) := ‖b i - b' i‖
  have h₁ : (∑' i, ENNReal.ofReal (E₁ i ^ 2)) ≤ ENNReal.ofReal ((j : ℝ) ^ (-2 * (q : ℤ))) := by
    simpa only [QG.Scalar.Laboratory.labPriceSq_zero, E₁, φ] using hCost (m := 0) (Nat.zero_le q)
  have h₂ : (∑' i, ENNReal.ofReal (E₂ i ^ 2)) ≤ ENNReal.ofReal ((physicalS j) ^ (-4 : ℤ)) := hLeak
  have h₃ : (∑' i, ENNReal.ofReal (E₃ i ^ 2)) ≤ η :=
    (ENNReal.tsum_le_tsum fun i => QG.Scalar.Laboratory.labHighColumn_diff U.labels
      (fun v => (QG.Scalar.Laboratory.labels_atFrame_l2_le U.labels v hj).1)
      (fun v => QG.Scalar.Laboratory.labels_atFrame_toLp_norm_le U.labels v hj _) (h i) (hIdeal i)).trans hz
  have hφ : ‖φ‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hPoint (i : ℕ) :
      ‖v i - x.J (φ • b' i)‖ ≤ E₁ i + E₂ i + E₃ i := by
    have he : v i - x.J (φ • b' i) = x.J
        ((x.J.symm (v i) - φ • U.P (b i)) + φ • (U.P (b i) - b i) + φ • (b i - b' i)) := by
      apply x.J.symm.injective
      simp only [map_sub, LinearIsometryEquiv.symm_apply_apply, smul_sub]
      abel
    rw [he, LinearIsometryEquiv.norm_map]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · simpa only [norm_smul, hφ, one_mul, E₁, E₂] using
        norm_add_le (x.J.symm (v i) - φ • U.P (b i)) (φ • (U.P (b i) - b i))
    · simp only [norm_smul, hφ, one_mul, E₃, le_refl]
  calc
    _ ≤ ∑' i, ENNReal.ofReal (3 * (E₁ i ^ 2 + E₂ i ^ 2 + E₃ i ^ 2)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.ofReal_le_ofReal
      apply (pow_le_pow_left₀ (norm_nonneg _) (hPoint i) 2).trans
      nlinarith only [sq_nonneg (E₁ i - E₂ i), sq_nonneg (E₁ i - E₃ i), sq_nonneg (E₂ i - E₃ i)]
    _ = 3 * ((∑' i, ENNReal.ofReal (E₁ i ^ 2)) +
        (∑' i, ENNReal.ofReal (E₂ i ^ 2)) + (∑' i, ENNReal.ofReal (E₃ i ^ 2))) := by
      have hAdd (i : ℕ) : ENNReal.ofReal (E₁ i ^ 2 + E₂ i ^ 2 + E₃ i ^ 2) =
          ENNReal.ofReal (E₁ i ^ 2) + ENNReal.ofReal (E₂ i ^ 2) + ENNReal.ofReal (E₃ i ^ 2) := by
        rw [ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
          ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), hAdd,
        ENNReal.ofReal_ofNat, ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ _ := by gcongr

/-- Passing a contracting spectral projection through a comparison costs
at most twice the original projected mass plus twice the squared error. -/
theorem projected_columns_le {H : Hilbert} {X : Type} [MeasurableSpace X]
    (M : Spectral H X) {F : Set X} (hF : MeasurableSet F) (v z : ℕ → H.E) :
    (∑' i, ENNReal.ofReal (‖M.P F (v i)‖ ^ 2)) ≤
      2 * ((∑' i, ENNReal.ofReal (‖M.P F (z i)‖ ^ 2)) +
        ∑' i, ENNReal.ofReal (‖v i - z i‖ ^ 2)) := by
  calc
    _ ≤ ∑' i, ENNReal.ofReal (2 * (‖M.P F (z i)‖ ^ 2 + ‖v i - z i‖ ^ 2)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.ofReal_le_ofReal
      have h := calc
        ‖M.P F (v i)‖ = ‖M.P F (z i) + M.P F (v i - z i)‖ := by
          rw [map_sub, add_sub_cancel]
        _ ≤ ‖M.P F (z i)‖ + ‖M.P F (v i - z i)‖ := norm_add_le _ _
        _ ≤ ‖M.P F (z i)‖ + ‖v i - z i‖ :=
          add_le_add le_rfl ((fromSpectral M).contract hF _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
        nlinarith only [sq_nonneg (‖M.P F (z i)‖ - ‖v i - z i‖)])
    _ = _ := by
      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat,
        ENNReal.tsum_mul_left, ENNReal.tsum_add]

private theorem projection_eval {H : Hilbert} {X : Type} [MeasurableSpace X]
    (M : Spectral H X) {F : Set X} (hF : MeasurableSet F) (v : H.E) :
    ev v (M.P F) = (‖M.P F v‖ ^ 2 : ℝ) := by
  change ⟪v, M.P F v⟫_ℂ = _
  have h : ⟪M.P F v, M.P F v⟫_ℂ = ⟪v, M.P F v⟫_ℂ := (fromSpectral M).self hF v
  rw [← h, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

private theorem columnSum_of_bound {d : ℕ → ℝ} {B : ℝ} (hd : ∀ i, 0 ≤ d i)
    (hB : 0 ≤ B) (h : (∑' i, ENNReal.ofReal (d i)) ≤ ENNReal.ofReal B) :
    Summable d ∧ (∑' i, d i) ≤ B := by
  have hs : Summable d := by
    simpa only [ENNReal.toReal_ofReal (hd _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  rw [← ENNReal.ofReal_tsum_of_nonneg hd hs] at h
  exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff hB).mp h⟩

private theorem projected_columns_budget {H : Hilbert} {X : Type} [MeasurableSpace X]
    (M : Spectral H X) {F : Set X} (hF : MeasurableSet F) (v z : ℕ → H.E)
    {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hIdeal : (∑' i, ENNReal.ofReal (‖M.P F (z i)‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hError : (∑' i, ENNReal.ofReal (‖v i - z i‖ ^ 2)) ≤ ENNReal.ofReal E) :
    Summable (fun i => ‖M.P F (v i)‖ ^ 2) ∧ (∑' i, ‖M.P F (v i)‖ ^ 2) ≤ 2*(B+E) := by
  apply columnSum_of_bound (fun _ => sq_nonneg _) (by positivity)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add hB hE]
  exact (projected_columns_le M hF v z).trans (by gcongr)

/-- The failure budget on the original dressed pre-load state is charged
on its full bare-wait presentation. -/
theorem before_projection_probability_le {X : Type} [MeasurableSpace X]
    (M : Spectral x.H X) {F : Set X} (hF : MeasurableSet F) (ρ σ : State x.H)
    (j : ℕ) (a : ℝ) (z : ℕ → x.H.E) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hOut : Reduced (waitMap x ((a+physicalS j)*c.length)) ρ σ)
    (hIdeal : (∑' i, ENNReal.ofReal (‖M.P F (z i)‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hError : (∑' i, ENNReal.ofReal (‖bareColumn ρ j a i - z i‖ ^ 2)) ≤ ENNReal.ofReal E) :
    probability σ (M.P F) ≤ 2*(B+E) := by
  have h := (projected_columns_budget M hF (bareColumn ρ j a) z hB hE hIdeal hError).2
  rw [probability, bareColumn_read hOut _, Density.read]
  change (∑' i, ev (bareColumn ρ j a i) (M.P F)).re ≤ _
  simp only [projection_eval M hF, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact h

private theorem flagged_projection_probability_le {β X : Type} [Fintype β]
    [MeasurableSpace X] {K : Hilbert}
    (supply : Supply β x.H K) (J : Split x.H (Register (Option β)) K)
    (b₀ b₁ : β → Op x.H)
    (hEnter : ∀ l v, supply.enter l v = J.pair (b₀ l v) (ket none) + J.pair (b₁ l v) (ket (some l)))
    (M : Spectral x.H X) {F : Set X} (hF : MeasurableSet F)
    {ρ σ : State x.H} {input : State (Register β)} {t a : ℝ}
    (hStock : Reduced (waitMap x ((t+physicalS j)*c.length)) ρ supply.stock)
    (hOut : Reduced (supply.output.pull ∘ J.left.pull ∘ waitMap x (c.length*(a-t))) input σ)
    (z₀ z₁ : β → ℕ → x.H.E) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hIdeal₀ : ∀ l, (∑' i, ENNReal.ofReal (‖M.P F (z₀ l i)‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hIdeal₁ : ∀ l, (∑' i, ENNReal.ofReal (‖M.P F (z₁ l i)‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hError₀ : ∀ l, (∑' i, ENNReal.ofReal
      (‖x.wait (c.length*(a-t)) (b₀ l (bareColumn ρ j t i)) - z₀ l i‖ ^ 2)) ≤ ENNReal.ofReal E)
    (hError₁ : ∀ l, (∑' i, ENNReal.ofReal
      (‖x.wait (c.length*(a-t)) (b₁ l (bareColumn ρ j t i)) - z₁ l i‖ ^ 2)) ≤ ENNReal.ofReal E) :
    probability σ (M.P F) ≤ 4*(Fintype.card β : ℝ)*(B+E) := by
  let W := x.wait (c.length*(a-t))
  let C := pullOp W (M.P F)
  let T := supply.output.pull (J.left.pull C)
  let v (b : β → Op x.H) (l : β) (i : ℕ) := W (b l (bareColumn ρ j t i))
  have hC (u : x.H.E) : ev u C = ev (W u) (M.P F) := by
    simp only [C, ev, ← rotationPull, rotationInner]
  have hT : T.IsPositive :=
    QG.Scalar.Laboratory.PathPeak.channel_positive supply.output (QG.Scalar.Laboratory.PathPeak.channel_positive J.left
      ((QG.Scalar.Laboratory.PathPeak.positive_iff_quadratic C).mpr fun u => by
        change 0 ≤ ev u C
        rw [hC, projection_eval M hF]
        exact_mod_cast sq_nonneg ‖M.P F (W u)‖))
  have hDiag (l : β) : (ev (ket l) T).re ≤ 2*(B+E) + 2*(B+E) := by
    have h₀ := projected_columns_budget M hF (v b₀ l) (z₀ l) hB hE (hIdeal₀ l) (hError₀ l)
    have h₁ := projected_columns_budget M hF (v b₁ l) (z₁ l) hB hE (hIdeal₁ l) (hError₁ l)
    change (⟪ket l, supply.output.pull (J.left.pull C) (ket l)⟫_ℂ).re ≤ _
    rw [supply.independent, bareColumn_read hStock _, Density.read]
    have he (i : ℕ) :
        ⟪bareColumn ρ j t i, (supply.enter l).toContinuousLinearMap.adjoint
          ((J.left.pull C) (supply.enter l (bareColumn ρ j t i)))⟫_ℂ =
          ((‖M.P F (v b₀ l i)‖ ^ 2 + ‖M.P F (v b₁ l i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ev (supply.enter l (bareColumn ρ j t i)) (J.left.pull C) = _
      rw [hEnter, split_twoFlags_inner, hC, hC, projection_eval M hF, projection_eval M hF,
        Complex.ofReal_add]
    change (∑' i, ⟪bareColumn ρ j t i, (supply.enter l).toContinuousLinearMap.adjoint
      ((J.left.pull C) (supply.enter l (bareColumn ρ j t i)))⟫_ℂ).re ≤ _
    simp only [he, ← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [h₀.1.tsum_add h₁.1]
    exact add_le_add h₀.2 h₁.2
  rw [probability, hOut]
  change (input.read T).re ≤ _
  exact (positive_register_read_le input T hT hDiag).trans_eq (by ring)

/-- Transfer the two physical branches of the main opening uniformly
in the mixed register input and the reached presentation. -/
theorem opening_projection_probability_le {X : Type} [MeasurableSpace X]
    (o : Opening A) (M : Spectral x.H X) {F : Set X} (hF : MeasurableSet F)
    {ρ σ : State x.H} {input : State (Register ScalarModel.Lab.Letter)} {t a : ℝ}
    (hStock : Reduced (waitMap x ((t+physicalS j)*c.length)) ρ o.supply.stock)
    (hOut : Reduced (o.localOutput (a-t)) input σ)
    (z : ScalarModel.Lab.Letter → Flag → ℕ → x.H.E) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hIdeal : ∀ l (accept : Bool), let f := if accept then none else some l
      (∑' i, ENNReal.ofReal (‖M.P F (z l f i)‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hError : ∀ l (accept : Bool), let f := if accept then none else some l
      (∑' i, ENNReal.ofReal
      (‖x.wait (c.length*(a-t)) (branch o l f (bareColumn ρ j t i)) - z l f i‖ ^ 2)) ≤ ENNReal.ofReal E) :
    probability σ (M.P F) ≤ 4*(Fintype.card ScalarModel.Lab.Letter : ℝ)*(B+E) := by
  have hOut' : Reduced
      (o.supply.output.pull ∘ o.split.left.pull ∘ waitMap x (c.length*(a-t))) input σ := by
    simpa only [Opening.localOutput, mul_comm c.length] using hOut
  refine flagged_projection_probability_le o.supply o.split (fun l => branch o l none)
    (fun l => branch o l (some l)) (fun l u => ?_) M hF hStock hOut'
    (fun l => z l none) (fun l => z l (some l)) hB hE
    (fun l => hIdeal l true) (fun l => hIdeal l false)
    (fun l => hError l true) (fun l => hError l false)
  simp only [ScalarModel.Lab.branch, ite_true]
  exact o.branches l u

/-- Transfer the two physical branches of the supplementary opening
uniformly in the mixed input of any finite register. -/
theorem trialOpening_projection_probability_le {β X : Type} [Fintype β] [MeasurableSpace X]
    {press : β → (ι → ℕ) → ι → ℕ} (o : Fresh A press)
    (M : Spectral x.H X) {F : Set X} (hF : MeasurableSet F)
    {ρ σ : State x.H} {input : State (Register β)} {t a : ℝ}
    (hStock : Reduced (waitMap x ((t+physicalS j)*c.length)) ρ o.supply.stock)
    (hOut : Reduced (o.output (a-t)) input σ)
    (z : β → Option β → ℕ → x.H.E) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hIdeal : ∀ l (accept : Bool), let f := if accept then none else some l
      (∑' i, ENNReal.ofReal (‖M.P F (z l f i)‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hError : ∀ l (accept : Bool), let f := if accept then none else some l
      (∑' i, ENNReal.ofReal
      (‖x.wait (c.length*(a-t)) (freshBranch o l f (bareColumn ρ j t i)) - z l f i‖ ^ 2)) ≤ ENNReal.ofReal E) :
    probability σ (M.P F) ≤ 4*(Fintype.card β : ℝ)*(B+E) := by
  refine flagged_projection_probability_le o.supply o.split (fun l => freshBranch o l none)
    (fun l => freshBranch o l (some l)) (fun l u => ?_) M hF hStock hOut
    (fun l => z l none) (fun l => z l (some l)) hB hE
    (fun l => hIdeal l true) (fun l => hIdeal l false)
    (fun l => hError l true) (fun l => hError l false)
  simp only [freshBranch, ite_true]
  exact o.offer l u

/-- The projector onto the complement of the joint pass measures exactly
its failure on any reached presentation. -/
theorem covers_iff_failure_probability (M : Dials A L₀) (σ : State x.H)
    (n : ℕ) (target : Values) (δ : ℝ) :
    covers M σ n target δ ↔ probability σ (M.joint.P {y | passes n y target 1}ᶜ) ≤
      (δ / ((n : ℝ) + 1)^8)^2 := by
  let pass := {y | passes n y target 1}
  have hPass := QG.Scalar.Laboratory.measurableSet_passes n target 1
  change 1 - probability σ (M.joint.P pass) ≤ _ ↔ probability σ (M.joint.P passᶜ) ≤ _
  unfold probability
  rw [readProjection _ _ hPass, readProjection _ _ hPass.compl, Complex.ofReal_re,
    Complex.ofReal_re, measureReal_compl hPass]
  have hOne : (stateLaw σ M.joint).real Set.univ = 1 := by simp [Measure.real]
  rw [hOne]

/-- One allowance for each branch's ideal projected mass and physical
squared error, leaving the exact per-date confidence budget intact. -/
def clockProjectionBudget (n d : ℕ) (δ : ℝ) : ℝ :=
  (δ / ((n : ℝ) + 1)^8)^2 / (8*((d : ℝ)+1))

theorem clockProjectionBudget_nonneg (n d : ℕ) (δ : ℝ) :
    0 ≤ clockProjectionBudget n d δ := by unfold clockProjectionBudget; positivity

theorem clockProjectionBudget_opening {n d : ℕ} {δ B E : ℝ}
    (hB : B ≤ clockProjectionBudget n d δ) (hE : E ≤ clockProjectionBudget n d δ) :
    4*(d : ℝ)*(B+E) ≤ (δ / ((n : ℝ) + 1)^8)^2 := by
  let C := (δ / ((n : ℝ) + 1)^8)^2
  let b := clockProjectionBudget n d δ
  have hMul : (8*((d : ℝ)+1))*b = C := mul_div_cancel₀ _ (by positivity)
  calc
    _ ≤ 4*(d : ℝ)*(b+b) := mul_le_mul_of_nonneg_left (add_le_add hB hE) (by positivity)
    _ ≤ (8*((d : ℝ)+1))*b := by nlinarith [clockProjectionBudget_nonneg n d δ]
    _ = _ := hMul

theorem clockProjectionBudget_before {n d : ℕ} {δ B E : ℝ}
    (hB : B ≤ clockProjectionBudget n d δ) (hE : E ≤ clockProjectionBudget n d δ) :
    2*(B+E) ≤ (δ / ((n : ℝ) + 1)^8)^2 := by
  let C := (δ / ((n : ℝ) + 1)^8)^2
  let b := clockProjectionBudget n d δ
  have hMul : (8*((d : ℝ)+1))*b = C := mul_div_cancel₀ _ (by positivity)
  calc
    _ ≤ 2*(b+b) := mul_le_mul_of_nonneg_left (add_le_add hB hE) (by norm_num)
    _ ≤ (8*((d : ℝ)+1))*b := by
      nlinarith [clockProjectionBudget_nonneg n d δ,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (clockProjectionBudget_nonneg n d δ)]
    _ = _ := hMul

/-- Weight the exact ideal pilot read on each normalized column by its
original squared coefficient, allowing arbitrary subnormalized mixtures. -/
theorem pilot_projected_columns_of_pure_covers (D : Dials A L₀)
    (u : ℕ → x.H.E) (hu : ∀ i, ‖u i‖ = 1) (k : ℕ → ℂ)
    (hMass : (∑' i, ENNReal.ofReal (‖k i‖ ^ 2)) ≤ 1)
    (n : ℕ) (target : Values) (γ : ℝ)
    (hCover : ∀ i, covers D (Density.pure (u i) (hu i)) n target γ) :
    (∑' i, ENNReal.ofReal (‖D.joint.P {y | passes n y target 1}ᶜ (k i • u i)‖ ^ 2)) ≤
      ENNReal.ofReal ((γ / ((n : ℝ)+1)^8)^2) := by
  let F := {y | passes n y target 1}ᶜ
  let B := (γ / ((n : ℝ)+1)^8)^2
  have hF : MeasurableSet F := (QG.Scalar.Laboratory.measurableSet_passes n target 1).compl
  have hPoint (i : ℕ) : ‖D.joint.P F (u i)‖ ^ 2 ≤ B := by
    have h := (covers_iff_failure_probability D _ n target γ).mp (hCover i)
    change ((Density.pure (u i) (hu i)).read (D.joint.P F)).re ≤ B at h
    rw [pureRead, show ⟪u i, D.joint.P F (u i)⟫_ℂ = _ from projection_eval D.joint hF (u i),
      Complex.ofReal_re] at h
    exact h
  calc
    _ ≤ ∑' i, ENNReal.ofReal (‖k i‖ ^ 2) * ENNReal.ofReal B := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [map_smul, norm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      gcongr
      exact hPoint i
    _ = (∑' i, ENNReal.ofReal (‖k i‖ ^ 2)) * ENNReal.ofReal B := ENNReal.tsum_mul_right
    _ ≤ 1 * ENNReal.ofReal B := by gcongr
    _ = _ := one_mul _

/-- The coherent Gaussian input to the column transfer may have a
different displacement on every ideal column. The same joint physical
meter is used for all of them. -/
theorem pilot_coherent_projected_columns_le (P : QG.Scalar.Laboratory.LabJointPilotMeters A L₀)
    (S : Sectors x.H) (g : ℕ → ValidAmp)
    (hLaw : ∀ i, P.ordinary.law (S.displacement (g i) S.vac) = QG.Scalar.Laboratory.labPilotCoherentLaw (A.q ∘ L₀) (g i))
    (k : ℕ → ℂ) (hMass : (∑' i, ENNReal.ofReal (‖k i‖ ^ 2)) ≤ 1)
    {n : ℕ} (hn : 0 < n) (target : Values) (V γ : ℝ)
    (hV : ∀ i, ((QG.Scalar.Laboratory.labPilotCovariance (A.q ∘ L₀) i i).toNNReal : ℝ) ≤ V)
    (hMean : ∀ j i, |2 * (pairAmp (g j) (A.q (L₀ i))).im - gain n * target i| ≤
      gain n * resolution n i / 2)
    (hBudget : 20 * Real.exp (V / 2 - (n : ℝ)^7 / 10) ≤ (γ / ((n : ℝ)+1)^8)^2) :
    (∑' i, ENNReal.ofReal (‖P.physical.joint.P {y | passes n y target 1}ᶜ
      (k i • P.coupling (S.displacement (g i) S.vac))‖ ^ 2)) ≤
      ENNReal.ofReal ((γ / ((n : ℝ)+1)^8)^2) := by
  refine pilot_projected_columns_of_pure_covers P.physical
    (fun i => P.coupling (S.displacement (g i) S.vac)) (fun i => ?_) k hMass n target γ
    (fun i => QG.Scalar.Laboratory.labPilotPhysicalCoherent_cover P S (g i) (hLaw i) hn target V γ hV (hMean i) hBudget)
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, S.vac_norm]

/-- At a fixed announced stage, both existing physical errors lie within
independent fractions of the clock budget on the eventual dyadic tail.
The remaining allowance is available for the internal position error. -/
theorem clockPhysicalResidual_eventually (n d : ℕ) {q : ℕ} (hq : 0 < q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∀ η ∈ Set.Icc 0 (clockProjectionBudget n d δ / 6),
      3 * (ENNReal.ofReal ((j : ℝ) ^ (-2 * (q : ℤ))) +
        ENNReal.ofReal ((physicalS j) ^ (-4 : ℤ)) + ENNReal.ofReal η) ≤
        ENNReal.ofReal (clockProjectionBudget n d δ) := by
  let B := clockProjectionBudget n d δ
  have hB : 0 < B := by dsimp [B, clockProjectionBudget]; positivity
  have hJ : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hS : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hNum : Tendsto (fun j : ℕ => (j : ℝ) ^ (-2 * (q : ℤ))) atTop (𝓝 0) := by
    have hInt : -2 * (q : ℤ) = -((2*q : ℕ) : ℤ) := by push_cast; ring
    simpa only [hInt, zpow_neg, zpow_natCast, Function.comp_apply, inv_pow, zero_pow (by omega : 2*q ≠ 0)] using
      (tendsto_inv_atTop_zero.comp hJ).pow (2*q)
  have hLeak : Tendsto (fun j => (physicalS j) ^ (-4 : ℤ)) atTop (𝓝 0) := by
    simpa only [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
      Function.comp_apply, inv_pow, zero_pow (by decide : (4 : ℕ) ≠ 0)] using (tendsto_inv_atTop_zero.comp hS).pow 4
  filter_upwards [hNum.eventually_le_const (show 0 < B/12 by positivity),
    hLeak.eventually_le_const (show 0 < B/12 by positivity)] with j hj hLeakJ
  intro η hη
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (j : ℝ) ^ (-2 * (q : ℤ)))
      (by positivity : 0 ≤ (physicalS j) ^ (-4 : ℤ)),
    ← ENNReal.ofReal_add (by positivity) hη.1, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  apply ENNReal.ofReal_le_ofReal
  change 3 * ((j : ℝ) ^ (-2 * (q : ℤ)) + (physicalS j) ^ (-4 : ℤ) + η) ≤ B
  linarith only [hj, hLeakJ, hη.2]

/-- Position-weighted trajectory estimates supply the independent
column budget with their exact probability weight. -/
theorem weighted_column_budget (U : Canonical.Timing.StockBand A j ε) (f : ℕ → Forty → x.H.E)
    (z : ℕ → x.H.E) {η : ℝ≥0∞}
    (h : (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet U.E j X‖ ^ 2 * ‖f i X - z i‖ ^ 2)) ≤ η) :
    (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet U.E j X • f i X - packet U.E j X • z i‖ ^ 2)) ≤ η := by
  simpa only [← smul_sub, norm_smul, mul_pow] using h

end QG.Scalar.Measurements.Laboratory
