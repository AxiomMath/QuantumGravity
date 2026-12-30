import QG.Scalar.BlackHoles.Microscopic.Emission.MainGeometricSmallWindow
import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassReference
import QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget

/-! The independent frozen occupation law and the affine last-block score. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators Topology

namespace QG.Scalar.Microscopic.MainWordAffineWindow

open QG.Scalar.Records QG.Scalar.Binding QG.Scalar.Evaporation.AutonomousMomentBudget
open MainMassReference MainGeometricSmallWindow
open private wordOn_apply wordOnEquiv from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private frozenBinRatio_pos_lt_one from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The full natural occupation alphabet on the actual allocated bins,
with its canonical supported-word coordinates. -/
def frozenOccupationWordEquiv (g : Gates F d) (start : ℕ) :
    ((g.slots.I start) → ℕ) ≃ {a : IdleLaw.Word // part a (g.slots.I start)} :=
  wordOnEquiv (g.slots.I start)

@[simp] theorem frozenOccupationWordEquiv_apply (g : Gates F d) (start : ℕ)
    (a : (g.slots.I start) → ℕ) (i : g.slots.I start) :
    (frozenOccupationWordEquiv g start a).val i.val = a i :=
  wordOn_apply a i

/-- Full frozen product mass in `n` independent slots and all allocated bins. -/
def frozenBlockWeight (g : Gates F d) (start : ℕ) {n : ℕ}
    (a : Fin n → (g.slots.I start) → ℕ) : ℝ :=
  ∏ t, ∏ i, geometricOccupationWeight (frozenBinRatio g start i) (a t i)

/-- The full sliced product is the product of the original frozen word weights. -/
theorem frozenBlockWeight_eq_wordWeight (g : Gates F d) (hs : 0 < spacing s)
    {start n : ℕ} (hstart : 0 < start) (a : Fin n → (g.slots.I start) → ℕ) :
    frozenBlockWeight g start a =
      ∏ t, frozenWordWeight g start (frozenOccupationWordEquiv g start (a t)).val := by
  unfold frozenBlockWeight
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [frozenWordWeight_eq_geometric g hs hstart (frozenOccupationWordEquiv g start (a t)).property]
  simp only [frozenOccupationWordEquiv_apply]

/-- The physical slope of one occupation, including the debit contribution
to minus log dimension. -/
def frozenBinSlope (g : Gates F d) (start : ℕ) (i : g.slots.I start) : ℝ :=
  -Real.log (frozenBinRatio g start i) + 2 * d.rate * IdleLaw.mass s start * IdleLaw.mass s i.val.2

/-- Frozen surprisal plus the linearization of minus log dimension at the
starting mass. The externally supplied shift is free. -/
def frozenBlockScore (g : Gates F d) (start : ℕ) {n : ℕ} (shift : ℝ)
    (a : Fin n → (g.slots.I start) → ℕ) : ℝ :=
  shift - d.rate * (IdleLaw.mass s start) ^ 2 +
    ∑ t, (-Real.log (frozenWordWeight g start (frozenOccupationWordEquiv g start (a t)).val) +
      2 * d.rate * IdleLaw.mass s start *
        ((index (frozenOccupationWordEquiv g start (a t)).val : ℝ) * spacing s))

/-- The affine offset, including the constant part of minus log dimension
and one vacuum-probability contribution per slot. -/
def frozenBlockOffset (g : Gates F d) (start n : ℕ) (shift : ℝ) : ℝ :=
  shift - d.rate * (IdleLaw.mass s start) ^ 2 +
    (n : ℝ) * ∑ i : g.slots.I start, -Real.log (1 - frozenBinRatio g start i)

/-- On the complete occupation alphabet, the linearized frozen score is
the affine sum with the physical energy and surprisal in every slope. -/
theorem frozenBlockScore_eq_affine (g : Gates F d) (hs : 0 < spacing s)
    {start n : ℕ} (hstart : 0 < start) (shift : ℝ) (a : Fin n → (g.slots.I start) → ℕ) :
    frozenBlockScore g start shift a =
      frozenBlockOffset g start n shift + ∑ t, ∑ i, frozenBinSlope g start i * (a t i : ℝ) := by
  let row : Fin 2 → ℝ := ![-(2 * d.rate * IdleLaw.mass s start), 1]
  have hrow₀ : row 0 = -(2 * d.rate * IdleLaw.mass s start) := by rfl
  have hrow₁ : row 1 = 1 := by rfl
  have hone (a : (g.slots.I start) → ℕ) :
      -Real.log (frozenWordWeight g start (frozenOccupationWordEquiv g start a).val) +
      2 * d.rate * IdleLaw.mass s start *
        ((index (frozenOccupationWordEquiv g start a).val : ℝ) * spacing s) =
        ∑ i, (-Real.log (1 - frozenBinRatio g start i) + frozenBinSlope g start i * (a i : ℝ)) := by
    have h := frozenProjection_eq_laneSum g hs hstart row (frozenOccupationWordEquiv g start a).property
    unfold rawProjection at h
    simp only [frozenLaneProjection, hrow₀, hrow₁, neg_neg, one_mul, frozenOccupationWordEquiv_apply] at h
    simp only [frozenBinSlope, add_comm (-Real.log (frozenBinRatio g start _))]
    rw [← h]
    ring
  unfold frozenBlockScore frozenBlockOffset
  simp_rw [hone, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring


private theorem hasSum_matrixWeight {ι : Type*} [Fintype ι] {n : ℕ} {q : ι → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) :
    HasSum (fun a : Fin n → ι → ℕ => ∏ t, ∏ i, geometricOccupationWeight (q i) (a t i)) 1 := by
  let e := (Fintype.equivFin (Fin n × ι)).symm
  let E : (Fin (Fintype.card (Fin n × ι)) → ℕ) ≃ (Fin n → ι → ℕ) :=
    (Equiv.arrowCongr e (Equiv.refl ℕ)).trans (Equiv.curry (Fin n) ι ℕ)
  rw [← E.hasSum_iff]
  convert hasSum_geometricProductWeight (q := fun j => q (e j).2) (fun j => hq (e j).2) using 1
  funext a
  dsimp only [Function.comp_apply]
  rw [geometricProductWeight, ← Fintype.prod_prod_type']
  rw [← e.prod_comp (fun z : Fin n × ι => geometricOccupationWeight (q z.2) (E a z.1 z.2))]
  simp [E]

/-- The independent comparison is normalized on all natural occupation
matrices, including matrices with unbounded total debit. -/
theorem hasSum_frozenBlockWeight (g : Gates F d) (hs : 0 < spacing s)
    {start n : ℕ} (hstart : 0 < start) : HasSum (frozenBlockWeight g start (n := n)) 1 :=
  hasSum_matrixWeight fun i =>
    ⟨(frozenBinRatio_pos_lt_one g hs hstart i).1.le, (frozenBinRatio_pos_lt_one g hs hstart i).2⟩

/-- Event probability on the full frozen count alphabet. -/
def frozenBlockProbability (g : Gates F d) (start : ℕ) {n : ℕ}
    (event : (Fin n → (g.slots.I start) → ℕ) → Prop) : ℝ :=
  ∑' a, if event a then frozenBlockWeight g start a else 0

private theorem product_split_bin {ι M : Type*} [Fintype ι] [CommMonoid M]
    (j : ι) [Fintype { i : ι // i ≠ j }] (f : ι → M) :
    f j * (∏ i : { i : ι // i ≠ j }, f i.val) = ∏ i, f i := by
  have hsub := Finset.prod_subtype (p := fun i : ι => i ≠ j) (F := inferInstance)
    (Finset.univ.erase j) (by simp) f
  rw [← hsub, mul_comm]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ j)

private theorem sum_split_bin {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (j : ι) [Fintype { i : ι // i ≠ j }] (f : ι → M) :
    f j + (∑ i : { i : ι // i ≠ j }, f i.val) = ∑ i, f i := by
  have hsub := Finset.sum_subtype (p := fun i : ι => i ≠ j) (F := inferInstance)
    (Finset.univ.erase j) (by simp) f
  rw [← hsub, add_comm]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ j)

private theorem meanParameter_geometricMean {q : ℝ} (hq : q < 1) :
    meanParameter (q / (1 - q)) = q := by
  unfold meanParameter
  have h : 1 - q ≠ 0 := (sub_pos.mpr hq).ne'
  rw [show 1 + q / (1 - q) = 1 / (1 - q) by field_simp; ring]
  field_simp

/-- Condition on every bin except the selected bin in all slots. The interval
bound is uniform in the independent external shift and keeps the other bins'
full count laws. -/
theorem frozenBlockScore_interval_le (g : Gates F d) (hs : 0 < spacing s)
    {start n : ℕ} (hstart : 0 < start) (hn : 0 < n) (j : g.slots.I start)
    {μlo μhi slopeMin left right : ℝ} (hμlo : 0 < μlo)
    (hmean : frozenBinRatio g start j / (1 - frozenBinRatio g start j) ∈ Icc μlo μhi)
    (hslopeMin : 0 < slopeMin) (hslope : slopeMin ≤ |frozenBinSlope g start j|)
    (hinterval : left ≤ right) (shift : ℝ) :
    frozenBlockProbability g start (n := n) (fun a => frozenBlockScore g start shift a ∈ Icc left right) ≤
      ((right - left) / slopeMin + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ)) := by
  let I := ↥(g.slots.I start)
  let J := { i : I // i ≠ j }
  let X := Fin n → ℕ
  let Y := Fin n → J → ℕ
  let E₀ : (Fin n → I → ℕ) ≃ X × Y :=
    (Equiv.piCongrRight (fun _ : Fin n => Equiv.funSplitAt j ℕ)).trans
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ℕ) (fun _ => J → ℕ))
  let E : Y × X ≃ (Fin n → I → ℕ) := (Equiv.prodComm Y X).trans E₀.symm
  let q := frozenBinRatio g start
  let μ := q j / (1 - q j)
  let c := frozenBinSlope g start
  let Q (y : Y) := ∏ t, ∏ i : J, geometricOccupationWeight (q i.val) (y t i)
  let offset (y : Y) := frozenBlockOffset g start n shift + ∑ t, ∑ i : J, c i.val * (y t i : ℝ)
  let B := ((right - left) / slopeMin + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ))
  let f (a : Fin n → I → ℕ) :=
    @ite ℝ (frozenBlockScore g start shift a ∈ Icc left right)
      (Classical.propDecidable _) (frozenBlockWeight g start a) 0
  have hq (i : I) := frozenBinRatio_pos_lt_one g hs hstart i
  have hq' (i : I) : q i ∈ Ico (0 : ℝ) 1 := ⟨(hq i).1.le, (hq i).2⟩
  have hQ : HasSum Q 1 := hasSum_matrixWeight fun i : J => hq' i.val
  have hQ₀ (y : Y) : 0 ≤ Q y :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hq' i.val).2.le) (pow_nonneg (hq' i.val).1 _)
  have hqμ : meanParameter μ = q j := meanParameter_geometricMean (hq j).2
  have hsel (p : Y × X) (t : Fin n) : E p t j = p.2 t := by
    have h := congrArg (fun z : X × Y => z.1 t) (E₀.apply_symm_apply (p.2, p.1))
    exact h
  have hother (p : Y × X) (t : Fin n) (i : J) : E p t i.val = p.1 t i := by
    have h := congrArg (fun z : X × Y => z.2 t i) (E₀.apply_symm_apply (p.2, p.1))
    exact h
  have hweight (p : Y × X) : frozenBlockWeight g start (E p) = Q p.1 * blockWeight μ p.2 := by
    unfold frozenBlockWeight Q blockWeight geometricProductWeight
    change (∏ t, ∏ i, geometricOccupationWeight (q i) (E p t i)) =
      (∏ t, ∏ i : J, geometricOccupationWeight (q i.val) (p.1 t i)) *
        ∏ t, geometricOccupationWeight (meanParameter μ) (p.2 t)
    have hrow (t : Fin n) : (∏ i : I, geometricOccupationWeight (q i) (E p t i)) =
        geometricOccupationWeight (q j) (p.2 t) *
          ∏ i : J, geometricOccupationWeight (q i.val) (p.1 t i) := by
      rw [← @product_split_bin I ℝ _ _ j (inferInstanceAs (Fintype J))
        (fun i : I => geometricOccupationWeight (q i) (E p t i))]
      simp only [hsel, hother]
      refine congrArg (fun bins : Finset J => geometricOccupationWeight (q j) (p.2 t) *
          ∏ i ∈ bins, geometricOccupationWeight (q i.val) (p.1 t i)) ?_
      exact congrArg (@Finset.univ J) (Subsingleton.elim _ _)
    calc
      _ = ∏ t, (geometricOccupationWeight (q j) (p.2 t) *
          ∏ i : J, geometricOccupationWeight (q i.val) (p.1 t i)) :=
        Finset.prod_congr rfl fun t _ => hrow t
      _ = _ := by rw [Finset.prod_mul_distrib, hqμ, mul_comm]
  have hscore (p : Y × X) :
      frozenBlockScore g start shift (E p) = offset p.1 + c j * ∑ t, (p.2 t : ℝ) := by
    rw [frozenBlockScore_eq_affine g hs hstart]
    change frozenBlockOffset g start n shift + (∑ t, ∑ i, c i * (E p t i : ℝ)) = _
    have hrow (t : Fin n) : (∑ i : I, c i * (E p t i : ℝ)) =
        c j * (p.2 t : ℝ) + ∑ i : J, c i.val * (p.1 t i : ℝ) := by
      rw [← @sum_split_bin I ℝ _ _ j (inferInstanceAs (Fintype J))
        (fun i : I => c i * (E p t i : ℝ))]
      simp only [hsel, hother]
      refine congrArg (fun bins : Finset J => c j * (p.2 t : ℝ) +
          ∑ i ∈ bins, c i.val * (p.1 t i : ℝ)) ?_
      exact congrArg (@Finset.univ J) (Subsingleton.elim _ _)
    calc
      _ = frozenBlockOffset g start n shift +
          ∑ t, (c j * (p.2 t : ℝ) + ∑ i : J, c i.val * (p.1 t i : ℝ)) :=
        congrArg _ (Finset.sum_congr rfl fun t _ => hrow t)
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, offset]
        abel
  have hweight₀ (a : Fin n → I → ℕ) : 0 ≤ frozenBlockWeight g start a :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hq' i).2.le) (pow_nonneg (hq' i).1 _)
  have hf₀ (a : Fin n → I → ℕ) : 0 ≤ f a := by
    unfold f
    split_ifs <;> first | exact hweight₀ a | exact le_rfl
  have hfle (a : Fin n → I → ℕ) : f a ≤ frozenBlockWeight g start a := by
    unfold f
    split_ifs <;> first | exact hweight₀ a | exact le_rfl
  have hfs := Summable.of_nonneg_of_le hf₀ hfle (hasSum_frozenBlockWeight g hs (n := n) hstart).summable
  have hsE : Summable (fun p => f (E p)) := E.summable_iff.mpr hfs
  have hinner (y : Y) : (∑' x, f (E (y, x))) ≤ Q y * B := by
    have hfun : (fun x : X => f (E (y, x))) = fun x =>
        Q y * @ite ℝ (offset y + c j * (∑ t, (x t : ℝ)) ∈ Icc left right)
          (Classical.propDecidable _) (blockWeight μ x) 0 := by
      funext x
      unfold f
      rw [hscore, hweight, mul_ite, mul_zero]
    rw [hfun, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      (block_affine_interval_le hn hμlo hmean hslopeMin hslope hinterval (offset := offset y)) (hQ₀ y)
  unfold frozenBlockProbability
  change (∑' a, f a) ≤ B
  rw [← E.tsum_eq f, hsE.tsum_prod]
  calc
    _ ≤ ∑' y, Q y * B := Summable.tsum_le_tsum hinner ((hsE.hasSum.prod_fiberwise fun y => (hsE.prod_factor y).hasSum).summable)
      (hQ.summable.mul_right B)
    _ = B := by rw [tsum_mul_right, hQ.tsum_eq, one_mul]
end QG.Scalar.Microscopic.MainWordAffineWindow
