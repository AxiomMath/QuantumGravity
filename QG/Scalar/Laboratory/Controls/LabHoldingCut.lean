import QG.Scalar.Laboratory.Controls.LabTerminalChecksProof

/-! The physical holding cut on the original field-and-flag split. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition Witness
open private keep keep_eq from QG.Scalar.Laboratory.Controls.LabTerminalLocality

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} (T : OscFrame w ι)

private theorem holding_vacancy_projection (R : Rails ι) {P : Op x.H}
    (hP : T.check {a | ∀ t b, a (R t b) = 0} P) : IsStarProjection P := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · apply onTotal (labColumnTotal T.toColumns)
    rintro ⟨a, v⟩
    change P (P (T.V a v)) = P (T.V a v)
    rw [hP a v]
    split_ifs with ha
    · exact (hP a v).trans (ite_eq_left ha)
    · exact map_zero P
  · apply onTotal (labColumnTotal T.toColumns)
    rintro ⟨b, v⟩
    apply eqByTotal (labColumnTotal T.toColumns)
    rintro ⟨a, u⟩
    change ⟪T.V a u, P.adjoint (T.V b v)⟫_ℂ = ⟪T.V a u, P (T.V b v)⟫_ℂ
    rw [adjoint_inner_right, hP a u, hP b v]
    by_cases hab : a = b
    · subst b
      split_ifs <;> simp
    · split_ifs <;> simp [T.orthogonal _ _ hab]

private theorem holding_vacancy_commutes (R : Rails ι) {P B : Op x.H}
    (hP : T.check {a | ∀ t b, a (R t b) = 0} P)
    (hB : ∀ i ∈ range (Function.uncurry R),
      (∀ s : ℝ, Commute B (unitaryOp (w.W (s • T.q i)))) ∧
      (∀ s : ℝ, Commute B (unitaryOp (w.W (s • T.p i))))) :
    Commute B P := by
  apply Commute.symm
  let I := Finset.univ.image (Function.uncurry R)
  have hI (i : ι) : i ∈ I ↔ i ∈ range (Function.uncurry R) := by
    simp [I, Set.mem_range]
  have hZero (a : ι → ℕ) : (∀ i ∈ I, keep I a i = 0) ↔ a ∈ {a | ∀ t b, a (R t b) = 0} := by
    constructor
    · intro h t b
      have hi := (hI (R t b)).mpr ⟨(t,b), rfl⟩
      simpa only [keep, ite_eq_left hi] using h (R t b) hi
    · intro h i hi
      obtain ⟨⟨t, b⟩, rfl⟩ := (hI i).mp hi
      rw [keep, ite_eq_left hi]
      exact h t b
  apply labAddressedMatrix_commutes T P B I (fun i hi => hB i ((hI i).mp hi))
    (fun a b => if a = b ∧ ∀ i ∈ I, b i = 0 then 1 else 0)
  intro a b u v
  change _ = if (∀ i ∉ I, a i = b i) then
    (if keep I a = keep I b ∧ ∀ i ∈ I, keep I b i = 0 then 1 else 0) * ⟪u,v⟫_ℂ else 0
  rw [hP b v]
  simp only [hZero]
  by_cases hab : a = b
  · subst a
    rw [ite_eq_left (fun _ _ => rfl)]
    simp only [true_and]
    split_ifs <;> simp [LinearIsometry.inner_map_map]
  · have hOrth := T.orthogonal a b hab u v
    by_cases hOff : ∀ i ∉ I, a i = b i
    · have hKeep : keep I a ≠ keep I b := fun he => hab (funext fun i => by
        by_cases hi : i ∈ I
        · exact keep_eq.mp he i hi
        · exact hOff i hi)
      rw [ite_eq_left hOff]
      simp only [hKeep, false_and, ite_false, zero_mul]
      split_ifs
      · exact hOrth
      · exact inner_zero_right _
    · rw [ite_eq_right hOff]
      split_ifs
      · exact hOrth
      · exact inner_zero_right _

private theorem holding_axis_lines (R : Rails ι) (B : Op x.H)
    (hB : B ∈ commutant ({X : Op x.H | ∃ i ∈ range (Function.uncurry R),
      ∃ a b : ℝ, X = unitaryOp (w.W (a • T.q i + b • T.p i))} ∪
      (fun X : Op x.H => X.adjoint) '' {X : Op x.H | ∃ i ∈ range (Function.uncurry R),
        ∃ a b : ℝ, X = unitaryOp (w.W (a • T.q i + b • T.p i))})) :
    ∀ i ∈ range (Function.uncurry R),
      (∀ s : ℝ, Commute B (unitaryOp (w.W (s • T.q i)))) ∧
      (∀ s : ℝ, Commute B (unitaryOp (w.W (s • T.p i)))) := by
  intro i hi
  constructor <;> intro s <;> apply hB _ <;> apply Or.inl
  · exact ⟨i, hi, s, 0, by rw [zero_smul, add_zero]⟩
  · exact ⟨i, hi, 0, s, by rw [zero_smul, zero_add]⟩

/-- The actual four-rail vacancy projection belongs to the physical
oscillator algebra of precisely those rails. -/
theorem labHoldingVacancy_mem_axes (R : Rails ι) {P : Op x.H}
    (hP : T.check {a | ∀ t b, a (R t b) = 0} P) :
    P ∈ T.axes (range (Function.uncurry R)) := by
  intro B hB
  exact (holding_vacancy_commutes T R hP (holding_axis_lines T R B hB)).symm

def labHoldingFieldWriter (R : Rails ι) (hR : live R) (P : Op x.H) (l : Lab.Letter) : Op x.H :=
  (labPressedWriter T.toColumns R hR l).toContinuousLinearMap * P

/-- The original parity writer restricted to vacancy belongs to the
physical oscillator algebra of its addressed rails. -/
theorem labHoldingWriter_mem_axes (R : Rails ι) (hR : live R) {P : Op x.H}
    (hP : T.check {a | ∀ t b, a (R t b) = 0} P) (l : Lab.Letter) :
    labHoldingFieldWriter T R hR P l ∈ T.axes (range (Function.uncurry R)) := by
  intro B hB
  have hLine := holding_axis_lines T R B hB
  exact ((labPressedWriter_commutes T B R hR hLine l).mul_right
    (holding_vacancy_commutes T R hP hLine)).symm

private theorem holding_pressed_gram (R : Rails ι) (hR : live R) (l m : Lab.Letter) :
    (labPressedWriter T.toColumns R hR l).toContinuousLinearMap.adjoint *
      (labPressedWriter T.toColumns R hR m).toContinuousLinearMap =
      if l = m then 1 else 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [mul_apply_eq_comp, adjoint_inner_right]
  by_cases hlm : l = m
  · subst m
    rw [ite_eq_left rfl, one_apply_eq_self]
    exact (labPressedWriter T.toColumns R hR l).inner_map_map u v
  · rw [ite_eq_right hlm, zero_apply, inner_zero_right]
    exact labPressedWriter_orthogonal T.toColumns R hR hlm u v

private theorem holding_field_gram (R : Rails ι) (hR : live R) {P : Op x.H}
    (hP : T.check {a | ∀ t b, a (R t b) = 0} P) (l m : Lab.Letter) :
    (labHoldingFieldWriter T R hR P l).adjoint * labHoldingFieldWriter T R hR P m =
      if l = m then P else 0 := by
  have hProj := holding_vacancy_projection T R hP
  let L := (labPressedWriter T.toColumns R hR l).toContinuousLinearMap
  let M := (labPressedWriter T.toColumns R hR m).toContinuousLinearMap
  change star (L * P) * (M * P) = _
  have hGram : L.adjoint * M = if l = m then 1 else 0 := holding_pressed_gram T R hR l m
  rw [star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    hProj.isSelfAdjoint.adjoint_eq, mul_assoc P, ← mul_assoc L.adjoint, hGram]
  by_cases hlm : l = m
  · rw [ite_eq_left hlm, ite_eq_left hlm, one_mul, hProj.isIdempotentElem.eq]
  · rw [ite_eq_right hlm, ite_eq_right hlm, zero_mul, mul_zero]

private theorem holding_left_mul {H K E : Hilbert} (J : Split H K E) (B C : Op H) :
    J.left.pull (B * C) = J.left.pull B * J.left.pull C := by
  apply onTotal (pairTotal J)
  rintro ⟨v, f⟩
  simp only [mul_apply_eq_comp, J.first]

theorem labHoldingCutVacancy_projection {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) {P : Op x.H} (hP : T.check {a | ∀ t b, a (R t b) = 0} P) :
    IsStarProjection (J.left.pull P) := by
  have hProj := holding_vacancy_projection T R hP
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · change J.left.pull P * J.left.pull P = J.left.pull P
    rw [← holding_left_mul, hProj.isIdempotentElem.eq]
  · rw [← pullAdjoint, hProj.isSelfAdjoint.adjoint_eq]

/-- The restricted holding writer acts on the original field leg and
keeps every flag coordinate. -/
def labHoldingCutWriter {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) (P : Op x.H) (l : Lab.Letter) : Op E :=
  J.left.pull (labHoldingFieldWriter T R hR P l)

/-- The holding matrix-product identity on the whole joint space. -/
theorem labHoldingCutWriter_gram {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) {P : Op x.H} (hP : T.check {a | ∀ t b, a (R t b) = 0} P)
    (l m : Lab.Letter) :
    (labHoldingCutWriter T J R hR P l).adjoint * labHoldingCutWriter T J R hR P m =
      if l = m then J.left.pull P else 0 := by
  rw [labHoldingCutWriter, labHoldingCutWriter, ← pullAdjoint, ← holding_left_mul, holding_field_gram T R hR hP]
  split_ifs <;> simp

theorem labHoldingCutWriter_apply {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) {P : Op x.H} (l : Lab.Letter)
    (v : x.H.E) (f : (Register Flag).E) (hv : P v = v) :
    labHoldingCutWriter T J R hR P l (J.pair v f) =
      J.pair (labPressedWriter T.toColumns R hR l v) f := by
  rw [labHoldingCutWriter, J.first]
  change J.pair (labPressedWriter T.toColumns R hR l (P v)) f = _
  rw [hv]

/-- The zero letter is the original holding vacancy projection. -/
theorem labHoldingCutWriter_zero {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) {P : Op x.H} (hP : T.check {a | ∀ t b, a (R t b) = 0} P) :
    labHoldingCutWriter T J R hR P (0, 0) = J.left.pull P := by
  unfold labHoldingCutWriter
  congr 1
  apply onTotal (labColumnTotal T.toColumns)
  rintro ⟨a, v⟩
  change labPressedWriter T.toColumns R hR (0, 0) (P (T.V a v)) = P (T.V a v)
  rw [hP]
  split_ifs with ha
  · have hOcc : pressed R (0, 0) a = a := by
      funext i
      by_cases hi : i ∈ range (Function.uncurry R)
      · obtain ⟨⟨t, b⟩, rfl⟩ := hi
        change pressed R (0, 0) a (R t b) = a (R t b)
        have hz : a (R t b) = 0 := ha t b
        have hb : bits (0, 0) t b = 0 := by cases t <;> cases b <;> decide
        rw [labPressed_apply_rail R hR, hz, hb, mul_zero, add_zero]
      · exact labPressed_apply_off_rails R (0, 0) a hi
    rw [labPressedWriter_apply, hOcc]
  · exact map_zero _

/-- A matrix unit between two written words, on the original holding split. -/
def labHoldingCutMatrixUnit {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) (P : Op x.H) (l m : Lab.Letter) : Op E :=
  labHoldingCutWriter T J R hR P l * (labHoldingCutWriter T J R hR P m).adjoint

theorem labHoldingCutMatrixUnit_adjoint {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) (P : Op x.H) (l m : Lab.Letter) :
    (labHoldingCutMatrixUnit T J R hR P l m).adjoint = labHoldingCutMatrixUnit T J R hR P m l := by
  unfold labHoldingCutMatrixUnit
  rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, adjoint_adjoint]

theorem labHoldingCutMatrixUnit_mul {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) {P : Op x.H} (hP : T.check {a | ∀ t b, a (R t b) = 0} P)
    (l m i j : Lab.Letter) :
    labHoldingCutMatrixUnit T J R hR P l m * labHoldingCutMatrixUnit T J R hR P i j =
      if m = i then labHoldingCutMatrixUnit T J R hR P l j else 0 := by
  let F := labHoldingCutWriter T J R hR P
  let Q := J.left.pull P
  have hSupport : F l * Q = F l := by
    change J.left.pull (labHoldingFieldWriter T R hR P l) * J.left.pull P =
      J.left.pull (labHoldingFieldWriter T R hR P l)
    rw [← holding_left_mul, labHoldingFieldWriter, mul_assoc,
      (holding_vacancy_projection T R hP).isIdempotentElem.eq]
  change (F l * (F m).adjoint) * (F i * (F j).adjoint) =
    if m = i then F l * (F j).adjoint else 0
  calc
    _ = (F l * ((F m).adjoint * F i)) * (F j).adjoint := by simp only [mul_assoc]
    _ = _ := by
      rw [show (F m).adjoint * F i = if m = i then Q else 0 from labHoldingCutWriter_gram T J R hR hP m i]
      split_ifs <;> simp [hSupport]

/-- Disjoint spatial support of the holding rails and the read region
gives exact commutation after lifting to the original joint split. -/
theorem labHoldingCutWriter_commutes {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) {P : Op x.H} (hP : T.check {a | ∀ t b, a (R t b) = 0} P)
    {d : ℝ} {shapes : ι → Slice} (hT : StationAxes T d shapes) {O A : Set Space3}
    (hHolding : ∀ i ∈ range (Function.uncurry R), SliceSupport (shapes i) O)
    (hDisjoint : Disjoint A O) {B : Op x.H} (hB : B ∈ supportedLabels x A) (l : Lab.Letter) :
    Commute (J.left.pull B) (labHoldingCutWriter T J R hR P l) := by
  have hW : labHoldingFieldWriter T R hR P l ∈ supportedLabels x O :=
    stationAxes_local hT hHolding (labHoldingWriter_mem_axes T R hR hP l)
  have h := supportedLabels_commute x hDisjoint hB _ hW
  change J.left.pull B * J.left.pull (labHoldingFieldWriter T R hR P l) =
    J.left.pull (labHoldingFieldWriter T R hR P l) * J.left.pull B
  rw [← holding_left_mul, ← holding_left_mul, h.eq]

/-- The same commutation holds with every flag test attached to the read. -/
theorem labHoldingCutWriter_commutes_product {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) {P : Op x.H} (hP : T.check {a | ∀ t b, a (R t b) = 0} P)
    {d : ℝ} {shapes : ι → Slice} (hT : StationAxes T d shapes) {O A : Set Space3}
    (hHolding : ∀ i ∈ range (Function.uncurry R), SliceSupport (shapes i) O)
    (hDisjoint : Disjoint A O) {B : Op x.H} (hB : B ∈ supportedLabels x A)
    (C : Op (Register Flag)) (l : Lab.Letter) :
    Commute (J.left.pull B * J.right.pull C) (labHoldingCutWriter T J R hR P l) := by
  exact (labHoldingCutWriter_commutes T J R hR hP hT hHolding hDisjoint hB l).mul_left
    (QG.Scalar.Records.split_commute J (labHoldingFieldWriter T R hR P l) C).symm

private theorem holding_generated_adjoint {H : Hilbert} {M : Algebra H} {A : Op H}
    (hA : A ∈ generated M) : A.adjoint ∈ generated M := by
  intro B hB
  have hB' : B.adjoint ∈ commutant (M ∪ (fun C : Op H => C.adjoint) '' M) := by
    intro C hC
    have h : Commute B C.adjoint := by
      rcases hC with hC | ⟨C, hC, rfl⟩
      · exact hB _ (Or.inr ⟨C, hC, rfl⟩)
      · rw [adjoint_adjoint]
        exact hB _ (Or.inl hC)
    exact h.star_left
  exact (hA _ hB').star_left

/-- Disjoint holding writers commute with the generated read algebra
after adjoining the entire original flag algebra. -/
theorem labHoldingCutWriter_commutes_readJoin {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) {P : Op x.H} (hP : T.check {a | ∀ t b, a (R t b) = 0} P)
    {d : ℝ} {shapes : ι → Slice} (hT : StationAxes T d shapes) {O A : Set Space3}
    (hHolding : ∀ i ∈ range (Function.uncurry R), SliceSupport (shapes i) O)
    (hDisjoint : Disjoint A O) {B : Op E}
    (hB : B ∈ generated (J.left.pull '' supportedLabels x A ∪ range J.right.pull))
    (l : Lab.Letter) : Commute B (labHoldingCutWriter T J R hR P l) := by
  have hGen (C : Op E) (hC : C ∈ J.left.pull '' supportedLabels x A ∪ range J.right.pull) :
      Commute (labHoldingCutWriter T J R hR P l) C := by
    rcases hC with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩
    · exact (labHoldingCutWriter_commutes T J R hR hP hT hHolding hDisjoint hC l).symm
    · exact QG.Scalar.Records.split_commute J (labHoldingFieldWriter T R hR P l) C
  apply hB
  rintro C (hC | ⟨C, hC, rfl⟩)
  · exact hGen C hC
  · apply hGen
    rcases hC with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩
    · exact Or.inl ⟨C.adjoint, holding_generated_adjoint hC, pullAdjoint _ _⟩
    · exact Or.inr ⟨C.adjoint, pullAdjoint _ _⟩

/-- Every read observable satisfies the holding-cut matrix identity,
including on the untouched spectators and original flag leg. -/
theorem labHoldingCutWriter_test {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) (hR : live R) {P : Op x.H} (hP : T.check {a | ∀ t b, a (R t b) = 0} P)
    {d : ℝ} {shapes : ι → Slice} (hT : StationAxes T d shapes) {O A : Set Space3}
    (hHolding : ∀ i ∈ range (Function.uncurry R), SliceSupport (shapes i) O)
    (hDisjoint : Disjoint A O) {B : Op x.H} (hB : B ∈ supportedLabels x A) (l m : Lab.Letter) :
    (labHoldingCutWriter T J R hR P l).adjoint * J.left.pull B * labHoldingCutWriter T J R hR P m =
      if l = m then J.left.pull B * J.left.pull P else 0 := by
  rw [mul_assoc, (labHoldingCutWriter_commutes T J R hR hP hT hHolding hDisjoint hB m).eq, ← mul_assoc,
    labHoldingCutWriter_gram T J R hR hP]
  by_cases hlm : l = m
  · rw [ite_eq_left hlm, ite_eq_left hlm]
    have hQ := labHoldingCutWriter_commutes T J R hR hP hT hHolding hDisjoint hB (0, 0)
    rw [labHoldingCutWriter_zero T J R hR hP] at hQ
    exact hQ.eq.symm
  · rw [ite_eq_right hlm, ite_eq_right hlm, zero_mul]

/-- The supplied stock with its original ready flag on the holding split. -/
def labHoldingCutBlank {H E : Hilbert} (J : Split H (Register Flag) E) (σ : State H) : State E where
  vec j := J.pair (σ.vec j) (ket none)
  trace_one := by
    have hf : ‖ket (none : Flag)‖ = 1 := (EuclideanSpace.basisFun Flag ℂ).norm_eq_one _
    simpa only [pairNorm, hf, mul_one] using σ.trace_one

theorem labHoldingCutBlank_reduced {H E : Hilbert} (J : Split H (Register Flag) E) (σ : State H) :
    Reduced J.left.pull (labHoldingCutBlank J σ) σ := by
  intro B
  rw [← (readSum σ B).tsum_eq, ← (readSum (labHoldingCutBlank J σ) (J.left.pull B)).tsum_eq]
  apply tsum_congr
  intro j
  change ⟪σ.vec j, B (σ.vec j)⟫_ℂ =
    ⟪J.pair (σ.vec j) (ket none), J.left.pull B (J.pair (σ.vec j) (ket none))⟫_ℂ
  rw [J.first, J.inner, QG.Scalar.Records.ket_inner, ite_eq_left rfl, mul_one]

theorem labHoldingCutBlank_fixed {E : Hilbert} (J : Split x.H (Register Flag) E)
    (R : Rails ι) {P : Op x.H} (hP : T.check {a | ∀ t b, a (R t b) = 0} P)
    (σ : State x.H) (hStock : ∀ j, P (σ.vec j) = σ.vec j) (j : ℕ) :
    (J.left.pull P).adjoint ((labHoldingCutBlank J σ).vec j) = (labHoldingCutBlank J σ).vec j := by
  rw [(labHoldingCutVacancy_projection T J R hP).isSelfAdjoint.adjoint_eq]
  change J.left.pull P (J.pair (σ.vec j) (ket none)) = J.pair (σ.vec j) (ket none)
  rw [J.first, hStock]

/-- At a supplied disjoint physical holding site, the signed comparison
of the original columns to the vacancy-restricted writers gives privacy
on the exact precontact read ball. -/
theorem labOpening_dated_privacy_of_holding_rails
    (o : Opening T) (s : Program) (S : ℝ) (n : ℕ) (dt δ : ℝ)
    (R : Rails ι) (hR : live R) {P : Op x.H} (hP : T.check {a | ∀ t b, a (R t b) = 0} P)
    (σ : State x.H) (hStock : ∀ j, P (σ.vec j) = σ.vec j)
    {d : ℝ} {shapes : ι → Slice} (hT : StationAxes T d shapes) {O : Set Space3}
    (hHolding : ∀ i ∈ range (Function.uncurry R), SliceSupport (shapes i) O)
    (hDisjoint : Disjoint (Metric.ball (c.length • readPoint s S) (cell S n * c.length)) O)
    (V : Iso o.joint o.joint)
    (hV : ∀ u f, V (o.split.pair u f) = o.split.pair (x.wait (dt * c.length) u) f)
    (hδ : 2 * Real.sqrt (∑ l : Lab.Letter, ∑' j,
      ‖V (o.supply.enter l (o.supply.stock.vec j)) -
        o.split.pair (labPressedWriter T.toColumns R hR l (σ.vec j)) (ket none)‖ ^ 2) ≤ δ) :
    RestrictedPrivacy (o.localOutput dt)
      (supportedLabels x (Metric.ball (c.length • readPoint s S) (cell S n * c.length))) δ allowed := by
  refine labOpening_dated_privacy_of_holdingCut o s S n dt δ V hV (labHoldingCutBlank o.split σ)
    (labHoldingCutWriter T o.split R hR P) (o.split.left.pull P)
    (labHoldingCutWriter_gram T o.split R hR hP) (labHoldingCutBlank_fixed T o.split R hP σ hStock)
    (fun B hB l => labHoldingCutWriter_commutes T o.split R hR hP hT hHolding hDisjoint hB l) ?_
  have hColumn (l : Lab.Letter) (j : ℕ) :
      labHoldingCutWriter T o.split R hR P l ((labHoldingCutBlank o.split σ).vec j) =
        o.split.pair (labPressedWriter T.toColumns R hR l (σ.vec j)) (ket none) :=
    labHoldingCutWriter_apply T o.split R hR l _ _ (hStock j)
  simpa only [hColumn] using hδ

end QG.Scalar.Laboratory
