import QG.Scalar.Laboratory.Controls.LabAngleOpening
import QG.Scalar.Laboratory.Controls.LabOrdinarySpectator
import QG.Scalar.Measurements.Survey.Apparatus.StationFrame
import QG.Canonical.Calibrations

/-! Locality of the original retained-flag opening on the full physical carrier. -/

noncomputable section

open Set ContinuousLinearMap MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition Witness
open private labGraph_map from QG.Scalar.Laboratory.Controls.LabOrdinarySpectator
open private mem_generated_of_mem adjoint_commute_left from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
open private labOpeningAngle_trig_boundedBorel from QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
variable (T : OscFrame w ι)

private def matrixEntry (B : Op x.H) (n m : ι → ℕ) (u v : T.rem.E) :=
  ⟪T.V n u, B (T.V m v)⟫_ℂ

private theorem matrix_ladders (B : Op x.H) (i : ι)
    (hq : ∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i))))
    (hp : ∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i))))
    (n m : ι → ℕ) (u v : T.rem.E) :
    (↑(Real.sqrt ((n i : ℝ) + 1)) * matrixEntry T B (changeNumber n i (n i + 1)) m u v =
      ↑(Real.sqrt (m i)) * matrixEntry T B n (changeNumber m i (m i - 1)) u v) ∧
    (↑(Real.sqrt (n i)) * matrixEntry T B (changeNumber n i (n i - 1)) m u v =
      ↑(Real.sqrt ((m i : ℝ) + 1)) * matrixEntry T B n (changeNumber m i (m i + 1)) u v) := by
  obtain ⟨hqn, hpn⟩ := T.numbers i n u
  obtain ⟨hqm, hpm⟩ := T.numbers i m v
  have eqQ := QG.Spectral.symmetricPair (realSymmetric (w.Φ (T.q i)) measurable_id)
    hqn (labGraph_map (w.physical _ (T.skew.1 i).1) B hq hqm)
  have eqP := QG.Spectral.symmetricPair (realSymmetric (w.Φ (T.p i)) measurable_id)
    hpn (labGraph_map (w.physical _ (T.skew.1 i).2) B hp hpm)
  simp only [← Complex.coe_smul, map_smul, map_add, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, Complex.conj_ofReal] at eqQ
  simp only [← Complex.coe_smul, map_smul, map_sub, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, Complex.conj_ofReal, map_div₀, Complex.conj_I] at eqP
  let a := ((Real.sqrt 2 : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hQ := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ))))) eqQ
  change (-Complex.I / a) * (_ - _) = (Complex.I / a) * (_ - _) at eqP
  rw [neg_div, neg_mul] at eqP
  have hP := mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero ha)
    (by simpa only [mul_neg] using eqP : (Complex.I / a) * -(_ - _) = (Complex.I / a) * (_ - _))
  dsimp only [matrixEntry]
  constructor
  · linear_combination (hQ - hP) / 2
  · linear_combination (hQ + hP) / 2

@[simp] private theorem changeNumber_same (n : ι → ℕ) (i : ι) (k : ℕ) :
    changeNumber n i k i = k :=
  @Function.update_self ι (fun _ => ℕ) (Classical.decEq _) i k n

private theorem changeNumber_other (n : ι → ℕ) {i j : ι} (k : ℕ) (h : j ≠ i) :
    changeNumber n i k j = n j :=
  @Function.update_of_ne ι (fun _ => ℕ) (Classical.decEq _) j i h k n

@[simp] private theorem changeNumber_id (n : ι → ℕ) (i : ι) :
    changeNumber n i (n i) = n :=
  @Function.update_eq_self _ _ (Classical.decEq _) i n

@[simp] private theorem changeNumber_twice (n : ι → ℕ) (i : ι) (k l : ℕ) :
    changeNumber (changeNumber n i k) i l = changeNumber n i l := by
  let _ : DecidableEq ι := Classical.decEq _
  exact Function.update_idem ..

private theorem matrix_axis (B : Op x.H) (i : ι)
    (hq : ∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i))))
    (hp : ∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i))))
    (n m : ι → ℕ) (u v : T.rem.E) :
    matrixEntry T B n m u v = if n i = m i then
      matrixEntry T B (changeNumber n i 0) (changeNumber m i 0) u v else 0 := by
  let F (k l : ℕ) := matrixEntry T B (changeNumber n i k) (changeNumber m i l) u v
  have hstep (k l : ℕ) :
      (↑(Real.sqrt ((k : ℝ) + 1)) : ℂ) * F (k + 1) l =
      ↑(Real.sqrt (l : ℝ)) * F k (l - 1) := by
    simpa only [F, changeNumber_same, changeNumber_twice] using
      (matrix_ladders T B i hq hp (changeNumber n i k) (changeNumber m i l) u v).1
  have hzero (l : ℕ) : F 0 (l + 1) = 0 := by
    have h := (matrix_ladders T B i hq hp (changeNumber n i 0) (changeNumber m i l) u v).2
    simp only [changeNumber_same, changeNumber_twice, Nat.cast_zero, Real.sqrt_zero,
      Complex.ofReal_zero, zero_mul] at h
    change 0 = ↑(Real.sqrt ((l : ℝ) + 1)) * F 0 (l + 1) at h
    have hz : (↑(Real.sqrt ((l : ℝ) + 1)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    exact (mul_eq_zero.mp h.symm).resolve_left hz
  have hF (k l : ℕ) : F k l = if k = l then F 0 0 else 0 := by
    induction k generalizing l with
    | zero =>
      cases l with
      | zero => simp
      | succ l => simpa using hzero l
    | succ k ih =>
      have hz : (↑(Real.sqrt ((k : ℝ) + 1)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
      cases l with
      | zero =>
        have h := hstep k 0
        simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul] at h
        simp only [Nat.succ_ne_zero, ite_false]
        exact (mul_eq_zero.mp h).resolve_left hz
      | succ l =>
        change F (k + 1) (l + 1) = if k + 1 = l + 1 then F 0 0 else 0
        have h := hstep k (l + 1)
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
        by_cases he : k = l
        · subst l
          simpa only [ih k, ite_true] using mul_left_cancel₀ hz h
        · rw [ih l, ite_eq_right he, mul_zero] at h
          rw [ite_eq_right (Nat.succ_inj.not.mpr he)]
          exact (mul_eq_zero.mp h).resolve_left hz
  simpa only [F, changeNumber_id] using hF (n i) (m i)

private def clear (I : Finset ι) (n : ι → ℕ) : ι → ℕ :=
  fun i => if i ∈ I then 0 else n i

private theorem clear_insert {I : Finset ι} (i : ι) (n : ι → ℕ) :
    clear I (changeNumber n i 0) = clear (insert i I) n := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [clear]
  · simp [clear, hji, changeNumber_other _ 0 hji]

private theorem matrix_clear (B : Op x.H) (I : Finset ι)
    (hc : ∀ i ∈ I, (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i)))))
    (n m : ι → ℕ) (u v : T.rem.E) :
    matrixEntry T B n m u v =
      if ∀ i ∈ I, n i = m i then matrixEntry T B (clear I n) (clear I m) u v else 0 := by
  induction I using Finset.induction_on generalizing n m with
  | empty =>
    have h (a : ι → ℕ) : clear ∅ a = a := by funext j; simp [clear]
    simp [h]
  | @insert i I hi ih =>
    have hsmall := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have haxis := hc i (Finset.mem_insert_self i I)
    rw [matrix_axis T B i haxis.1 haxis.2 n m u v]
    by_cases he : n i = m i
    · rw [ite_eq_left he, ih hsmall, clear_insert, clear_insert]
      have heq :
          (∀ j ∈ I, changeNumber n i 0 j = changeNumber m i 0 j) ↔
          ∀ j ∈ insert i I, n j = m j := by
        simp only [Finset.mem_insert, forall_eq_or_imp, he, true_and]
        exact forall₂_congr fun j hj => by
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [changeNumber_other _ 0 hji, changeNumber_other _ 0 hji]
      exact if_congr heq rfl rfl
    · rw [ite_eq_right he, ite_eq_right (fun h => he (h i (Finset.mem_insert_self i I)))]

/-- A writer which recodes each addressed occupation independently commutes with
operators commuting with the physical position and momentum lines on those modes. -/
theorem labOccupationWriter_commutes (B : Op x.H) (I : Finset ι)
    (hc : ∀ i ∈ I, (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i)))))
    (κ : ι → ℕ → ℕ) (hκ : ∀ i ∈ I, Function.Injective (κ i))
    (hoff : ∀ i ∉ I, ∀ k, κ i k = k)
    (V : Iso x.H x.H) (hV : ∀ a v, V (T.V a v) = T.V (fun i => κ i (a i)) v) :
    Commute B V.toContinuousLinearMap := by
  let η (a : ι → ℕ) (i : ι) := κ i (a i)
  have hclear (a : ι → ℕ) : clear I (η a) = clear I a := by
    funext i
    by_cases hi : i ∈ I
    · simp [clear, hi]
    · simp [clear, η, hi, hoff i hi]
  apply onTotal (labColumnTotal T.toColumns)
  rintro ⟨m, v⟩
  change B (V (T.V m v)) = V (B (T.V m v))
  apply eqByTotal (labColumnTotal T.toColumns)
  rintro ⟨n, u⟩
  change ⟪T.V n u, B (V (T.V m v))⟫_ℂ =
    ⟪T.V n u, V.toContinuousLinearMap (B (T.V m v))⟫_ℂ
  rw [← V.toContinuousLinearMap.adjoint_inner_left]
  have hw (a : ι → ℕ) (z : T.rem.E) : V (T.V a z) = T.V (η a) z := hV a z
  rw [hw m v]
  by_cases hn : n ∈ range η
  · obtain ⟨a, rfl⟩ := hn
    rw [← hw a u, adjointIso, hw a u]
    change matrixEntry T B (η a) (η m) u v = matrixEntry T B a m u v
    rw [matrix_clear T B I hc, matrix_clear T B I hc a m, hclear, hclear]
    exact if_congr ⟨fun h i hi => hκ i hi (h i hi),
      fun h i hi => congrArg (κ i) (h i hi)⟩ rfl rfl
  · have hadj : V.toContinuousLinearMap.adjoint (T.V n u) = 0 := by
      apply eqByTotal (labColumnTotal T.toColumns)
      rintro ⟨a, z⟩
      change ⟪T.V a z, V.toContinuousLinearMap.adjoint (T.V n u)⟫_ℂ = ⟪T.V a z, 0⟫_ℂ
      rw [adjoint_inner_right, inner_zero_right]
      change ⟪V (T.V a z), T.V n u⟫_ℂ = 0
      rw [hw]
      exact T.orthogonal _ _ (fun h => hn ⟨a, h⟩) z u
    rw [hadj, inner_zero_left]
    change matrixEntry T B n (η m) u v = 0
    rw [matrix_clear T B I hc, ite_eq_right]
    intro he
    apply hn
    refine ⟨fun i => if i ∈ I then m i else n i, funext fun i => ?_⟩
    by_cases hi : i ∈ I
    · simpa [η, hi] using (he i hi).symm
    · simp [η, hi, hoff i hi]

/-- The physical parity writer is local to the four rails it changes. -/
theorem labPressedWriter_commutes (B : Op x.H) (R : Rails ι) (hR : live R)
    (hc : ∀ i ∈ range (Function.uncurry R),
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i))))) (l : Lab.Letter) :
    Commute B (labPressedWriter T.toColumns R hR l).toContinuousLinearMap := by
  let I : Finset ι := Finset.univ.image (Function.uncurry R)
  have hmem (i : ι) : i ∈ I ↔ i ∈ range (Function.uncurry R) := by
    simp [I, Finset.mem_image, Set.mem_range]
  let κ (i : ι) (k : ℕ) := pressed R l (fun _ => k) i
  apply labOccupationWriter_commutes T B I (fun i hi => hc i ((hmem i).mp hi)) κ
  · intro i hi
    obtain ⟨⟨t, b⟩, rfl⟩ := (hmem i).mp hi
    intro a d he
    change pressed R l (fun _ => a) (R t b) = pressed R l (fun _ => d) (R t b) at he
    rw [labPressed_apply_rail R hR, labPressed_apply_rail R hR] at he
    omega
  · intro i hi k
    exact labPressed_apply_off_rails R l _ (fun h => hi ((hmem i).mpr h))
  · intro a v
    rw [labPressedWriter_apply]
    rfl

variable {T} {L : Pilot ι}

/-- The full bounded dial calculus commutes with an arbitrary bounded operator
which commutes with the position lines of the actual pilot modes. -/
theorem labDials_bounded_commutes (W : Dials T L) (B : Op x.H)
    (hq : ∀ i : Fin 10, ∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q (L i)))))
    {f : Values → ℂ} (hf : IsBoundedBorel f) : Commute B (W.joint.bounded f) := by
  let G : Algebra x.H :=
    range (fun p : Fin 10 × ℝ => unitaryOp (w.W (p.2 • T.q (L p.1))))
  have hP (i : Fin 10) (s : Set ℝ) (hs : MeasurableSet s) :
      W.joint.P {y | y i ∈ s} ∈ generated G := by
    rw [W.read i s hs, ← boundedInd _ hs]
    exact labStone_bounded_mem_generated (w.physical _ (T.skew.1 (L i)).1) G
      (fun t => ⟨(i, t), rfl⟩) (indBB hs)
  have hb : B ∈ commutant (G ∪ (fun A : Op x.H => A.adjoint) '' G) := by
    rintro _ (h | ⟨U, hU, rfl⟩)
    · obtain ⟨⟨i, t⟩, rfl⟩ := h
      exact hq i t
    · obtain ⟨⟨i, t⟩, rfl⟩ := hU
      exact (adjoint_commute_left _ _ (hq i t).symm).symm
  exact (labJointMeter_bounded_mem_generated W.joint G hP hf B hb).symm

private theorem flagged_localAt {H K : Hilbert} {β : Type} [Fintype β]
    (U : Supply β H K) (J : Split H (Register (Option β)) K) (M : Algebra H)
    (P Q : Op H) (V : β → Iso H H)
    (h : ∀ l v, U.enter l v = J.pair (V l (P v)) (ket none) +
      J.pair (Q v) (ket (some l)))
    (hP : ∀ B ∈ commutant M, Commute B P)
    (hQ : ∀ B ∈ commutant M, Commute B Q)
    (hV : ∀ B ∈ commutant M, ∀ l, Commute B (V l).toContinuousLinearMap) :
    U.localAt J M := by
  intro B hB l v
  have hp : P (B v) = B (P v) := DFunLike.congr_fun (hP B hB).eq.symm v
  have hq : Q (B v) = B (Q v) := DFunLike.congr_fun (hQ B hB).eq.symm v
  have hv : V l (B (P v)) = B (V l (P v)) :=
    DFunLike.congr_fun (hV B hB l).eq.symm (P v)
  rw [h, h, hp, hq, hv, map_add, J.first, J.first]

variable {K : Hilbert} [Fintype ι]

omit [Fintype ι] in
/-- Both retained flags of the original angle opening are local on the full
input Hilbert space. The algebra needs the two lines on the addressed rails
and only the position lines on the actual pilots. -/
theorem labAngleOpening_localAt (J : Split x.H (Register Flag) K) (W : Dials T L)
    (R : Rails ι) (hR : live R) (hSpare : Disjoint (range L) (range (Function.uncurry R)))
    (σ : State x.H) (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (M : Algebra x.H)
    (hRline : ∀ i ∈ range (Function.uncurry R),
      (∀ a : ℝ, unitaryOp (w.W (a • T.q i)) ∈ M) ∧
      (∀ a : ℝ, unitaryOp (w.W (a • T.p i)) ∈ M))
    (hLline : ∀ i : Fin 10, ∀ a : ℝ, unitaryOp (w.W (a • T.q (L i))) ∈ M) :
    (labAngleOpening J W R hR hSpare σ n S tag t).supply.localAt J M := by
  let o := labAngleOpening J W R hR hSpare σ n S tag t
  change o.supply.localAt o.split M
  apply flagged_localAt o.supply o.split M o.accept o.reject o.write o.branches
  · intro B hB
    exact labDials_bounded_commutes W B (fun i a => hB _ (hLline i a))
      (labOpeningAngle_trig_boundedBorel n S tag t Real.sin Real.continuous_sin Real.abs_sin_le_one)
  · intro B hB
    exact labDials_bounded_commutes W B (fun i a => hB _ (hLline i a))
      (labOpeningAngle_trig_boundedBorel n S tag t Real.cos Real.continuous_cos Real.abs_cos_le_one)
  · intro B hB l
    exact labPressedWriter_commutes T B R hR
      (fun i hi => ⟨fun a => hB _ ((hRline i hi).1 a), fun a => hB _ ((hRline i hi).2 a)⟩) l

omit [Fintype ι] in
private theorem stationLines_mem_supportedLabels {d : ℝ} {F : ι → Slice}
    (hT : StationAxes T d F) {O : Set Space3} {i : ι} (h : SliceSupport (F i) O) :
    (∀ a : ℝ, unitaryOp (w.W (a • T.q i)) ∈ supportedLabels x O) ∧
    (∀ a : ℝ, unitaryOp (w.W (a • T.p i)) ∈ supportedLabels x O) := by
  have hsub := stationAxes_local hT (I := {i}) (fun j hj => (Set.mem_singleton_iff.mp hj).symm ▸ h)
  constructor <;> intro a <;> apply hsub <;> apply mem_generated_of_mem
  · exact ⟨i, rfl, a, 0, by rw [zero_smul, add_zero]⟩
  · exact ⟨i, rfl, 0, a, by rw [zero_smul, zero_add]⟩

omit [Fintype ι] in
private theorem sliceSupport_cell {p : Space3} {d : ℝ} (hd : 0 < d) {f : Slice}
    (h : SliceSupport f (Metric.ball p (0.4 * d))) : SliceSupport f (Metric.ball p d) := by
  have hs := Metric.ball_subset_ball (x := p) (show 0.4 * d ≤ d by linarith)
  exact ⟨h.1.trans hs, fun i j => (h.2 i j).trans hs⟩

omit [Fintype ι] in
/-- The original angle opening is local in the supported-label ball for its
addressed rails and the entire printed source pilot family. -/
theorem labAngleOpening_localAt_ball (J : Split x.H (Register Flag) K) (W : Dials T L)
    (R : Rails ι) (hR : live R) (hSpare : Disjoint (range L) (range (Function.uncurry R)))
    (σ : State x.H) (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ)
    {d C : ℝ} {p : Space3} {F : ι → Slice}
    (hT : StationAxes T d F) (hLocated : located F R p d) (hPrinted : printed F L p d C) :
    (labAngleOpening J W R hR hSpare σ n S tag t).supply.localAt J
      (supportedLabels x (Metric.ball p d)) := by
  apply labAngleOpening_localAt
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact stationLines_mem_supportedLabels hT (sliceSupport_cell hT.1 (hLocated.2 a b).1)
  · intro i
    exact (stationLines_mem_supportedLabels hT (sliceSupport_cell hT.1 (hPrinted.2.1 i).2)).1

/-- The source locality clause of both `Timing.runs` and `Lab.internals`,
using the installed opening, addressed rails and original source meter. -/
theorem labAngleOpening_localAt_source (T₀ : Installation w ι) {n : ℕ} {S C : ℝ}
    (s : Program) (t : ℝ) (Q : PilotGrid T₀.modes (T₀.pilot s) n)
    (hAddressed : Addressed T₀ S n)
    (hStencil : stencil Q (wiring T₀ S n) T₀.shapes s S C)
    (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    (J : Split x.H (Register Flag) K) (R : Rails ι) (hR : live R)
    (hSpare : Disjoint (range (T₀.pilot s)) (range (Function.uncurry R))) (σ : State x.H)
    (hOpen : T₀.openAt s t = labAngleOpening J Q.source R hR hSpare σ n S (T₀.label s) t) :
    (T₀.openAt s t).supply.localAt (T₀.openAt s t).split
      (supportedLabels x (Metric.ball (c.length • sourcePoint s S n) (c.length * cell S n))) := by
  have hLocated := (hAddressed.2.2 s).2.2.2.2.2.2.2.2 t ht |>.1
  rw [hOpen] at hLocated ⊢
  exact labAngleOpening_localAt_ball J Q.source R hR hSpare σ n S (T₀.label s) t
    hAddressed.1 hLocated hStencil.1

open QG.Canonical.Timing

omit [Fintype ι] in
/-- Loading a record only needs the two physical lines on its addressed
record slots. The original writer is specified by its column law. -/
theorem labRecordWriter_commutes (B : Op x.H) (R : Writers ι) (last : Bool)
    (hc : ∀ i ∈ recordAddresses R last,
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i))))) (f : Flag)
    (V : Iso x.H x.H) (hV : ∀ a v, V (T.V a v) = T.V (loadRecord R last f a) v) :
    Commute B V.toContinuousLinearMap := by
  let I : Finset ι := Finset.univ.image (Function.uncurry (R last))
  have hmem (i : ι) : i ∈ I ↔ i ∈ recordAddresses R last := by
    simp [I, Finset.mem_image, recordAddresses, Set.mem_range]
  let κ (i : ι) (k : ℕ) := loadRecord R last f (fun _ => k) i
  apply labOccupationWriter_commutes T B I (fun i hi => hc i ((hmem i).mp hi)) κ
  · intro i hi a b he
    change loadRecord R last f (fun _ => a) i = loadRecord R last f (fun _ => b) i at he
    rw [loadRecord, dite_eq_left ((hmem i).mp hi), loadRecord, dite_eq_left ((hmem i).mp hi)] at he
    omega
  · intro i hi k
    change loadRecord R last f (fun _ => k) i = k
    rw [loadRecord, dite_eq_right (fun h => hi ((hmem i).mpr h))]
  · exact hV

omit [Fintype ι] in
private theorem labFresh_localAt_of_writer {β : Type} [Fintype β]
    {press : β → (ι → ℕ) → ι → ℕ} (o : Fresh T press)
    (W : Dials T L) {n : ℕ} {S t : ℝ} {tag : ℤ} (h : o.control W n S t tag)
    (M : Algebra x.H)
    (hLline : ∀ i : Fin 10, ∀ a : ℝ, unitaryOp (w.W (a • T.q (L i))) ∈ M)
    (hWrite : ∀ B ∈ commutant M, ∀ l, Commute B (o.write l).toContinuousLinearMap) :
    o.supply.localAt o.split M := by
  obtain ⟨α, hα, _, hP, hQ⟩ := h
  apply flagged_localAt o.supply o.split M o.accept o.reject o.write o.offer _ _ hWrite
  · intro B hB
    rw [hP]
    exact labDials_bounded_commutes W B (fun i a => hB _ (hLline i a))
      ⟨(Complex.continuous_ofReal.comp (Real.continuous_sin.comp (hα 0).continuous)).measurable,
        1, fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using
          Real.abs_sin_le_one (α y)⟩
  · intro B hB
    rw [hQ]
    exact labDials_bounded_commutes W B (fun i a => hB _ (hLline i a))
      ⟨(Complex.continuous_ofReal.comp (Real.continuous_cos.comp (hα 0).continuous)).measurable,
        1, fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using
          Real.abs_cos_le_one (α y)⟩

omit [Fintype ι] in
/-- Locality of a supplied parity calibration on its actual entrance meter,
stock, split, and retained flags. -/
theorem labFresh_pressed_localAt_ball {R : Rails ι} (o : Fresh T (pressed R))
    (W : Dials T L) {n : ℕ} {S t : ℝ} {tag : ℤ} (h : o.control W n S t tag)
    {d C : ℝ} {p : Space3} {F : ι → Slice}
    (hT : StationAxes T d F) (hLocated : located F R p d) (hPrinted : printed F L p d C) :
    o.supply.localAt o.split (supportedLabels x (Metric.ball p d)) := by
  apply labFresh_localAt_of_writer o W h
  · intro i
    exact (stationLines_mem_supportedLabels hT (sliceSupport_cell hT.1 (hPrinted.2.1 i).2)).1
  · intro B hB l
    rw [labPressedWriter_unique T.toColumns R hLocated.1 l _ (o.doubles l)]
    apply labPressedWriter_commutes
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have hLine := stationLines_mem_supportedLabels hT (sliceSupport_cell hT.1 (hLocated.2 a b).1)
    exact ⟨fun u => hB _ (hLine.1 u), fun u => hB _ (hLine.2 u)⟩

omit [Fintype ι] in
/-- Locality of a supplied record calibration with its actual last-side
record slots and the original entrance meter. -/
theorem labFresh_record_localAt_ball {R : Writers ι} {last : Bool}
    (o : Fresh T (loadRecord R last)) (W : Dials T L) {n : ℕ} {S t : ℝ} {tag : ℤ}
    (h : o.control W n S t tag) {d C : ℝ} {p : Space3} {F : ι → Slice}
    (hT : StationAxes T d F)
    (hRecord : ∀ b i, RailShape (F (R last b i)) true p d)
    (hPrinted : printed F L p d C) :
    o.supply.localAt o.split (supportedLabels x (Metric.ball p d)) := by
  apply labFresh_localAt_of_writer o W h
  · intro i
    exact (stationLines_mem_supportedLabels hT (sliceSupport_cell hT.1 (hPrinted.2.1 i).2)).1
  · intro B hB f
    refine labRecordWriter_commutes B R last (fun i hi => ?_) f _ (o.doubles f)
    obtain ⟨⟨b, i⟩, rfl⟩ := hi
    have hLine := stationLines_mem_supportedLabels hT (sliceSupport_cell hT.1 (hRecord b i).1)
    exact ⟨fun u => hB _ (hLine.1 u), fun u => hB _ (hLine.2 u)⟩

private theorem trialPrinted {T₀ : Installation w ι} {z : Check} {j n : ℕ} {C : ℝ}
    {grid : TrialGrid T₀.modes} {y : Means ι}
    (h : trialLighting T₀ z (physicalS j) n C grid y) {direct : Bool}
    (hdirect : z.alternative direct) :
    printed T₀.shapes (grid.entrance direct).entry (c.length • z.centre (physicalS j) n direct)
      (c.length * cell (physicalS j) n) C :=
  (h.2.2.2.2.2 direct hdirect).1

/-- The exact locality clause of a standby `offerAt`, on either alternative. -/
theorem labTrialStandby_localAt (T₀ : Installation w ι) {z : Check} {j n : ℕ} {C t : ℝ}
    {grid : TrialGrid T₀.modes} {y : Means ι} (direct : Bool)
    (hz : z.port = .standby) (hT : Addressed T₀ (physicalS j) n)
    (hLit : trialLighting T₀ z (physicalS j) n C grid y)
    (o : Fresh T₀.modes (pressed (T₀.station (if direct then 1 else 0))))
    (h : o.control (grid.entrance direct).dials n (physicalS j) t (grid.entrance direct).tag) :
    o.supply.localAt o.split (supportedLabels x
      (Metric.ball (c.length • z.centre (physicalS j) n direct) (c.length * cell (physicalS j) n))) := by
  have hn : 0 < n := by
    by_contra! hn
    have hn₀ := Nat.eq_zero_of_le_zero hn
    have hd := hT.1.1
    simp [hn₀, cell, link] at hd
  apply labFresh_pressed_localAt_ball o (grid.entrance direct).dials h hT.1
  · cases direct
    · simpa [Check.centre, hz] using hT.2.1 0 (Nat.zero_le n)
    · simpa [Check.centre, hz, smul_smul, mul_comm] using hT.2.1 1 hn
  · exact trialPrinted hLit (by simp [Check.alternative, hz])

/-- The direct and transverse paired alternatives use their corresponding
addressed rail slots at the exact `offerAt` centre. -/
theorem labTrialPaired_localAt (T₀ : Installation w ι) {z : Check} {j n : ℕ} {C t : ℝ}
    {grid : TrialGrid T₀.modes} {y : Means ι} (direct : Bool) (side : Rails ι)
    (hz : z.port = .paired) (hT : Addressed T₀ (physicalS j) n)
    (hSide : located T₀.shapes side (c.length • z.centre (physicalS j) n false)
      (c.length * cell (physicalS j) n))
    (hLit : trialLighting T₀ z (physicalS j) n C grid y)
    (o : Fresh T₀.modes (pressed (if direct then T₀.rails z.site .entry else side)))
    (h : o.control (grid.entrance direct).dials n (physicalS j) t (grid.entrance direct).tag) :
    o.supply.localAt o.split (supportedLabels x
      (Metric.ball (c.length • z.centre (physicalS j) n direct) (c.length * cell (physicalS j) n))) := by
  apply labFresh_pressed_localAt_ball o (grid.entrance direct).dials h hT.1
  · cases direct
    · exact hSide
    · simpa [Check.centre, hz] using (hT.2.2 z.site).2.2.2.1 Use.entry
  · exact trialPrinted hLit (by simp [Check.alternative, hz])

/-- The exact locality clause of a fresh memory offer on either memory layer. -/
theorem labTrialMemory_localAt (T₀ : Installation w ι) {z : Check} {j n : ℕ} {C t : ℝ}
    {grid : TrialGrid T₀.modes} {y : Means ι} (last : Bool)
    (hz : z.port = .memory last) (hT : Addressed T₀ (physicalS j) n)
    (hLit : trialLighting T₀ z (physicalS j) n C grid y)
    (o : Fresh T₀.modes (pressed (T₀.rails z.site (if last then .second else .first))))
    (h : o.control (grid.entrance true).dials n (physicalS j) t (grid.entrance true).tag) :
    o.supply.localAt o.split (supportedLabels x
      (Metric.ball (c.length • z.centre (physicalS j) n true) (c.length * cell (physicalS j) n))) := by
  apply labFresh_pressed_localAt_ball o (grid.entrance true).dials h hT.1
  · simpa [Check.centre, hz] using (hT.2.2 z.site).2.2.2.1 (if last then Use.second else Use.first)
  · exact trialPrinted hLit (by simp [Check.alternative, hz])

/-- The exact locality clause of a fresh record offer on either record layer. -/
theorem labTrialRecord_localAt (T₀ : Installation w ι) {z : Check} {j n : ℕ} {C t : ℝ}
    {grid : TrialGrid T₀.modes} {y : Means ι} (last : Bool)
    (hz : z.port = .record last) (hT : Addressed T₀ (physicalS j) n)
    (hLit : trialLighting T₀ z (physicalS j) n C grid y)
    (o : Fresh T₀.modes (loadRecord (T₀.write z.site) last))
    (h : o.control (grid.entrance true).dials n (physicalS j) t (grid.entrance true).tag) :
    o.supply.localAt o.split (supportedLabels x
      (Metric.ball (c.length • z.centre (physicalS j) n true) (c.length * cell (physicalS j) n))) := by
  apply labFresh_record_localAt_ball o (grid.entrance true).dials h hT.1
  · intro b i
    simpa [Check.centre, hz] using (hT.2.2 z.site).2.2.2.2.2.1 last b i
  · exact trialPrinted hLit (by simp [Check.alternative, hz])

end QG.Scalar.Laboratory
