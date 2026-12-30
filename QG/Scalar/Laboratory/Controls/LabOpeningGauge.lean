import QG.Scalar.Laboratory.Controls.LabOrdinarySpectator
import QG.Scalar.Laboratory.Resets.FiniteResetPhase
import QG.Spectral.Transport

/-! A common gauge on the full working plane identifies the original
occupation columns, including their multiplicities, and every opening row. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply

open private graph_inner from QG.Boson.Propagation
open private dialColumns_range_of_orthogonal from QG.Scalar.Laboratory.Dials.DialPacketAllocation
open private labGraph_unique labQuadratureQ labQuadratureP labQuadrature_raise
  labQuadrature_annihilate labQuadrature_factor_ne_zero labNumber_pred
  from QG.Scalar.Laboratory.Controls.LabOrdinarySpectator

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

private theorem labIntertwined_zero_range (P T : Columns x.H (ι → ℕ))
    (J : Unitary x.H x.H) {Q K : ι → Spectrum x.H}
    (hP : ∀ i, ladderAt P (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (K i) i)
    (hT : ∀ i, ladderAt T J (Q i) (K i) i) (v : T.rem.E) :
    J (T.V 0 v) ∈ range (P.V 0) := by
  apply dialColumns_range_of_orthogonal P
  intro a ha u
  obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
    by_contra! h
    exact ha (funext fun i => Nat.eq_zero_of_le_zero (h i))
  let b := changeNumber a i (a i - 1)
  let up := Real.sqrt ((b i : ℝ) + 1) • P.V (changeNumber b i (b i + 1)) u
  let down := Real.sqrt (b i : ℝ) • P.V (changeNumber b i (b i - 1)) u
  let up₀ := T.V (changeNumber 0 i 1) v
  have hq : Graph (Q i).operator (P.V b u) (labQuadratureQ up down) := (hP i b u).1
  have hp : Graph (K i).operator (P.V b u) (labQuadratureP up down) := (hP i b u).2
  have hq₀ : Graph (Q i).operator (J (T.V 0 v)) (J (labQuadratureQ up₀ 0)) := by
    change Graph (Q i).operator (J (T.V 0 v)) (J ((Real.sqrt 2)⁻¹ • (up₀ + 0)))
    simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul,
      Real.sqrt_zero, zero_smul] using (hT i 0 v).1
  have hp₀ : Graph (K i).operator (J (T.V 0 v)) (J (labQuadratureP up₀ 0)) := by
    change Graph (K i).operator (J (T.V 0 v)) (J ((Complex.I / Real.sqrt 2) • (up₀ - 0)))
    simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul,
      Real.sqrt_zero, zero_smul] using (hT i 0 v).2
  have hMatch : ⟪labQuadratureQ up down - Complex.I • labQuadratureP up down, J (T.V 0 v)⟫_ℂ =
      ⟪P.V b u, J (labQuadratureQ up₀ 0 + Complex.I • labQuadratureP up₀ 0)⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, Complex.conj_I, neg_mul, sub_neg_eq_add,
      map_add, map_smul, inner_add_right, inner_smul_right,
      graph_inner _ hq hq₀, graph_inner _ hp hp₀]
  rw [labQuadrature_annihilate, map_zero, inner_zero_right, labQuadrature_raise,
    inner_smul_left, mul_eq_zero] at hMatch
  have hUp := hMatch.resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr labQuadrature_factor_ne_zero)
  change ⟪Real.sqrt ((b i : ℝ) + 1) • P.V (changeNumber b i (b i + 1)) u, J (T.V 0 v)⟫_ℂ = 0 at hUp
  rw [labNumber_pred hi, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, mul_eq_zero] at hUp
  exact hUp.resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))

/-- Two full ladder decompositions of the same exact quadratures differ
by one common isometry on the multiplicity space. -/
theorem labColumns_intertwine_of_ladders [Fintype ι] (P T : Columns x.H (ι → ℕ))
    (J : Unitary x.H x.H) {Q K : ι → Spectrum x.H}
    (hP : ∀ i, ladderAt P (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (K i) i)
    (hT : ∀ i, ladderAt T J (Q i) (K i) i) :
    ∃ R : Iso T.rem P.rem, ∀ a v, J (T.V a v) = P.V a (R v) := by
  let V := (P.V 0).toContinuousLinearMap
  let R₀ := V.adjoint.comp ((unitaryOp J).comp (T.V 0).toContinuousLinearMap)
  have hZero (v : T.rem.E) : J (T.V 0 v) = P.V 0 (R₀ v) := by
    obtain ⟨u, hu⟩ := labIntertwined_zero_range P T J hP hT v
    change P.V 0 u = J (T.V 0 v) at hu
    change J (T.V 0 v) = P.V 0 (V.adjoint (J (T.V 0 v)))
    rw [← hu, adjointIso]
  let R : Iso T.rem P.rem :=
    { toLinearMap := R₀.toLinearMap
      norm_map' := fun v => by
        change ‖R₀ v‖ = ‖v‖
        rw [← (P.V 0).norm_map, ← hZero v, J.norm_map, (T.V 0).norm_map] }
  refine ⟨R, fun a v => ?_⟩
  let d (a : ι → ℕ) : ℕ := ∑ i, a i
  induction h : d a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases ha : a = 0
    · subst a
      exact hZero v
    obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
      by_contra! hn
      exact ha (funext fun i => Nat.eq_zero_of_le_zero (hn i))
    let b := changeNumber a i (a i - 1)
    have hd : d b < n := by
      rw [← h]
      unfold d
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have he : (∑ j ∈ Finset.univ.erase i, b j) = ∑ j ∈ Finset.univ.erase i, a j :=
        Finset.sum_congr rfl fun j hj => by simp [b, changeNumber, Finset.ne_of_mem_erase hj]
      rw [he]
      simp [b, changeNumber, Nat.sub_lt hi Nat.one_pos]
    let up (B : Columns x.H (ι → ℕ)) (z : B.rem.E) :=
      Real.sqrt ((b i : ℝ) + 1) • B.V (changeNumber b i (b i + 1)) z
    let down (B : Columns x.H (ι → ℕ)) (z : B.rem.E) :=
      Real.sqrt (b i : ℝ) • B.V (changeNumber b i (b i - 1)) z
    have hMapped := hT i b v
    dsimp only at hMapped
    rw [ih (d b) hd b rfl] at hMapped
    have hTarget := hP i b (R v)
    have hq : J (labQuadratureQ (up T v) (down T v)) = labQuadratureQ (up P (R v)) (down P (R v)) :=
      labGraph_unique hMapped.1 hTarget.1
    have hp : J (labQuadratureP (up T v) (down T v)) = labQuadratureP (up P (R v)) (down P (R v)) :=
      labGraph_unique hMapped.2 hTarget.2
    have hStep := congrArg₂ (fun z z' : x.H.E => z - Complex.I • z') hq hp
    change J (labQuadratureQ (up T v) (down T v)) - Complex.I • J (labQuadratureP (up T v) (down T v)) =
      labQuadratureQ (up P (R v)) (down P (R v)) -
        Complex.I • labQuadratureP (up P (R v)) (down P (R v)) at hStep
    rw [← map_smul, ← map_sub, labQuadrature_raise, labQuadrature_raise, map_smul] at hStep
    have hUp := smul_right_injective x.H.E labQuadrature_factor_ne_zero hStep
    change J (Real.sqrt ((b i : ℝ) + 1) • T.V (changeNumber b i (b i + 1)) v) =
      Real.sqrt ((b i : ℝ) + 1) • P.V (changeNumber b i (b i + 1)) (R v) at hUp
    rw [labNumber_pred hi, ← Complex.coe_smul, map_smul, Complex.coe_smul] at hUp
    exact smul_right_injective x.H.E (show Real.sqrt ((b i : ℝ) + 1) ≠ 0 by positivity) hUp

/-- Exact ordinary-to-physical intertwining for both Stone lines of every
working mode of the originally supplied oscillator frame. -/
def LabWorkingGauge (A : OscFrame w ι) (J : Unitary x.H x.H) : Prop :=
  ∀ (i : ι) (t : ℝ) (v : x.H.E),
    w.W (t • A.q i) (J v) = J (x.F.D (t • A.q i) v) ∧
    w.W (t • A.p i) (J v) = J (x.F.D (t • A.p i) v)

/-- A shear implementer supplied on a real subspace couples the original
working frame when that subspace contains the shifts of its two quadratures. -/
theorem labWorkingGauge_of_shear_on_subspace (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (A : OscFrame w ι)
    (V : Unitary x.H x.H) (U : Submodule ℝ realFrameSpace)
    (hV : ∀ f : Amp, Amplitude f → shift f ∈ U →
      ∀ v : x.H.E, V (S.displacement f (V.symm v)) = a.W S b f v)
    (hq : ∀ i, shift (A.q i) ∈ U) (hp : ∀ i, shift (A.p i) ∈ U) :
    LabWorkingGauge A (V.trans x.J) := by
  intro i t v
  have hD : x.F.D = S.displacement := by unfold Realized.F; rw [hx]; rfl
  have line {f : Amp} (hf : Amplitude f) (hs : shift f ∈ U) :
      w.W (t • f) (x.J (V v)) = x.J (V (x.F.D (t • f) v)) := by
    have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
    have hSpan : shift (t • f) ∈ U := by
      change shift ((t : ℂ) • f) ∈ _
      rw [shift_smul t hf]
      exact U.smul_mem t hs
    rw [Fields.field_action x a S b hx w ht, hD, ← hV _ ht hSpan, V.symm_apply_apply]
  exact ⟨line (A.skew.1 i).1 (hq i), line (A.skew.1 i).2 (hp i)⟩

/-- One finite-direction shear gauge implements the full working plane on
the original carrier. Its shift span uses both quadratures of every mode. -/
theorem labWorkingGauge_exists [Fintype ι] (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (A : OscFrame w ι) :
    ∃ J : Unitary x.H x.H, LabWorkingGauge A J := by
  let u : ι ⊕ ι → realFrameSpace := Sum.elim (shift ∘ A.q) (shift ∘ A.p)
  obtain ⟨V, hV⟩ := resetGauge_on_finite_directions a b S u
  refine ⟨V.trans x.J, labWorkingGauge_of_shear_on_subspace a S b hx A V _ hV ?_ ?_⟩
  · exact fun i => Submodule.subset_span ⟨Sum.inl i, rfl⟩
  · exact fun i => Submodule.subset_span ⟨Sum.inr i, rfl⟩

variable {A : OscFrame w ι} {D : Ordinary A} {J : Unitary x.H x.H}

/-- The physical and ordinary original columns transform with a common
onto isometry on the entire residual Hilbert space. -/
theorem labWorkingGauge_columns [Fintype ι] (hJ : LabWorkingGauge A J) :
    ∃ R : Unitary D.rem A.rem, ∀ a v, J (D.V a v) = A.V a (R v) := by
  have hq (i : ι) (z : x.H.E) := Fields.stone_law (w.ordinary _ (A.skew.1 i).1)
    (w.physical _ (A.skew.1 i).1) J (fun t u => (hJ i t u).1) z
  have hp (i : ι) (z : x.H.E) := Fields.stone_law (w.ordinary _ (A.skew.1 i).2)
    (w.physical _ (A.skew.1 i).2) J (fun t u => (hJ i t u).2) z
  have hForwards (i : ι) : ladderAt D.toColumns J (w.Φ (A.q i)) (w.Φ (A.p i)) i := by
    intro a v
    exact ⟨(transferGraph (hq i) freqMeas _ _).1 (D.ladder i a v).1,
      (transferGraph (hp i) freqMeas _ _).1 (D.ladder i a v).2⟩
  have hBackwards (i : ι) : ladderAt A.toColumns J.symm (w.freeΦ (A.q i)) (w.freeΦ (A.p i)) i := by
    intro a v
    constructor
    · apply (transferGraph (hq i) freqMeas _ _).2
      rw [J.apply_symm_apply, J.apply_symm_apply]
      exact (A.numbers i a v).1
    · apply (transferGraph (hp i) freqMeas _ _).2
      rw [J.apply_symm_apply, J.apply_symm_apply]
      exact (A.numbers i a v).2
  obtain ⟨R, hR⟩ := labColumns_intertwine_of_ladders A.toColumns D.toColumns J A.numbers hForwards
  have hOnto : Function.Surjective R := by
    intro u
    obtain ⟨v, hv⟩ := labIntertwined_zero_range D.toColumns A.toColumns J.symm D.ladder hBackwards u
    change D.V 0 v = J.symm (A.V 0 u) at hv
    refine ⟨v, (A.V 0).injective ?_⟩
    rw [← hR, hv, J.apply_symm_apply]
  exact ⟨LinearIsometryEquiv.ofSurjective R hOnto, hR⟩

/-- Writers with the exact native parity action on both original column
families intertwine under the common working gauge. -/
theorem labWorkingGauge_writer [Fintype ι] (hJ : LabWorkingGauge A J)
    (I : Rails ι) (P W : ScalarModel.Lab.Letter → Iso x.H x.H)
    (hP : ∀ l a v, P l (A.V a v) = A.V (pressed I l a) v)
    (hW : ∀ l a v, W l (D.V a v) = D.V (pressed I l a) v) (l : ScalarModel.Lab.Letter) :
    carry J (W l).toContinuousLinearMap = (P l).toContinuousLinearMap := by
  obtain ⟨R, hR⟩ := labWorkingGauge_columns (D := D) hJ
  have hEq : unitaryOp J * (W l).toContinuousLinearMap =
      (P l).toContinuousLinearMap * unitaryOp J := by
    apply onTotal (labColumnTotal D.toColumns)
    rintro ⟨a, v⟩
    change J (W l (D.V a v)) = P l (J (D.V a v))
    rw [hW, hR, hR, hP]
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨v, rfl⟩ := J.surjective y
  rw [carryAt]
  exact DFunLike.congr_fun hEq v

/-- When the same gauge transports the joint meter, it carries every
ordinary retained row to the corresponding native opening row. -/
theorem labWorkingGauge_compared_rows [Fintype ι] (hJ : LabWorkingGauge A J)
    {o : Opening A} {L : Pilot ι} {W : Dials A L} {n : ℕ} {S t : ℝ} {tag : ℤ}
    (E : Compared D o W n S tag t) (hMeter : Transported E.meter W.joint J) (l : ScalarModel.Lab.Letter) (f : Flag) :
    carry J (E.row l f) = branch o l f := by
  have hWriter := labWorkingGauge_writer hJ o.input o.write E.write o.double E.doubles l
  have hα := (E.decides.1 0).continuous
  have hSin : IsBoundedBorel (fun y => (Real.sin (E.α y) : ℂ)) :=
    ⟨(Complex.continuous_ofReal.comp (Real.continuous_sin.comp hα)).measurable, 1,
      fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (E.α y)⟩
  have hCos : IsBoundedBorel (fun y => (Real.cos (E.α y) : ℂ)) :=
    ⟨(Complex.continuous_ofReal.comp (Real.continuous_cos.comp hα)).measurable, 1,
      fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (E.α y)⟩
  have hAccept : carry J (E.meter.bounded (fun y => (Real.sin (E.α y) : ℂ))) = o.accept := by
    rw [E.decides.2.2.1]
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := J.surjective y
    rw [carryAt, Spectral.transportBounded hMeter hSin]
  have hReject : carry J (E.meter.bounded (fun y => (Real.cos (E.α y) : ℂ))) = o.reject := by
    rw [E.decides.2.2.2]
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := J.surjective y
    rw [carryAt, Spectral.transportBounded hMeter hCos]
  cases f with
  | none =>
    apply ContinuousLinearMap.ext
    intro v
    rw [Compared.row, branch, carryMul, hWriter, hAccept]
    rfl
  | some k =>
    by_cases hk : k = l
    · simpa only [Compared.row, branch, ite_eq_left hk] using hReject
    · simp only [Compared.row, branch, ite_eq_right hk]
      apply ContinuousLinearMap.ext
      intro v
      rw [carryApply, zero_apply, map_zero, zero_apply]

/-- The same exact transport holds for each adjoint row used in the reverse pass. -/
theorem labWorkingGauge_compared_adjoint_rows [Fintype ι] (hJ : LabWorkingGauge A J)
    {o : Opening A} {L : Pilot ι} {W : Dials A L} {n : ℕ} {S t : ℝ} {tag : ℤ}
    (E : Compared D o W n S tag t) (hMeter : Transported E.meter W.joint J) (l : ScalarModel.Lab.Letter) (f : Flag) :
    carry J (E.row l f).adjoint = (branch o l f).adjoint := by
  rw [carryAdj, labWorkingGauge_compared_rows hJ E hMeter]

end QG.Scalar.Laboratory
