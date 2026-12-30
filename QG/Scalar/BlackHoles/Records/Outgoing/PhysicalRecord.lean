import QG.Scalar.BlackHoles.Records.Outgoing.RunDilation
import QG.Scalar.BlackHoles.Records.Histories.ClockAverage
import QG.Scalar.BlackHoles.Records.Memory.Schmidt
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The clock-weighted coherent comparison and the actual detector on one tape carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate ENNReal
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open Canonical.BH.Driven
open Canonical.GuideOffset (Window)

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- Vector-valued Bochner `L²` on the physical clock line. -/
abbrev ClockL2 (H : Hilbert) : Hilbert := .mk (Lp H.E 2 (volume : Measure ℝ))

section Split
variable {H S S' K K' : Hilbert}

/-- Extend an explicit spectator embedding without changing any tape reading. -/
theorem spectator_isometry (A : Split H S K) (B : Split H S' K') (U : Iso S S') :
    ∃ L : Iso K K',
      (∀ x y, L (A.pair x y) = B.pair x (U y)) ∧
      (∀ T, isometry L (B.left.pull T) = A.left.pull T) := by
  let a (p : H.E × S.E) := A.pair p.1 p.2
  let b (p : H.E × S.E) := B.pair p.1 (U p.2)
  have hgram : Matrix.gram ℂ b = Matrix.gram ℂ a := by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply]
    change ⟪B.pair p.1 (U p.2), B.pair q.1 (U q.2)⟫_ℂ = ⟪A.pair p.1 p.2, A.pair q.1 q.2⟫_ℂ
    rw [B.inner, A.inner, U.inner_map_map]
  let L := (Finsupp.linearCombination ℂ b).extendOfIsometry (pairTotal A)
    (QG.Registration.combination_norm hgram)
  have hL (x : H.E) (y : S.E) : L (A.pair x y) = B.pair x (U y) := by
    have he := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ b) (pairTotal A)
      (QG.Registration.combination_norm hgram) (Finsupp.single (x, y) 1)
    simpa only [Finsupp.linearCombination_single, one_smul] using he
  refine ⟨L, hL, fun T => ?_⟩
  apply onTotal (pairTotal A)
  rintro ⟨x, y⟩
  apply eqByTotal (pairTotal A)
  rintro ⟨z, w⟩
  change ⟪A.pair z w, sandwich L.toContinuousLinearMap (B.left.pull T) (A.pair x y)⟫_ℂ =
    ⟪A.pair z w, A.left.pull T (A.pair x y)⟫_ℂ
  rw [sandwichEntry]
  change ⟪L (A.pair z w), B.left.pull T (L (A.pair x y))⟫_ℂ = _
  rw [hL, hL, B.first, B.inner, A.first, A.inner, U.inner_map_map]

variable {α : Type} [Fintype α]

/-- A finite tape tensor Bochner `L²` is the Bochner `L²` of the tape and its
spectator. The identification preserves every tape operator pointwise. -/
theorem clockL2_split (D : Split (Register α) S K)
    (C : Split (Register α) (ClockL2 S) K') :
    ∃ U : Unitary K' (ClockL2 K),
      (∀ x f, U (C.pair x f) = (pairWith (swapLegs D) x).compLp f) ∧
      (∀ T v, U (C.left.pull T v) = (D.left.pull T).compLp (U v)) := by
  let a (p : (Register α).E × (ClockL2 S).E) := C.pair p.1 p.2
  let b (p : (Register α).E × (ClockL2 S).E) : (ClockL2 K).E :=
    (pairWith (swapLegs D) p.1).compLp p.2
  have ha (p : (Register α).E × (ClockL2 S).E) :
      (b p : ℝ → K.E) =ᵐ[volume] fun ρ => D.pair p.1 (p.2 ρ) :=
    (pairWith (swapLegs D) p.1).coeFn_compLp' p.2
  have hgram : Matrix.gram ℂ b = Matrix.gram ℂ a := by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply]
    change ⟪b p, b q⟫_ℂ = ⟪C.pair p.1 p.2, C.pair q.1 q.2⟫_ℂ
    rw [C.inner]
    change ⟪b p, b q⟫_ℂ = ⟪p.1, q.1⟫_ℂ * ⟪p.2, q.2⟫_ℂ
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ha p, ha q] with ρ hp hq
    rw [hp, hq, D.inner]
  let V := (Finsupp.linearCombination ℂ b).extendOfIsometry (pairTotal C)
    (QG.Registration.combination_norm hgram)
  have hV (x : (Register α).E) (f : (ClockL2 S).E) : V (C.pair x f) =
      (pairWith (swapLegs D) x).compLp f := by
    have he := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ b) (pairTotal C)
      (QG.Registration.combination_norm hgram) (Finsupp.single (x, f) 1)
    simpa only [Finsupp.linearCombination_single, one_smul] using he
  have hsurj : Function.Surjective V := by
    intro f
    let g (i : α) : (ClockL2 S).E := (pairWith (swapLegs D) (ket i)).adjoint.compLp f
    refine ⟨∑ i, C.pair (ket i) (g i), ?_⟩
    simp only [map_sum, hV]
    apply Lp.ext
    have hsum := Lp.coeFn_finsetSum (μ := volume) Finset.univ
      (fun i : α => (pairWith (swapLegs D) (ket i)).compLp (g i))
    have hp (i : α) : ((pairWith (swapLegs D) (ket i)).compLp (g i) : ℝ → K.E) =ᵐ[volume]
        fun ρ => D.pair (ket i) (schmidtSlice D (f ρ) (ket i)) := by
      filter_upwards [(pairWith (swapLegs D) (ket i)).coeFn_compLp' (g i),
        (pairWith (swapLegs D) (ket i)).adjoint.coeFn_compLp' f] with ρ hpair hslice
      rw [hpair]
      change D.pair (ket i) (g i ρ) = _
      exact congrArg (D.pair (ket i)) hslice
    have hall : ∀ᵐ ρ ∂(volume : Measure ℝ), ∀ i : α,
        ((pairWith (swapLegs D) (ket i)).compLp (g i) : ℝ → K.E) ρ =
          D.pair (ket i) (schmidtSlice D (f ρ) (ket i)) :=
      ae_all_iff.mpr hp
    filter_upwards [hsum, hall] with ρ hs hh
    rw [hs, Finset.sum_apply]
    change (∑ i : α, ((pairWith (swapLegs D) (ket i)).compLp (g i)) ρ) = f ρ
    calc
      _ = ∑ i : α, D.pair (ket i) (schmidtSlice D (f ρ) (ket i)) :=
        Finset.sum_congr rfl fun i _ => hh i
      _ = _ := (schmidtSlice_reconstruct D (EuclideanSpace.basisFun α ℂ) (f ρ)).symm
  let U := LinearIsometryEquiv.ofSurjective V hsurj
  refine ⟨U, hV, fun T v => ?_⟩
  have hT : V.toContinuousLinearMap.comp (C.left.pull T) =
      ((D.left.pull T).compLpL 2 volume).comp V.toContinuousLinearMap := by
    apply onTotal (pairTotal C)
    rintro ⟨x, f⟩
    change V (C.left.pull T (C.pair x f)) = (D.left.pull T).compLp (V (C.pair x f))
    rw [C.first, hV, hV]
    apply Lp.ext
    filter_upwards [(pairWith (swapLegs D) (T x)).coeFn_compLp' f,
      (D.left.pull T).coeFn_compLp' ((pairWith (swapLegs D) x).compLp f),
      (pairWith (swapLegs D) x).coeFn_compLp' f] with ρ h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    exact (D.first T x (f ρ)).symm
  exact DFunLike.congr_fun hT v

end Split

section Column

variable {R : ℝ} {H K : Hilbert} (ξ : Dial R) (hR : 0 < R)

/-- The unwrapped clock envelope. The phase is supplied so that the offset
column can use the same clock convention as the physical embedding. -/
def clockEnvelope (phase : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  phase ρ * (ξ.bump (ρ / width R) / Real.sqrt (width R) : ℝ)

include hR in
private theorem clockEnvelope_sq (phase : ℝ → ℂ) (hp : ∀ ρ, ‖phase ρ‖ = 1) (ρ : ℝ) :
    ‖clockEnvelope ξ phase ρ‖ ^ 2 = dialWeight ξ ρ := by
  have hw : 0 < width R := Real.rpow_pos_of_pos hR _
  rw [clockEnvelope, norm_mul, hp, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_pow, Real.sq_sqrt hw.le, dialWeight]

include hR in
private theorem dialWeight_integrable : Integrable (dialWeight ξ) := by
  have hb : Continuous (fun ρ : ℝ => ξ.bump (ρ / width R)) := (ξ.shape.1 0).continuous.comp (by fun_prop)
  have hc : HasCompactSupport (dialWeight ξ) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -width R) (b := width R))
    intro ρ hρ
    by_contra hn'
    have hn : ξ.bump (ρ / width R) ≠ 0 := by
      intro hn
      apply hn'
      simp [dialWeight, hn]
    have hw : 0 < width R := Real.rpow_pos_of_pos hR _
    obtain ⟨hl, hu⟩ := ξ.shape.2.2.2 (subset_closure hn)
    apply hρ
    exact ⟨by simpa only [neg_mul, one_mul] using ((lt_div_iff₀ hw).mp hl).le,
      by simpa only [one_mul] using ((div_lt_iff₀ hw).mp hu).le⟩
  exact ((hb.pow 2).div_const _).integrable_of_hasCompactSupport hc

include hR in
private theorem clockColumn_memLp (phase : ℝ → ℂ) (hm : Measurable phase)
    (hp : ∀ ρ, ‖phase ρ‖ = 1) (J : ℝ → Iso H K)
    (hJ : ∀ v, AEStronglyMeasurable (fun ρ => J ρ v) volume) (v : H.E) :
    MemLp (fun ρ => clockEnvelope ξ phase ρ • J ρ v) 2 volume := by
  have henv : Measurable (clockEnvelope ξ phase) := by
    have hb := (ξ.shape.1 0).continuous
    unfold clockEnvelope
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm (henv.aestronglyMeasurable.smul (hJ v))).mpr
  exact ((dialWeight_integrable ξ hR).mul_const (‖v‖ ^ 2)).congr (ae_of_all _ fun ρ => by
    change dialWeight ξ ρ * ‖v‖ ^ 2 = ‖clockEnvelope ξ phase ρ • J ρ v‖ ^ 2
    rw [norm_smul, mul_pow, clockEnvelope_sq ξ hR phase hp, LinearIsometry.norm_map])

private def clockColumnLinear (phase : ℝ → ℂ) (hm : Measurable phase)
    (hp : ∀ ρ, ‖phase ρ‖ = 1) (J : ℝ → Iso H K)
    (hJ : ∀ v, AEStronglyMeasurable (fun ρ => J ρ v) volume) : H.E →ₗ[ℂ] (ClockL2 K).E where
  toFun v := (clockColumn_memLp ξ hR phase hm hp J hJ v).toLp _
  map_add' v w := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun ρ => by simp [smul_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(clockColumn_memLp ξ hR phase hm hp J hJ (c • v)).coeFn_toLp,
      (clockColumn_memLp ξ hR phase hm hp J hJ v).coeFn_toLp,
      Lp.coeFn_smul c ((clockColumn_memLp ξ hR phase hm hp J hJ v).toLp _)] with ρ h₁ h₂ h₃
    rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂, map_smul]
    exact smul_comm _ _ _

private theorem clockColumnLinear_ae (phase : ℝ → ℂ) (hm : Measurable phase)
    (hp : ∀ ρ, ‖phase ρ‖ = 1) (J : ℝ → Iso H K)
    (hJ : ∀ v, AEStronglyMeasurable (fun ρ => J ρ v) volume) (v : H.E) :
    (clockColumnLinear ξ hR phase hm hp J hJ v : ℝ → K.E) =ᵐ[volume]
      fun ρ => clockEnvelope ξ phase ρ • J ρ v :=
  (clockColumn_memLp ξ hR phase hm hp J hJ v).coeFn_toLp

private theorem clockColumnLinear_entry (phase : ℝ → ℂ) (hm : Measurable phase)
    (hp : ∀ ρ, ‖phase ρ‖ = 1) (J : ℝ → Iso H K)
    (hJ : ∀ v, AEStronglyMeasurable (fun ρ => J ρ v) volume) (T : Op K) (u v : H.E) :
    ⟪clockColumnLinear ξ hR phase hm hp J hJ u,
      T.compLp (clockColumnLinear ξ hR phase hm hp J hJ v)⟫_ℂ =
      ∫ ρ, ⟪J ρ u, T (J ρ v)⟫_ℂ ∂dialMeasure ξ := by
  rw [L2.inner_def, dialMeasure_integral ξ hR]
  apply integral_congr_ae
  filter_upwards [clockColumnLinear_ae ξ hR phase hm hp J hJ u,
    clockColumnLinear_ae ξ hR phase hm hp J hJ v,
    T.coeFn_compLp' (clockColumnLinear ξ hR phase hm hp J hJ v)] with ρ hu hv hT
  rw [hT, hu, hv, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', ← Complex.ofReal_pow, clockEnvelope_sq ξ hR phase hp]

/-- The offset family with its physical clock amplitude is an isometric
column on the full vector-valued Bochner `L²` space. -/
def clockOffsetColumn (phase : ℝ → ℂ) (hm : Measurable phase)
    (hp : ∀ ρ, ‖phase ρ‖ = 1) (J : ℝ → Iso H K)
    (hJ : ∀ v, AEStronglyMeasurable (fun ρ => J ρ v) volume) : Iso H (ClockL2 K) :=
  (clockColumnLinear ξ hR phase hm hp J hJ).isometryOfInner fun u v => by
    have hi := clockColumnLinear_entry ξ hR phase hm hp J hJ (1 : Op K) u v
    have hid (f : Lp K.E 2 (volume : Measure ℝ)) : (1 : Op K).compLp f = f := by
      apply Lp.ext
      filter_upwards [(1 : Op K).coeFn_compLp' f] with ρ h
      simpa only [one_apply_eq_self] using h
    let := dialMeasure_probability ξ hR
    simpa only [hid, one_apply_eq_self, LinearIsometry.inner_map_map, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hi

theorem clockOffsetColumn_ae (phase : ℝ → ℂ) (hm : Measurable phase)
    (hp : ∀ ρ, ‖phase ρ‖ = 1) (J : ℝ → Iso H K)
    (hJ : ∀ v, AEStronglyMeasurable (fun ρ => J ρ v) volume) (v : H.E) :
    (clockOffsetColumn ξ hR phase hm hp J hJ v : ℝ → K.E) =ᵐ[volume]
      fun ρ => clockEnvelope ξ phase ρ • J ρ v :=
  clockColumnLinear_ae ξ hR phase hm hp J hJ v

theorem clockOffsetColumn_entry (phase : ℝ → ℂ) (hm : Measurable phase)
    (hp : ∀ ρ, ‖phase ρ‖ = 1) (J : ℝ → Iso H K)
    (hJ : ∀ v, AEStronglyMeasurable (fun ρ => J ρ v) volume) (T : Op K) (u v : H.E) :
    ⟪clockOffsetColumn ξ hR phase hm hp J hJ u,
      T.compLp (clockOffsetColumn ξ hR phase hm hp J hJ v)⟫_ℂ =
      ∫ ρ, ⟪J ρ u, T (J ρ v)⟫_ℂ ∂dialMeasure ξ :=
  clockColumnLinear_entry ξ hR phase hm hp J hJ T u v

end Column

section Run

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {body : Body.Calibration b}
variable {M : Body.Assignment f body} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
variable {S K K' : Hilbert}

/-- A measurable representative of the run's coherent offset comparison. Its
record readings agree with the installed inverse on the clock window. -/
abbrev finalRunCoherent (V : Run Q r) (W : Window Q.radiation ε) :=
  comparison Q.load Q.radiation V.inverse.oldInput W r

/-- The actual detector and the coherent comparison use the same tape channel
and the same physical clock coordinates, for the supplied spectator embeddings. -/
structure FinalRunClockColumns {V : Run Q r} (D : FinalRunDilation V) (W : Window Q.radiation ε)
    (pointwise : Split Q.tape.H S K) (common : Split Q.tape.H (ClockL2 S) K')
    (physical : Iso D.environment (ClockL2 S))
    (spectator : Iso (finalRunCoherent V W).K S) (phase : ℝ → ℂ) where
  physicalLift : Iso D.carrier K'
  comparisonLift : Iso (finalRunCoherent V W).Y K
  coordinates : Unitary K' (ClockL2 K)
  comparisonColumn : Iso Letters K'
  physical_pair : ∀ v a, physicalLift (D.output.pair v a) = common.pair v (physical a)
  comparison_pair : ∀ v a, comparisonLift ((finalRunCoherent V W).divide.pair v a) =
    pointwise.pair v (spectator a)
  coordinate_pair : ∀ v a, coordinates (common.pair v a) =
    (pairWith (swapLegs pointwise) v).compLp a
  comparison_ae : ∀ v : Letters.E,
    (coordinates (comparisonColumn v) : ℝ → K.E) =ᵐ[volume] fun ρ =>
      clockEnvelope V.engine.dial phase ρ • comparisonLift ((finalRunCoherent V W).transfer ρ v)
  physical_read : ∀ T, V.read.record.pull T =
    (process common.left (physicalLift.comp D.column)).pull T
  average_read : offsetAverage V.inverse V.engine.dial (process common.left comparisonColumn).pull

/-- Build the common columns and identify the record of the clock-weighted
coherent column with the canonical offset average of the installed run. -/
theorem finalRun_clock_columns {V : Run Q r} (D : FinalRunDilation V) (W : Window Q.radiation ε)
    (pointwise : Split Q.tape.H S K) (common : Split Q.tape.H (ClockL2 S) K')
    (physical : Iso D.environment (ClockL2 S))
    (spectator : Iso (finalRunCoherent V W).K S)
    (phase : ℝ → ℂ) (hm : Measurable phase) (hp : ∀ ρ, ‖phase ρ‖ = 1) :
    Nonempty (FinalRunClockColumns D W pointwise common physical spectator phase) := by
  let I := finalRunCoherent V W
  let ξ := V.engine.dial
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  obtain ⟨P, hP, hpull⟩ := spectator_isometry D.output common physical
  obtain ⟨S₀, hS₀, hspull⟩ := spectator_isometry I.divide pointwise spectator
  obtain ⟨U, hUpair, hU⟩ := clockL2_split pointwise common
  let J₀ (ρ : ℝ) : Iso Letters K := S₀.comp (I.transfer ρ)
  have hJ (v : Letters.E) : AEStronglyMeasurable (fun ρ => J₀ ρ v) volume :=
    S₀.continuous.comp_aestronglyMeasurable
      (comparison_transfer_measurable Q.load Q.radiation V.inverse.oldInput W r v).aestronglyMeasurable
  let G := clockOffsetColumn ξ hR phase hm hp J₀ hJ
  let J₁ : Iso Letters K' := U.symm.toLinearIsometry.comp G
  have hG (v : Letters.E) : U (J₁ v) = G v := U.apply_symm_apply _
  refine ⟨⟨P, S₀, U, J₁, hP, hS₀, hUpair, ?_, ?_, ?_⟩⟩
  · intro v
    rw [hG]
    exact clockOffsetColumn_ae ξ hR phase hm hp J₀ hJ v
  · intro T
    rw [D.record_pull]
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    change ⟪u, sandwich D.column.toContinuousLinearMap (D.output.left.pull T) v⟫_ℂ =
      ⟪u, sandwich (P.comp D.column).toContinuousLinearMap (common.left.pull T) v⟫_ℂ
    rw [sandwichEntry, sandwichEntry]
    have ht := sandwichEntry P.toContinuousLinearMap (common.left.pull T) (D.column u) (D.column v)
    change ⟪D.column u, isometry P (common.left.pull T) (D.column v)⟫_ℂ = _ at ht
    rw [hpull] at ht
    exact ht
  · refine ⟨⟨process common.left J₁, fun _ => rfl⟩, fun u v T => ?_⟩
    have he : ⟪u, (process common.left J₁).pull T v⟫_ℂ =
        ∫ ρ, ⟪u, V.inverse.read ρ T v⟫_ℂ ∂dialMeasure ξ := by
      change ⟪u, sandwich J₁.toContinuousLinearMap (common.left.pull T) v⟫_ℂ = _
      rw [sandwichEntry]
      change ⟪J₁ u, common.left.pull T (J₁ v)⟫_ℂ = _
      rw [← U.inner_map_map, hU, hG, hG, clockOffsetColumn_entry ξ hR phase hm hp J₀ hJ]
      apply integral_congr_ae
      filter_upwards [dialMeasure_ae_window ξ hR] with ρ hρ
      rw [comparison_read_eq V.inverse W hρ T]
      have h₁ := sandwichEntry S₀.toContinuousLinearMap (pointwise.left.pull T)
        (I.transfer ρ u) (I.transfer ρ v)
      change ⟪I.transfer ρ u, isometry S₀ (pointwise.left.pull T) (I.transfer ρ v)⟫_ℂ = _ at h₁
      rw [hspull] at h₁
      change ⟪J₀ ρ u, pointwise.left.pull T (J₀ ρ v)⟫_ℂ =
        ⟪u, sandwich (I.transfer ρ).toContinuousLinearMap (I.divide.left.pull T) v⟫_ℂ
      rw [sandwichEntry]
      exact h₁.symm
    rw [he, dialMeasure_integral ξ hR]
    simp only [ξ, dialWeight, Complex.ofReal_div, Complex.ofReal_pow]

/-- A vector comparison on the physical clock line gives the complete error
between the installed record and its offset average, including idle systems. -/
theorem FinalRunClockColumns.error_le {V : Run Q r} {D : FinalRunDilation V} {W : Window Q.radiation ε}
    {pointwise : Split Q.tape.H S K} {common : Split Q.tape.H (ClockL2 S) K'}
    {physical : Iso D.environment (ClockL2 S)} {spectator : Iso (finalRunCoherent V W).K S}
    {phase : ℝ → ℂ} (G : FinalRunClockColumns D W pointwise common physical spectator phase)
    {e : ℝ} (he : 0 ≤ e)
    (hdist : ∀ v : Letters.E, ‖v‖ = 1 →
      ‖G.coordinates (G.physicalLift (D.column v)) - G.coordinates (G.comparisonColumn v)‖ ≤ e) :
    ErrorLE V.read.record.pull (process common.left G.comparisonColumn).pull (2 * e) := by
  let L := G.physicalLift.comp D.column
  let N := G.comparisonColumn
  have hn : ‖L.toContinuousLinearMap - N.toContinuousLinearMap‖ ≤ e := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm he
    intro v hv
    change ‖L v - N v‖ ≤ e
    have hv' := hdist v hv
    change ‖G.coordinates (L v) - G.coordinates (N v)‖ ≤ e at hv'
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at hv'
  exact ⟨process common.left L, process common.left N, fun T => ⟨G.physical_read T, rfl⟩,
    (processedDistance common.left L N Set.univ).trans (mul_le_mul_of_nonneg_left hn zero_le_two)⟩

/-- The two channel premises of the run clock estimate follow from the
uniform vector distance at half of its physical error budget. -/
theorem FinalRunClockColumns.clock_error_premise {V : Run Q r} {D : FinalRunDilation V}
    {W : Window Q.radiation ε} {pointwise : Split Q.tape.H S K}
    {common : Split Q.tape.H (ClockL2 S) K'} {physical : Iso D.environment (ClockL2 S)}
    {spectator : Iso (finalRunCoherent V W).K S} {phase : ℝ → ℂ}
    (G : FinalRunClockColumns D W pointwise common physical spectator phase)
    (hdist : ∀ v : Letters.E, ‖v‖ = 1 →
      ‖G.coordinates (G.physicalLift (D.column v)) - G.coordinates (G.comparisonColumn v)‖ ≤
        R ^ (-17 / 8 + ε) / 2) :
    ∃ X : Channel Letters Q.tape.H, offsetAverage V.inverse V.engine.dial X.pull ∧
      ErrorLE V.read.record.pull X.pull (R ^ (-17 / 8 + ε)) := by
  have hR : 0 ≤ R := (zero_le_one.trans A.floor.le).trans h
  have he : 0 ≤ R ^ (-17 / 8 + ε) / 2 := by positivity
  refine ⟨process common.left G.comparisonColumn, G.average_read, ?_⟩
  have herror := G.error_le he hdist
  have h₂ : 2 * (R ^ (-17 / 8 + ε) / 2) = R ^ (-17 / 8 + ε) := by ring
  rwa [h₂] at herror

end Run

end QG.Scalar.Records
