import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningFrames
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitInterpolation
import QG.Spectral.Translations
import QG.Scalar.BlackHoles.Records.Memory.Inverse
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Joint square integrability of the canonical continuation before the packed read. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.ScalarModel.BH.IdleLaw (restore)
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Opening Feed RecoilSpace fieldContinued travelling seed Exit)
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalPackedContinuationL2

open QG.Witness (pairNorm pairWith)
open private projection_norm_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private degree_continuous kernel_section_integral from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningFrames
open private orientation_integrable from QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOrientation

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s} {b : Radius} {p : Body.Calibration b}

private abbrev jointMeasure (P : Opening B s) : Measure (Mat3 × Four) := P.frame.μ.prod volume

private theorem op_le_apply {H K : Hilbert} (L : Between H K) (hL : ‖L‖ ≤ 1) (v : H.E) :
    ‖L v‖ ≤ ‖v‖ :=
  (L.le_opNorm v).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg v))

private theorem symbol_le_apply {Y : Type} [MeasurableSpace Y] {H : Hilbert}
    (S : Spectral H Y) {f : Y → ℂ} (hf : IsBoundedBorel f) (h : ∀ y, ‖f y‖ ≤ 1) (v : H.E) :
    ‖S.bounded f v‖ ≤ ‖v‖ :=
  op_le_apply (S.bounded f) (boundedNorm S hf zero_le_one h) v

private theorem free_le (t : ℝ) (v : x.H.E) : ‖x.F.free t v‖ ≤ ‖v‖ :=
  symbol_le_apply x.F.energy (forwardBB _ _) (fun _ => (forwardNorm _ _ _).le) v

private theorem restore_le (X : Space3) (v : x.H.E) : ‖restore x 0 X v‖ ≤ ‖v‖ := by
  let f (q : Four) := forward 1 0 (q.1 / c.mass) * cis (-⟪X,q.2⟫_ℝ / c.mass)
  have hn (q : Four) : ‖f q‖ = 1 := by
    simp only [f, norm_mul, forwardNorm, cis, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hm : Measurable f := by unfold f forward cis; fun_prop
  exact symbol_le_apply x.F.charge ⟨hm, 1, fun q => (hn q).le⟩ (fun q => (hn q).le) v

private theorem turnComponent_le (P : Opening B s) (t : ℝ) (i : Fin 2) (v : P.transport.K.E) :
    ‖P.transport.turnComponent P.turn t i v‖ ≤ ‖v‖ :=
  symbol_le_apply P.transport.circle
    (visitFractional_boundedBorel (P.shape.2.1 0).continuous.measurable _ _ _)
    (fun _ => visitFractional_entry_norm_le _ _ _ _ _) v

private theorem lastSector_le (P : Opening B s) (t : ℝ) (i : Fin 3) (v : P.transport.K.E) :
    ‖P.transport.lastSector P.turn t i v‖ ≤ 2 * ‖v‖ := by
  unfold PartnerWalk.Data.lastSector
  calc
    _ ≤ ∑ j : Fin 2, ‖P.walk.emitted.bounded
        (fun u => QG.ScalarModel.BH.IdleLaw.lastTurn P.turn (t / QG.ScalarModel.BH.IdleLaw.period P.d) u i j)
        (P.transport.empty.toContinuousLinearMap.adjoint (P.transport.turnComponent P.turn t j v))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      refine (symbol_le_apply _ (visitLastTurn_boundedBorel (P.shape.2.1 0).continuous.measurable _ _ _)
        (fun _ => visitLastTurn_entry_norm_le _ _ _ _ _) _).trans ?_
      have hE : ‖P.transport.empty.toContinuousLinearMap.adjoint‖ ≤ 1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact P.transport.empty.norm_toContinuousLinearMap_le
      exact (op_le_apply _ hE _).trans (turnComponent_le P t j v)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem ongoing_le (P : Opening B s) (t : ℝ) (i : Fin 2) (v : P.transport.K.E) :
    ‖P.transport.ongoing P.turn t i v‖ ≤ ‖v‖ := by
  unfold PartnerWalk.Data.ongoing
  refine (op_le_apply _ ((QG.Scalar.Records.projector_star P.transport.empty).one_sub.norm_le _) _).trans ?_
  exact (symbol_le_apply _ (forwardBB _ _) (fun _ => (forwardNorm _ _ _).le) _).trans
    (turnComponent_le P t i v)

/-- The resident adjoint and the two exact last-sector terms give a
uniform bound for both branches of the canonical moving column. -/
theorem moving_le (P : Opening B s) (E : Exit P) (z : Slot) (t : ℝ)
    (l : Option P.partnerFrame.Index) (v : P.transport.K.E) :
    ‖QG.Canonical.BH.IdleLaw.moving P E z t l v‖ ≤ 2 * ‖v‖ := by
  cases z with
  | resident i m k =>
      by_cases h : 0 < m ∧ k < QG.ScalarModel.BH.IdleLaw.dimension P.d m
      · have hBody : ‖(P.transport.body m ⟨k,h.2⟩ l).adjoint‖ ≤ 1 := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          by_cases hl : PartnerWalk.legal s m l
          · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            intro u
            rw [P.transport.isometry m ⟨k,h.2⟩ l hl u, one_mul]
          · rw [P.transport.invalid m ⟨k,h.2⟩ l hl, norm_zero]
            exact zero_le_one
        have hV : ‖(P.transport.body m ⟨k,h.2⟩ l).adjoint (P.transport.ongoing P.turn t i v)‖ ≤
            2 * ‖v‖ :=
          ((op_le_apply _ hBody _).trans (ongoing_le P t i v)).trans (by linarith [norm_nonneg v])
        simpa [QG.Canonical.BH.IdleLaw.moving, h] using hV
      · simp [QG.Canonical.BH.IdleLaw.moving, h]
  | departed i outcome =>
      cases l with
      | none =>
          simpa [QG.Canonical.BH.IdleLaw.moving] using
            (free_le (c.length*t) _).trans ((projection_norm_le _ (E.resolve.1 outcome) _).trans
              (lastSector_le P t i v))
      | some l =>
          simp [QG.Canonical.BH.IdleLaw.moving]

private theorem angular_coefficient_le (P : Opening B s) {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) (j : P.partnerFrame.Index) :
    ‖P.partnerFrame.partner P.frame.χ g a j‖ ≤ 1 := by
  let μ := P.frame.μ
  let : IsProbabilityMeasure μ := P.frame.uniform.1
  let u := P.partnerFrame.basis j.1
  let v (h : Mat3) := P.frame.χ (g.transpose * h)
  have hu : Continuous u := degree_continuous (P.partnerFrame.angular j.1)
  have hv : Continuous v := (PhysicalOpeningFrames.kernel_continuous P.frame).comp
    (continuous_const.mul continuous_id)
  have hU : (∫ h, ‖u h‖ ^ 2 ∂μ) = 1 := by
    have h := P.partnerFrame.orthogonal j.1 j.1
    simp only [ite_true] at h
    have he (h : Mat3) : conj (u h) * u h = ((‖u h‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp_rw [show P.partnerFrame.basis j.1 = u from rfl, he] at h
    exact_mod_cast (integral_complex_ofReal.symm.trans h)
  have hV : (∫ h, v h ^ 2 ∂μ) = 1 := kernel_section_integral P.frame hg
  have hUI : Integrable (fun h => ‖u h‖ ^ 2) μ :=
    orientation_integrable P.frame.uniform (hu.norm.pow 2)
  have hVI : Integrable (fun h => v h ^ 2) μ :=
    orientation_integrable P.frame.uniform (hv.pow 2)
  have hprod : Integrable (fun h => ‖conj (u h) * (v h : ℂ)‖) μ :=
    orientation_integrable P.frame.uniform
      ((Complex.continuous_conj.comp hu).mul (Complex.continuous_ofReal.comp hv)).norm
  have hInt : ‖∫ h, conj (u h) * (v h : ℂ) ∂μ‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ h, (‖u h‖ ^ 2 + v h ^ 2) / 2 ∂μ := by
        refine integral_mono hprod ((hUI.add hVI).div_const _) fun h => ?_
        simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [sq_nonneg (‖u h‖ - |v h|), sq_abs (v h)]
      _ = 1 := by rw [integral_div, integral_add hUI hVI, hU, hV]; norm_num
  have hchar : ‖PartnerFrame.character j.2 a‖ = 1 := by
    rcases j with ⟨j, ⟨j₁,j₂⟩⟩
    rcases a with ⟨a₁,a₂⟩
    cases j₁ <;> cases j₂ <;> cases a₁ <;> cases a₂ <;> simp [PartnerFrame.character]
  change ‖PartnerFrame.character j.2 a / 2 * ∫ h, conj (u h) * (v h : ℂ) ∂μ‖ ≤ 1
  rw [norm_mul, norm_div, hchar]
  norm_num
  linarith

private def seedBound (P : Opening B s) : ℝ :=
  (Fintype.card (Fin (QG.ScalarModel.BH.IdleLaw.dimension P.d P.initial)) : ℝ) *
    (Fintype.card P.partnerFrame.Index : ℝ) * ‖x.o‖

private theorem seedBound_nonneg (P : Opening B s) : 0 ≤ seedBound P := by
  unfold seedBound
  positivity

private theorem seed_le (G : Feed p P) {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) (j : Fin P.orient) : ‖seed G g a j‖ ≤ seedBound P := by
  let u := P.frame.enter ((G.admission.rotate g a).symm (QG.ScalarModel.ket j))
  have hu : ‖u‖ = 1 := by
    rw [show u = P.frame.enter ((G.admission.rotate g a).symm (QG.ScalarModel.ket j)) from rfl,
      P.frame.enter.norm_map, LinearIsometryEquiv.norm_map]
    exact (EuclideanSpace.basisFun _ ℂ).norm_eq_one j
  have hbody (i : Fin (QG.ScalarModel.BH.IdleLaw.dimension P.d P.initial)) (k : P.partnerFrame.Index) :
      ‖P.transport.body P.initial i (some k) x.o‖ ≤ ‖x.o‖ := by
    by_cases h : PartnerWalk.legal s P.initial (some k)
    · exact (P.transport.isometry _ _ _ h _).le
    · simp [P.transport.invalid _ _ _ h]
  unfold seed PartnerEntry.seed
  change ‖∑ i, ∑ k : P.partnerFrame.Index,
    (u i * P.partnerFrame.partner P.frame.χ g a k / 2) •
      P.transport.body P.initial i (some k) x.o‖ ≤ seedBound P
  calc
    _ ≤ ∑ i, ‖∑ k : P.partnerFrame.Index,
        (u i * P.partnerFrame.partner P.frame.χ g a k / 2) •
          P.transport.body P.initial i (some k) x.o‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (QG.ScalarModel.BH.IdleLaw.dimension P.d P.initial),
      ∑ _k : P.partnerFrame.Index, ‖x.o‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul, norm_div, norm_mul]
      have hi : ‖u i‖ ≤ 1 := (PiLp.norm_apply_le u i).trans hu.le
      have hk := angular_coefficient_le P hg a k
      have hmk : ‖u i‖ * ‖P.partnerFrame.partner P.frame.χ g a k‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans (by simpa only [one_mul] using hk)
      refine (mul_le_mul (div_le_one_of_le₀ ?_ (by norm_num)) (hbody i k) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
      exact hmk.trans (by norm_num)
    _ = _ := by simp [seedBound, Finset.sum_const, nsmul_eq_mul]; ring

private def oldEnvelope (G : Feed p P) (v : x.H.E) (q : Four) : ℝ :=
  ∑ j, ‖G.precut.apply (G.old j v) q‖

private def placementBound (G : Feed p P) (z : Slot) : ℝ :=
  ∑ l : Option P.partnerFrame.Index, ‖G.place z l‖

private theorem oldEnvelope_nonneg (G : Feed p P) (v : x.H.E) (q : Four) :
    0 ≤ oldEnvelope G v q :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem placementBound_nonneg (G : Feed p P) (z : Slot) : 0 ≤ placementBound G z :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem travelling_le (G : Feed p P) (v : x.H.E) {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) (z : Slot) (l : Option P.partnerFrame.Index) (q : Four) :
    ‖travelling G v g a z l q‖ ≤ (2 * seedBound P) * oldEnvelope G v q := by
  let t := q.1 - QG.ScalarModel.BH.IdleLaw.opens s
  let u (j : Fin P.orient) := QG.Canonical.BH.OldSource.fly x q.1 (G.precut.apply (G.old j v) q)
  let y (j : Fin P.orient) := P.axes.rotate g a
    (QG.Canonical.BH.IdleLaw.moving P G.E z t l (seed G g a j))
  change ‖∑ j, P.join.mix t (P.join.joint.pair (u j) (y j))‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  rw [oldEnvelope, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  calc
    _ ≤ ‖P.join.joint.pair (u j) (y j)‖ := op_le_apply _ (P.join.Γ t).1 _
    _ = ‖y j‖ * ‖u j‖ := by rw [pairNorm, mul_comm]
    _ ≤ (2 * seedBound P) * ‖G.precut.apply (G.old j v) q‖ := by
      have hy : ‖y j‖ ≤ 2 * seedBound P := by
        rw [show y j = P.axes.rotate g a
          (QG.Canonical.BH.IdleLaw.moving P G.E z t l (seed G g a j)) from rfl,
          LinearIsometryEquiv.norm_map]
        exact (moving_le P G.E z t l _).trans
          (mul_le_mul_of_nonneg_left (seed_le G hg a j) (by norm_num))
      exact mul_le_mul hy (free_le _ _) (norm_nonneg _) (by linarith [seedBound_nonneg P])

private theorem fieldContinued_le (G : Feed p P) (v : x.H.E) {g : Mat3}
    (hg : spinFrame g) (a : PartnerFrame.Signs) (z : Slot) (q : Four) :
    ‖fieldContinued G v g a z q‖ ≤ ((2 * seedBound P) * placementBound G z) * oldEnvelope G v q := by
  unfold fieldContinued
  refine (restore_le _ _).trans ((norm_sum_le _ _).trans ?_)
  rw [mul_comm (2 * seedBound P), mul_assoc, placementBound, Finset.sum_mul]
  refine Finset.sum_le_sum (fun l _ => ?_)
  exact ((G.place z l).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (travelling_le G v hg a z l q) (norm_nonneg _))

set_option maxHeartbeats 500000 in
/-- Under joint strong measurability the physical field is square integrable
on Haar times the original recoil volume. All norm bounds follow from the
canonical maps and the guarded old columns. -/
theorem fieldContinued_memLp_of_aestronglyMeasurable (G : Feed p P) (v : x.H.E)
    (a : PartnerFrame.Signs) (z : Slot)
    (hm : AEStronglyMeasurable (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2)
      (jointMeasure P)) :
    MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2 (jointMeasure P) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hL : MemLp (oldEnvelope G v) 2 (volume : Measure Four) :=
    memLp_finsetSum Finset.univ (fun j _ => (Lp.memLp (G.precut.apply (G.old j v))).norm)
  let C := (2 * seedBound P) * placementBound G z
  have hC : MemLp (fun q : Mat3 × Four => C * oldEnvelope G v q.2) 2 (jointMeasure P) :=
    (hL.const_smul C).comp_snd P.frame.μ
  refine hC.mono' hm ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P.frame.μ)
    (ν := (volume : Measure Four))).ae P.frame.uniform.2.1] with q hq
  exact fieldContinued_le G v hq a z q.2

set_option maxHeartbeats 500000 in
/-- The per-frame membership on the literal continued fields, in the form
used by the registered polygon read. -/
theorem fieldContinued_sections (G : Feed p P) (v : x.H.E) (z : Slot)
    (h : ∀ a : PartnerFrame.Signs,
      MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2 (jointMeasure P)) :
    ∀ᵐ g ∂P.frame.μ, ∀ a : PartnerFrame.Signs, MemLp (fieldContinued G v g a z) 2 volume := by
  refine ae_all_iff.mpr (fun a => ?_)
  change ∀ᵐ g ∂P.frame.μ, MemLp (fun q : Four => fieldContinued G v g a z q) 2 volume
  exact QG.Scalar.Records.RotorFubini.ae_memLp_fibreSection
    (μ := P.frame.μ) (ν := volume)
    (f := fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) (h a)

private theorem bounded_continuous {A Y : Type} [TopologicalSpace A] [FirstCountableTopology A]
    [MeasurableSpace Y] {H : Hilbert} (S : Spectral H Y) {f : A → Y → ℂ}
    (hb : ∀ a, IsBoundedBorel (f a)) (hn : ∀ a y, ‖f a y‖ ≤ 1)
    (hc : ∀ y, Continuous (fun a => f a y)) (v : H.E) :
    Continuous (fun a => S.bounded (f a) v) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact QG.Spectral.boundedTendsto S hb (hb a) v (C := 1)
    (Eventually.of_forall fun b => Eventually.of_forall (hn b))
    (Eventually.of_forall fun y => (hc y).continuousAt)

private theorem forward_continuous (S : Spectrum x.H) (hbar : ℝ) (v : x.H.E) :
    Continuous (fun t => S.bounded (forward hbar t) v) :=
  bounded_continuous S (forwardBB hbar) (fun t y => (forwardNorm hbar t y).le)
    (fun y => by unfold forward; fun_prop) v

private theorem fractional_continuous (χ : ℝ → ℝ) (u : ℝ) (i j : Fin 2) :
    Continuous (fun t => QG.ScalarModel.BH.IdleLaw.fractional χ t u i j) := by
  unfold QG.ScalarModel.BH.IdleLaw.fractional
  by_cases h₁ : u ≤ Real.pi / 2
  · simp only [h₁, ite_true, Matrix.smul_apply, smul_eq_mul, cis]
    fun_prop
  · by_cases h₂ : 3 * Real.pi / 2 ≤ u
    · simp only [h₁, h₂, ite_false, ite_true, Matrix.smul_apply, smul_eq_mul, cis]
      fun_prop
    · simp only [h₁, h₂, ite_false, Matrix.mul_apply]
      apply continuous_finsetSum _ fun k _ => ?_
      refine Continuous.mul (continuous_finsetSum _ fun r _ => ?_) continuous_const
      refine Continuous.mul continuous_const ?_
      by_cases hr : r = k
      · subst r
        rw [show (fun t : ℝ => Matrix.diagonal
            ![cis (t*u),cis (t*(u-2*Real.pi))] k k) =
              fun t => ![cis (t*u),cis (t*(u-2*Real.pi))] k from by
          funext t; exact Matrix.diagonal_apply_eq _ k]
        fin_cases k <;> simp [cis] <;> fun_prop
      · simpa [Matrix.diagonal_apply_ne _ hr] using
          (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))

private theorem lastTurn_continuous (χ : ℝ → ℝ) (u : ℝ) (i : Fin 3) (j : Fin 2) :
    Continuous (fun t => QG.ScalarModel.BH.IdleLaw.lastTurn χ t u i j) := by
  let v (t : ℝ) (j : Fin 2) := QG.ScalarModel.BH.IdleLaw.fractional χ t u j 0
  let A (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![v t 0, -conj (v t 1); v t 1, conj (v t 0)]
  let B (t : ℝ) : Matrix (Fin 3) (Fin 2) ℂ :=
    !![1, 0; 0, conj (v (2*t) 0); 0, conj (v (2*t) 1)]
  have hv (j : Fin 2) : Continuous (fun t => v t j) := fractional_continuous χ u j 0
  have hA (j k : Fin 2) : Continuous (fun t => A t j k) := by
    fin_cases j <;> fin_cases k
    · exact hv 0
    · exact (Complex.continuous_conj.comp (hv 1)).neg
    · exact hv 1
    · exact Complex.continuous_conj.comp (hv 0)
  have hB (i : Fin 3) (k : Fin 2) : Continuous (fun t => B t i k) := by
    have htwice : Continuous (fun t : ℝ => 2 * t) := continuous_const.mul continuous_id
    fin_cases i <;> fin_cases k
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_conj.comp ((hv 0).comp htwice)
    · exact continuous_const
    · exact Complex.continuous_conj.comp ((hv 1).comp htwice)
  change Continuous (fun t => (B t * (A t).conjTranspose) i j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  apply continuous_finsetSum _ fun k _ => ?_
  exact (hB i k).mul (Complex.continuous_conj.comp (hA j k))

private theorem turnComponent_continuous (P : Opening B s) (i : Fin 2) (v : P.transport.K.E) :
    Continuous (fun t => P.transport.turnComponent P.turn t i v) :=
  bounded_continuous P.transport.circle
    (fun _ => visitFractional_boundedBorel (P.shape.2.1 0).continuous.measurable _ _ _)
    (fun _ _ => visitFractional_entry_norm_le _ _ _ _ _)
    (fun u => (fractional_continuous P.turn u i 0).comp (continuous_id.div_const _)) v

private theorem lastMultiplier_continuous (P : Opening B s) (i : Fin 3) (j : Fin 2)
    (v : x.H.E) :
    Continuous (fun t => P.walk.emitted.bounded
      (fun u => QG.ScalarModel.BH.IdleLaw.lastTurn P.turn (t / QG.ScalarModel.BH.IdleLaw.period P.d) u i j) v) :=
  bounded_continuous P.walk.emitted
    (fun _ => visitLastTurn_boundedBorel (P.shape.2.1 0).continuous.measurable _ _ _)
    (fun _ _ => visitLastTurn_entry_norm_le _ _ _ _ _)
    (fun u => (lastTurn_continuous P.turn u i j).comp (continuous_id.div_const _)) v

private theorem restore_continuous (v : x.H.E) : Continuous (fun X : Space3 => restore x 0 X v) := by
  let f (X : Space3) (q : Four) := forward 1 0 (q.1 / c.mass) * cis (-⟪X,q.2⟫_ℝ / c.mass)
  have hn (X : Space3) (q : Four) : ‖f X q‖ = 1 := by
    simp only [f, norm_mul, forwardNorm, cis, Complex.norm_exp_I_mul_ofReal, mul_one]
  apply bounded_continuous x.F.charge (f := f)
  · intro X
    exact ⟨by unfold f forward cis; fun_prop, 1, fun q => (hn X q).le⟩
  · exact fun X q => (hn X q).le
  · intro q
    unfold f cis
    fun_prop

private theorem lifted_action {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    {H K : Hilbert} {μ : Measure Z} {T : H.E → A → K.E}
    (hc : ∀ a, Continuous (fun u => T u a)) (hm : ∀ u, StronglyMeasurable (T u))
    {t : Z → A} (ht : Measurable t) {u : Z → H.E} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun q => T (u q) (t q)) μ := by
  borelize H.E
  have hT := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc hm
  exact (hT.comp_measurable (hu.stronglyMeasurable_mk.measurable.prodMk ht)).aestronglyMeasurable.congr
    (hu.ae_eq_mk.mono fun q hq => congrArg (fun y => T y (t q)) hq.symm)

set_option maxHeartbeats 800000 in
private theorem moving_aestronglyMeasurable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (P : Opening B s) (E : Exit P) (z : Slot) (l : Option P.partnerFrame.Index)
    {t : Z → ℝ} (ht : Measurable t) {u : Z → P.transport.K.E}
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun q => QG.Canonical.BH.IdleLaw.moving P E z (t q) l (u q)) μ := by
  have hTurn (i : Fin 2) :
      AEStronglyMeasurable (fun q => P.transport.turnComponent P.turn (t q) i (u q)) μ := by
    refine lifted_action (T := fun v t => P.transport.turnComponent P.turn t i v)
      (fun _ => ContinuousLinearMap.continuous _) ?_ ht hu
    intro v
    exact (turnComponent_continuous P i v).stronglyMeasurable
  cases z with
  | resident i m k =>
    by_cases h : 0 < m ∧ k < QG.ScalarModel.BH.IdleLaw.dimension P.d m
    · have hE := lifted_action (T := fun v t => P.transport.energy.bounded (forward 1 t) v)
        (fun _ => ContinuousLinearMap.continuous _)
        (fun v => (bounded_continuous P.transport.energy (forwardBB 1)
          (fun t y => (forwardNorm 1 t y).le) (fun y => by unfold forward; fun_prop) v).stronglyMeasurable)
        ht (hTurn i)
      have hQ := ((1 - projector P.transport.empty) : Op P.transport.K).continuous.comp_aestronglyMeasurable hE
      simpa [QG.Canonical.BH.IdleLaw.moving, h, PartnerWalk.Data.ongoing] using
        (P.transport.body m ⟨k,h.2⟩ l).adjoint.continuous.comp_aestronglyMeasurable hQ
    · simp [QG.Canonical.BH.IdleLaw.moving, h, aestronglyMeasurable_const]
  | departed i outcome =>
    cases l with
    | some l => simp [QG.Canonical.BH.IdleLaw.moving, aestronglyMeasurable_const]
    | none =>
      have hLast : AEStronglyMeasurable
          (fun q => P.transport.lastSector P.turn (t q) i (u q)) μ := by
        unfold PartnerWalk.Data.lastSector
        apply Finset.aestronglyMeasurable_fun_sum
        intro j _
        exact lifted_action (T := fun v t => P.walk.emitted.bounded
          (fun u => QG.ScalarModel.BH.IdleLaw.lastTurn P.turn (t / QG.ScalarModel.BH.IdleLaw.period P.d) u i j) v)
          (fun _ => ContinuousLinearMap.continuous _)
          (fun v => (lastMultiplier_continuous P i j v).stronglyMeasurable) ht
          (P.transport.empty.toContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable (hTurn j))
      have hFree := lifted_action (T := fun v t => x.F.free t v)
        (fun _ => ContinuousLinearMap.continuous _)
        (fun v => (forward_continuous x.F.energy c.hbar v).stronglyMeasurable)
        ((measurable_const (a := c.length)).mul ht)
        ((E.Z outcome).continuous.comp_aestronglyMeasurable hLast)
      simpa [QG.Canonical.BH.IdleLaw.moving] using hFree

private theorem pair_aestronglyMeasurable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {H K L : Hilbert} (J : Split H K L) {u : Z → H.E} {v : Z → K.E}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun q => J.pair (u q) (v q)) μ := by
  borelize K.E
  have h := lifted_action (T := J.pair) (fun y => (pairWith J y).continuous)
    (fun y => (pairWith (QG.Scalar.Records.swapLegs J) y).continuous.stronglyMeasurable)
    hv.stronglyMeasurable_mk.measurable hu
  exact h.congr (hv.ae_eq_mk.mono fun q hq => congrArg (J.pair (u q)) hq.symm)

private theorem angular_coefficient_stronglyMeasurable (P : Opening B s)
    (a : PartnerFrame.Signs) (j : P.partnerFrame.Index) :
    StronglyMeasurable (fun g : Mat3 => P.partnerFrame.partner P.frame.χ g a j) := by
  let : BorelSpace Mat3 := inferInstanceAs (BorelSpace (Axis → Axis → ℝ))
  let : SecondCountableTopology Mat3 := inferInstanceAs (SecondCountableTopology (Axis → Axis → ℝ))
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hχ := PhysicalOpeningFrames.kernel_continuous P.frame
  have hb := degree_continuous (P.partnerFrame.angular j.1)
  have h : Continuous (fun q : Mat3 × Mat3 =>
      conj (P.partnerFrame.basis j.1 q.2) * P.frame.χ (q.1.transpose * q.2)) :=
    (Complex.continuous_conj.comp (hb.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp (hχ.comp (continuous_fst.matrix_transpose.mul continuous_snd)))
  exact stronglyMeasurable_const.mul (h.stronglyMeasurable.integral_prod_right' (ν := P.frame.μ))

/-- Measurable columns of the inverse signed admission, angular action,
and time-dependent wave join. The remaining operators are handled by the
canonical functional calculus and the fixed placement maps. -/
structure MeasurableInputs (G : Feed p P) : Prop where
  entrance : ∀ (a : PartnerFrame.Signs) (j : Fin P.orient),
    StronglyMeasurable (fun g : Mat3 => (G.admission.rotate g a).symm (ket j))
  angular : ∀ (a : PartnerFrame.Signs) (v : x.H.E),
    StronglyMeasurable (fun g : Mat3 => P.axes.rotate g a v)
  join : ∀ v : P.join.total.E, StronglyMeasurable (fun t : ℝ => P.join.mix t v)

private theorem seed_stronglyMeasurable (G : Feed p P) (M : MeasurableInputs G)
    (a : PartnerFrame.Signs) (j : Fin P.orient) :
    StronglyMeasurable (fun g : Mat3 => seed G g a j) := by
  unfold seed PartnerEntry.seed
  apply Finset.stronglyMeasurable_fun_sum
  intro i _
  apply Finset.stronglyMeasurable_fun_sum
  intro l _
  have hi : Continuous (fun v : (Dits P.orient).E => P.frame.enter v i) :=
    (PiLp.continuous_apply 2 _ i).comp P.frame.enter.continuous
  exact (((hi.comp_stronglyMeasurable (M.entrance a j)).mul
    (angular_coefficient_stronglyMeasurable P a l)).div stronglyMeasurable_const).smul
    stronglyMeasurable_const

set_option maxHeartbeats 800000 in
private theorem travelling_aestronglyMeasurable (G : Feed p P) (M : MeasurableInputs G)
    (v : x.H.E) (a : PartnerFrame.Signs) (z : Slot) (l : Option P.partnerFrame.Index) :
    AEStronglyMeasurable (fun q : Mat3 × Four => travelling G v q.1 a z l q.2)
      (jointMeasure P) := by
  let t (q : Mat3 × Four) := q.2.1 - QG.ScalarModel.BH.IdleLaw.opens s
  have ht : Measurable t := measurable_snd.fst.sub measurable_const
  let old (j : Fin P.orient) (q : Mat3 × Four) :=
    QG.Canonical.BH.OldSource.fly x q.2.1 (G.precut.apply (G.old j v) q.2)
  let new (j : Fin P.orient) (q : Mat3 × Four) :=
    P.axes.rotate q.1 a (QG.Canonical.BH.IdleLaw.moving P G.E z (t q) l (seed G q.1 a j))
  have hOld (j : Fin P.orient) : AEStronglyMeasurable (old j) (jointMeasure P) :=
    lifted_action (T := fun v t => x.F.free (c.length * t) v)
      (fun _ => ContinuousLinearMap.continuous _)
      (fun v => ((forward_continuous x.F.energy c.hbar v).comp
        (continuous_const.mul continuous_id)).stronglyMeasurable)
      measurable_snd.fst (Lp.aestronglyMeasurable _).comp_snd
  have hNew (j : Fin P.orient) : AEStronglyMeasurable (new j) (jointMeasure P) :=
    lifted_action (T := fun v g => P.axes.rotate g a v)
      (fun g => (P.axes.rotate g a).continuous) (M.angular a) measurable_fst
      (moving_aestronglyMeasurable P G.E z l ht
        ((seed_stronglyMeasurable G M a j).comp_measurable measurable_fst).aestronglyMeasurable)
  change AEStronglyMeasurable (fun q : Mat3 × Four =>
    ∑ j, P.join.mix (t q) (P.join.joint.pair (old j q) (new j q))) (jointMeasure P)
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  exact lifted_action (T := fun v t => P.join.mix t v)
    (fun _ => ContinuousLinearMap.continuous _) M.join ht
    (pair_aestronglyMeasurable P.join.joint (hOld j) (hNew j))

set_option maxHeartbeats 600000 in
theorem fieldContinued_aestronglyMeasurable (G : Feed p P) (M : MeasurableInputs G)
    (v : x.H.E) (a : PartnerFrame.Signs) (z : Slot) :
    AEStronglyMeasurable (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2)
      (jointMeasure P) := by
  have hm : AEStronglyMeasurable (fun q : Mat3 × Four =>
      ∑ l, G.place z l (travelling G v q.1 a z l q.2)) (jointMeasure P) := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro l _
    exact (G.place z l).continuous.comp_aestronglyMeasurable
      (travelling_aestronglyMeasurable G M v a z l)
  exact lifted_action (T := fun v X => restore x 0 X v)
    (fun _ => ContinuousLinearMap.continuous _)
    (fun v => (restore_continuous v).stronglyMeasurable) measurable_snd.snd hm

/-- Joint square integrability of the original continued field at each fixed
slot and sign, from the three indicated families of measurable columns. -/
theorem fieldContinued_memLp (G : Feed p P) (M : MeasurableInputs G)
    (v : x.H.E) (a : PartnerFrame.Signs) (z : Slot) :
    MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2 (jointMeasure P) :=
  fieldContinued_memLp_of_aestronglyMeasurable G v a z
    (fieldContinued_aestronglyMeasurable G M v a z)

/-- The physical packed coefficient is available from the incoming maps
and the original packed keys. -/
theorem exists_packedCoefficient (G : Feed p P) (M : MeasurableInputs G)
    (v : x.H.E) (z : Slot) (hkey : ∀ j, MemLp (P.packed.key j) 2 volume) :
    ∃ V : PhysicalPolygonRead.Coefficients P,
      PhysicalPolygonResidualCoefficients.CoefficientIdentity G v z V :=
  PhysicalPackedCoefficientSynthesis.exists_coefficient G v z
    (fun a => fieldContinued_memLp G M v a z) hkey

end QG.Scalar.Microscopic.PhysicalPackedContinuationL2
