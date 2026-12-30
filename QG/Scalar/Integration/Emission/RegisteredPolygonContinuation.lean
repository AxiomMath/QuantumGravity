import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalIdealSection
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitInterpolation
import QG.Scalar.BlackHoles.Records.Memory.Inverse
import QG.Scalar.Scattering.Gram

/-! Joint square integrability of the physical continued field on the
installed frame and recoil measure. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.Null
open ScalarModel.BH.IdleLaw (period fractional lastTurn restore opens)
open QG.Canonical.BH.IdleLaw
open QG.Canonical.BH.OldSource
open QG.Scalar.Scattering (free_norm)
open scoped ENNReal
open QG.ScalarModel.RecordTape
open QG.Recognition QG.Witness
open QG.Scalar.Microscopic (visitFractional_boundedBorel visitFractional_entry_norm_le
  visitLastTurn_boundedBorel visitLastTurn_entry_norm_le)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
  {r₀ : Radius} {cal : Body.Calibration r₀}

private theorem polygonContraction_apply {H K : Hilbert} (T : Between H K)
    (hT : ‖T‖ ≤ 1) (v : H.E) : ‖T v‖ ≤ ‖v‖ := by
  exact (T.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hT)

private theorem restore_zero_norm_le (q : Space3) : ‖restore x 0 q‖ ≤ 1 := by
  unfold restore
  let g (u : Four) := forward 1 0 (u.1 / c.mass) * cis (-⟪q,u.2⟫_ℝ / c.mass)
  have h (u : Four) : ‖g u‖ = 1 := by
    simp only [g, norm_mul, forwardNorm, QG.Scalar.Barriers.norm_cis, mul_one]
  have hm : Measurable g := by
    unfold g forward cis
    fun_prop
  exact boundedNorm x.F.charge ⟨hm, 1, fun u => (h u).le⟩ zero_le_one fun u => (h u).le

private theorem polygonTurn_norm_le (t : ℝ) (i : Fin 2) :
    ‖P.transport.turnComponent P.turn t i‖ ≤ 1 := by
  have hm := (P.shape.2.1 0).continuous.measurable
  exact boundedNorm P.transport.circle (visitFractional_boundedBorel hm _ i 0)
    zero_le_one fun u => visitFractional_entry_norm_le P.turn _ u i 0

private theorem polygonOngoing_norm_le (t : ℝ) (i : Fin 2) (v : P.transport.K.E) :
    ‖P.transport.ongoing P.turn t i v‖ ≤ ‖v‖ := by
  unfold QG.Canonical.PartnerWalk.Data.ongoing
  have hE := boundedNorm P.transport.energy (forwardBB 1 t) zero_le_one
    (fun u => (forwardNorm 1 t u).le)
  exact (polygonContraction_apply _ (QG.Scalar.Records.projector_star P.transport.empty).one_sub.norm_le _).trans
    ((polygonContraction_apply _ hE _).trans (polygonContraction_apply _ (polygonTurn_norm_le t i) v))

private theorem polygonLast_norm_le (t : ℝ) (i : Fin 3) (v : P.transport.K.E) :
    ‖P.transport.lastSector P.turn t i v‖ ≤ 2 * ‖v‖ := by
  have hm := (P.shape.2.1 0).continuous.measurable
  have hW (j : Fin 2) := boundedNorm P.walk.emitted (visitLastTurn_boundedBorel hm (t / period P.d) i j)
    zero_le_one fun u => visitLastTurn_entry_norm_le P.turn _ u i j
  have he : ‖P.transport.empty.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact P.transport.empty.norm_toContinuousLinearMap_le
  unfold QG.Canonical.PartnerWalk.Data.lastSector
  calc
    _ ≤ ∑ j : Fin 2, ‖P.walk.emitted.bounded (fun u => lastTurn P.turn (t / period P.d) u i j)
        (P.transport.empty.toContinuousLinearMap.adjoint (P.transport.turnComponent P.turn t j v))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2, ‖v‖ := Finset.sum_le_sum fun j _ =>
      (polygonContraction_apply _ (hW j) _).trans
        ((polygonContraction_apply _ he _).trans (polygonContraction_apply _ (polygonTurn_norm_le t j) v))
    _ = _ := by simp

/-- The two literal resident and departed reads preserve the same incoming
new-column bound, with a factor two from the two coherent last-slot terms. -/
theorem registeredPolygonMoving_norm_le (E : Exit P) (z : ScalarModel.BH.IdleLaw.Slot) (t : ℝ)
    (l : Option P.partnerFrame.Index) (v : P.transport.K.E) :
    ‖QG.Canonical.BH.IdleLaw.moving P E z t l v‖ ≤ 2 * ‖v‖ := by
  cases z with
  | resident i m k =>
    simp only [QG.Canonical.BH.IdleLaw.moving]
    split
    · rename_i h
      let T := P.transport.body m ⟨k,h.2⟩ l
      have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun u => by
        by_cases hL : QG.Canonical.PartnerWalk.legal s m l
        · rw [one_mul]
          exact (P.transport.isometry m ⟨k,h.2⟩ l hL u).le
        · rw [show T = 0 from P.transport.invalid m ⟨k,h.2⟩ l hL, zero_apply, norm_zero]
          positivity
      have hAdj : ‖T.adjoint‖ ≤ 1 := by
        rw [LinearIsometryEquiv.norm_map]
        exact hT
      exact ((polygonContraction_apply T.adjoint hAdj _).trans (polygonOngoing_norm_le t i v)).trans
        (by linarith [norm_nonneg v])
    · rw [norm_zero]
      positivity
  | departed i outcome =>
    simp only [QG.Canonical.BH.IdleLaw.moving]
    split
    · rw [norm_zero]
      positivity
    · have hZ : ‖E.Z outcome‖ ≤ 1 := (show IsStarProjection (E.Z outcome) from
        ⟨(E.resolve.1 outcome).2, (E.resolve.1 outcome).1⟩).norm_le
      rw [free_norm]
      exact (polygonContraction_apply _ hZ _).trans (polygonLast_norm_le t i v)

private theorem polygonSeed_read_norm_le (G : Feed cal P) {g : Mat3} (hg : spinFrame g)
    (a : QG.Canonical.PartnerFrame.Signs) (j : Fin P.orient) : ‖seed G g a j‖ ≤ 1 / 2 := by
  have h := QG.Scalar.Evaporation.terminalSeed_inner P G hg a (ket j) (ket j)
  change ⟪P.transport.out (seed G g a j), P.transport.out (seed G g a j)⟫_ℂ = _ at h
  have hk : ‖(ket j : (Dits P.orient).E)‖ = 1 := (EuclideanSpace.basisFun _ ℂ).norm_eq_one _
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, P.transport.out.norm_map, hk] at h
  have h' := congrArg Complex.re h
  have hn : ‖seed G g a j‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    norm_num [Complex.div_re, pow_two, Complex.mul_re] at h' ⊢
    exact h'
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hn.le

/-- For every admitted physical frame the continued field is bounded by the
finite old-column envelope with the original placement operators. -/
theorem registeredPolygonFieldContinued_norm_le (G : Feed cal P)
    (v : x.H.E) {g : Mat3} (hg : spinFrame g) (a : QG.Canonical.PartnerFrame.Signs)
    (z : ScalarModel.BH.IdleLaw.Slot) (q : Four) :
    ‖fieldContinued G v g a z q‖ ≤
      (∑ l, ‖G.place z l‖) * ∑ j, ‖G.precut.apply (G.old j v) q‖ := by
  classical
  let S := ∑ j, ‖G.precut.apply (G.old j v) q‖
  have hTravel (l : Option P.partnerFrame.Index) : ‖travelling G v g a z l q‖ ≤ S := by
    unfold travelling
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (polygonContraction_apply _ (P.join.Γ _).1 _).trans ?_
    rw [pairNorm, fly, free_norm, (P.axes.rotate g a).norm_map]
    have hnew := registeredPolygonMoving_norm_le G.E z (q.1 - opens s) l (seed G g a j)
    have hseed := polygonSeed_read_norm_le G hg a j
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith)
  unfold fieldContinued
  refine (polygonContraction_apply _ (restore_zero_norm_le q.2) _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ l, ‖G.place z l‖ * S := Finset.sum_le_sum fun l _ =>
      ((G.place z l).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hTravel l) (norm_nonneg _))
    _ = _ := Finset.sum_mul .. |>.symm

/-- Joint measurability now suffices for square integrability of the actual
continuation. Each old column already lives in the physical recoil L². -/
theorem registeredPolygonFieldContinued_memLp (G : Feed cal P)
    (v : x.H.E) (a : QG.Canonical.PartnerFrame.Signs) (z : ScalarModel.BH.IdleLaw.Slot)
    (hM : AEStronglyMeasurable (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2)
      (P.frame.μ.prod (volume : Measure Four))) :
    MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2
      (P.frame.μ.prod (volume : Measure Four)) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let E (q : Mat3 × Four) := ∑ j, ‖G.precut.apply (G.old j v) q.2‖
  let C := ∑ l, ‖G.place z l‖
  have hE : MemLp E 2 (P.frame.μ.prod (volume : Measure Four)) := by
    apply memLp_finsetSum
    intro j _
    exact (MemLp.norm (Lp.memLp (G.precut.apply (G.old j v)))).comp_measurePreserving
      (measurePreserving_snd (μ := P.frame.μ))
  apply (hE.const_smul C).of_le hM
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Four))).ae
    P.frame.uniform.2.1] with q hg
  change ‖fieldContinued G v q.1 a z q.2‖ ≤ ‖C • E q‖
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ C from Finset.sum_nonneg fun _ _ => norm_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ E q from Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact registeredPolygonFieldContinued_norm_le G v hg a z q.2


private theorem polygonRecoil_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H : Hilbert} {u : X → H.E} (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂μ := by
  let U := hu.toLp u
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) U U)]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with q hq
  rw [hq]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u q)).symm

set_option maxHeartbeats 1000000 in
/-- The original recoil section has a squared norm controlled by the
finite placement budget and the actual entered vector. The probability
Haar factor costs one. -/
theorem registeredPolygonFieldContinued_norm_sq_le (G : Feed cal P)
    (v : x.H.E) (a : QG.Canonical.PartnerFrame.Signs) (z : ScalarModel.BH.IdleLaw.Slot)
    (h : MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2
      (P.frame.μ.prod (volume : Measure Four))) :
    (‖h.toLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2)‖ : ℝ) ^ 2 ≤
      (∑ l : Option P.partnerFrame.Index, ‖G.place z l‖) ^ 2 * (P.orient : ℝ) * ‖v‖ ^ 2 := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let μ := P.frame.μ.prod (volume : Measure Four)
  let u (j : Fin P.orient) := G.precut.apply (G.old j v)
  let C : ℝ := ∑ l, ‖G.place z l‖
  let V (q : Mat3 × Four) := fieldContinued G v q.1 a z q.2
  let S (q : Mat3 × Four) := ∑ j, ‖u j q.2‖ ^ 2
  change ‖h.toLp V‖ ^ 2 ≤ C ^ 2 * P.orient * ‖v‖ ^ 2
  have hU (j : Fin P.orient) : Integrable (fun q : Four => ‖u j q‖ ^ 2) volume :=
    (Lp.memLp (u j)).integrable_norm_pow (p := 2) (by decide)
  have hS : Integrable S μ :=
    integrable_finsetSum _ fun j _ => (hU j).comp_snd P.frame.μ
  have hB : ∀ᵐ q : Mat3 × Four ∂μ, ‖V q‖ ^ 2 ≤ C ^ 2 * P.orient * S q := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Four))).ae
      P.frame.uniform.2.1] with q hq
    calc
      _ ≤ (C * ∑ j, ‖u j q.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (registeredPolygonFieldContinued_norm_le G v hq a z q.2) 2
      _ = C ^ 2 * (∑ j, ‖u j q.2‖) ^ 2 := by rw [mul_pow]
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
        simpa only [S, Finset.card_univ, Fintype.card_fin] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin P.orient => ‖u j q.2‖))
  have hUprice (j : Fin P.orient) : (∫ q : Four, ‖u j q‖ ^ 2) ≤ ‖G.old j v‖ ^ 2 := by
    have hu := polygonRecoil_norm_sq (Lp.memLp (u j))
    rw [Lp.toLp_coeFn] at hu
    rw [← hu]
    exact pow_le_pow_left₀ (norm_nonneg _) (G.precut.apply_norm _) 2
  rw [polygonRecoil_norm_sq h]
  calc
    _ ≤ ∫ q, (C ^ 2 * P.orient) * S q ∂μ :=
      integral_mono_ae (h.integrable_norm_pow (p := 2) (by decide)) (hS.const_mul _) hB
    _ = (C ^ 2 * P.orient) * ∑ j, ∫ q, ‖u j q‖ ^ 2 := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hU j).comp_snd P.frame.μ)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hs : MeasurePreserving (Prod.snd : Mat3 × Four → Four) μ volume := measurePreserving_snd
      have hm : AEStronglyMeasurable (fun q : Four => ‖u j q‖ ^ 2) (Measure.map Prod.snd μ) :=
        hs.map_eq.symm ▸ (hU j).aestronglyMeasurable
      have he := integral_map hs.measurable.aemeasurable hm
      rw [hs.map_eq] at he
      exact he.symm
    _ ≤ (C ^ 2 * P.orient) * ∑ j, ‖G.old j v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hUprice j) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (G.switch v) (by positivity)

end QG.Scalar.Integration
