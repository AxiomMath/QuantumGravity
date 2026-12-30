import QG.Scalar.Fields.Occupation.OccupiedMixedRow
import QG.Boson.Removal.Normal

/-! Coherent readback of the physical mixed Wick row. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Removal
open private SplitPlane splitMeasure incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private cubicMixedInJoin cubicMixedOutJoin cubicMixedInJoin_measurable
  cubicMixedOutJoin_measurable cubicMixedInJoin_map_le cubicMixedOutJoin_map_le
  mixedPullback_qmp from QG.Scalar.Fields.Occupation.OccupiedMixedColumns
open private cubicMixedMajorant cubicMixedMajorant_memLp
  cubicMixedPlane_measurable from QG.Scalar.Fields.Occupation.OccupiedMixedRow
open private cutCombination_valid from QG.Scalar.Fields.Occupation.OccupiedCreationPhase
open private exponentialIntegral from QG.Boson.Removal.Normal
open private tensor tensor_mem from QG.Boson.PlaneSquare

variable {H : Hilbert} {h : ℝ} (F : Fock H h) {g w : Amp}

private theorem mixedCoherentIn_ae (hw : Amplitude w) (m : ℕ) (a : Component) :
    ∀ᵐ p : Space3 × Modes m ∂incidentMeasure (dm m),
      raw (F.wave (1 + m) (F.expVec w)) (fun _ => p.1, fun _ => a) p.2 =
        w p.1 a * exponentialSector w m p.2.1 p.2.2 := by
  have hm := mixedPullback_qmp (cubicMixedInJoin_measurable (m := m) a) (cubicMixedInJoin_map_le a)
  have hfst := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (1 + m))))
    (ν := (Measure.count : Measure (Spins (1 + m))))
  filter_upwards [hm.ae (hfst.ae (F.exponential w hw (1 + m)))] with p hp
  change (mixedRemovalFactor 1 m : ℂ) * F.wave (1 + m) (F.expVec w)
    (cubicMixedInJoin a p).1 (cubicMixedInJoin a p).2 = _
  rw [congrFun hp (cubicMixedInJoin a p).2]
  change raw (exponentialSector w (1 + m)) (fun _ => p.1, fun _ => a) p.2 = _
  rw [raw_exponential, modeProd, Fin.prod_univ_one]

private theorem mixedCoherentOut_ae (hg : Amplitude g) (m : ℕ) (a : Spins 2) :
    ∀ᵐ p : SplitPlane × Modes m ∂splitMeasure (dm m),
      raw (F.wave (2 + m) (F.expVec g)) (![p.1.1, p.1.2], a) p.2 =
        g p.1.1 (a 0) * g p.1.2 (a 1) * exponentialSector g m p.2.1 p.2.2 := by
  have hm := mixedPullback_qmp (cubicMixedOutJoin_measurable (m := m) a) (cubicMixedOutJoin_map_le a)
  have hfst := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (2 + m))))
    (ν := (Measure.count : Measure (Spins (2 + m))))
  filter_upwards [hm.ae (hfst.ae (F.exponential g hg (2 + m)))] with p hp
  change (mixedRemovalFactor 2 m : ℂ) * F.wave (2 + m) (F.expVec g)
    (cubicMixedOutJoin a p).1 (cubicMixedOutJoin a p).2 = _
  rw [congrFun hp (cubicMixedOutJoin a p).2]
  change raw (exponentialSector g (2 + m)) (![p.1.1, p.1.2], a) p.2 = _
  rw [raw_exponential, modeProd, Fin.prod_univ_two]
  rfl

private def mixedCoherentPlane (c : Constants) (cut : ShearCut) (j : ℕ) (a : Spins 3)
    (g w : Amp) (q : SplitPlane) : ℂ :=
  cubicLabMixed c cut j (cubicMixedPlane q) a *
    (conj (g q.1 (a 0)) * conj (g q.2 (a 1)) * w (q.1 + q.2) (a 2))

private theorem mixedCoherentPlane_integrable (c : Constants) (cut : ShearCut) (j : ℕ)
    (a : Spins 3) (hg : Amplitude g) (hw : Amplitude w) :
    Integrable (mixedCoherentPlane c cut j a g w) volume := by
  let K := fun q : SplitPlane => cubicLabMixed c cut j (cubicMixedPlane q) a
  let U := fun q : SplitPlane => K q * conj (g q.2 (a 1))
  have hK : Measurable K := (cubicLabMixed_measurable c cut j a).comp cubicMixedPlane_measurable
  have hUmeas : AEStronglyMeasurable U volume :=
    hK.aestronglyMeasurable.mul ((hg.1 (a 1)).star.aestronglyMeasurable.comp_quasiMeasurePreserving
      (by rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd))
  have hT : MeasurePreserving (fun q : SplitPlane => (q.1, q.1 + q.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_prod_add (volume : Measure Space3) volume
  have hB := tensor_mem ((hg.1 (a 0)).star) (hw.1 (a 2))
  have hV := hB.comp_measurePreserving hT
  have hU : MemLp U 2 volume := by
    refine (tensor_mem (cubicMixedMajorant_memLp c cut) (hg.1 (a 1)).norm).mono hUmeas ?_
    exact ae_of_all _ fun q => by
      dsimp [U, tensor]
      rw [norm_mul, Complex.norm_conj, abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (((cubicLabMixed_majorant c).choose_spec.2 cut j (cubicMixedPlane q) a).trans (le_abs_self _))
        (norm_nonneg _)
  refine (hU.integrable_mul hV).congr (ae_of_all _ fun q => ?_)
  simp only [U, K, tensor, Function.comp_apply, mixedCoherentPlane, Pi.mul_apply, Pi.star_apply,
    Complex.star_def]
  ring

private theorem cubicMixedSpinBlock_coherent (c : Constants) (cut : ShearCut) (j m : ℕ)
    (a : Spins 3) (hg : Amplitude g) (hw : Amplitude w) :
    ⟪F.expVec g, cubicMixedSpinBlock F c cut j m a (F.expVec w)⟫_ℂ =
      (∫ q, mixedCoherentPlane c cut j a g w q) * (pairAmp g w ^ m / m.factorial) := by
  rw [cubicMixedSpinBlock_inner]
  let B (p : Modes m) := conj (exponentialSector g m p.1 p.2) * exponentialSector w m p.1 p.2
  calc
    _ = ∫ p : SplitPlane × Modes m, mixedCoherentPlane c cut j a g w p.1 * B p.2
        ∂splitMeasure (dm m) := by
      apply integral_congr_ae
      filter_upwards [mixedCoherentOut_ae F hg m ![a 0, a 1],
        (splitIncident_quasiPreserving (dm m)).ae (mixedCoherentIn_ae F hw m (a 2))] with p hu hv
      change raw (F.wave (1 + m) (F.expVec w)) (fun _ => p.1.1 + p.1.2, fun _ => a 2) p.2 =
        w (p.1.1 + p.1.2) (a 2) * exponentialSector w m p.2.1 p.2.2 at hv
      rw [hu, hv]
      simp only [B, mixedCoherentPlane, map_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    _ = _ := by rw [integral_prod_mul, show (∫ p, B p ∂dm m) = _ from exponentialIntegral hg hw,
      exponential_inner]

/-- Finite occupation truncation keeps exactly the corresponding partial
coherent overlap. The active contribution is the canonical white mixed cubic. -/
theorem cubicMixedRaise_coherent (c : Constants) (cut : ShearCut) (j N : ℕ)
    (hg : Amplitude g) (hw : Amplitude w) :
    ⟪F.expVec g, cubicMixedRaise F c cut j N (F.expVec w)⟫_ℂ =
      (3 * ∫ q, cubicPlaneContraction (cubicLabWhiteShell c cut j)
        ![cubicCreationTest g, cubicCreationTest g, cubicAnnihilationTest w] q) *
        ∑ m ∈ Finset.range (N - 1), pairAmp g w ^ m / m.factorial := by
  simp only [cubicMixedRaise, _root_.sum_apply, inner_sum, cubicMixedSpinBlock_coherent F c cut j _ _ hg hw]
  simp_rw [← Finset.sum_mul, ← integral_finsetSum _ (fun a _ => mixedCoherentPlane_integrable c cut j a hg hw)]
  simp_rw [mixedCoherentPlane, cubicLabMixed_plane c cut j hg hg hw]
  rw [Finset.mul_sum]

private theorem mixedCutCombination_real {c : Constants} {H : Hilbert} {F : Fock H c.hbar}
    (W : CutField c H F) {n : ℕ} (a : Fin n → ℝ) : RealSection (combination W.basis a) := by
  refine ⟨cutCombination_valid W a, ?_⟩
  filter_upwards [ae_all_iff.2 (fun i : Fin n => (W.frame.1 i.val).2)] with k hk
  funext b
  simp only [realMate, combination, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, map_sum,
    map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i _ => congrArg ((a i : ℂ) * ·) (congrFun (hk i) b)

theorem cubicMixed_cutJoint_realDerivative {c : Constants} {H : Hilbert} {F : Fock H c.hbar}
    (W : CutField c H F) {n : ℕ} (a : Fin n → ℝ) {g w : Amp}
    (hg : Amplitude g) (hw : Amplitude w) :
    let f := combination W.basis a
    let A := ∫ k, ∑ b, cubicCreationTest g k b * f (-k) b
    let B := ∫ k, ∑ b, cubicAnnihilationTest w k b * f (-k) b
    Complex.I ^ 3 * iteratedDeriv 3 (fun t : ℝ =>
      Complex.exp (((t : ℂ) ^ 2 / 2) * pairAmp f f - pairAmp g w) *
        ⟪F.expVec g, (W.joint n).bounded
          (fun x => Complex.exp (-Complex.I * (∑ i, (t * a i) * x i : ℝ))) (F.expVec w)⟫_ℂ) 0 =
      A ^ 3 + 3 * A ^ 2 * B + 3 * A * B ^ 2 + B ^ 3 := by
  dsimp only
  have hf := mixedCutCombination_real W a
  have he : (fun t : ℝ =>
      Complex.exp (((t : ℂ) ^ 2 / 2) * pairAmp (combination W.basis a) (combination W.basis a) -
          pairAmp g w) *
        ⟪F.expVec g, (W.joint n).bounded
          (fun x => Complex.exp (-Complex.I * (∑ i, (t * a i) * x i : ℝ))) (F.expVec w)⟫_ℂ) =
      cubicNormalCharacteristic F g (combination W.basis a) w := by
    funext t
    exact (cubicNormalCharacteristic_cutJoint W a hg hw t).trans
      (cubicNormalCharacteristic_eq F hg hf.1 hw t).symm
  rw [he]
  exact cubicMixed_realDerivative F hg hf hw

end QG.Scalar.Fields.OccupiedSandwich
