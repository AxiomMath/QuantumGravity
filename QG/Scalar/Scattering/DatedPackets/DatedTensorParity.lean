import QG.Scalar.Scattering.DatedPackets.DatedGapDaughters
import QG.Scalar.Scattering.DatedPackets.DatedScalarShear
import QG.Scalar.Scattering.DatedPackets.FieldJoin
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Scattering.Products.SingleRange

/-! The scalar parent contributes no ordered two-tensor daughter coefficient. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private fieldJoinAppend fieldJoinAppend_preserving from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin
open private tensorScalarSector tensorScalarValue from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private orderedPlaneCoefficient from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact

variable {c : Constants} {x : Realized c} {S : Sectors x.H}

private theorem parity_single_wave (p : Packets x) (hF : x.F = S.fock c.hbar)
    {f : Amp} (hf : Amplitude f) :
    S.wave 1 (p.single f) =ᵐ[volume] oneBody f := by
  change (S.fock c.hbar).wave 1 (p.single f) =ᵐ[volume] _
  rw [← hF]
  exact single_wave p hf

private theorem parity_join_wave (p : Packets x) (hF : x.F = S.fock c.hbar)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfTT : TensorOnly f) (hgTT : TensorOnly g) :
    ∀ᵐ k ∂volume, ∀ a : Spins 2, (a 0 = sc ∨ a 1 = sc) →
      S.wave 2 ((orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g))) k a = 0 := by
  have he := (fieldJoinAppend_preserving 1 1).symm (fieldJoinAppend 1 1)
  have hProduct : addSlot (S.wave 1 (p.single f)) (S.wave 1 (p.single g)) =ᵐ[volume]
      addSlot (oneBody f) (oneBody g) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving).ae
      (parity_single_wave p hF hf),
      (Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving).ae
        (parity_single_wave p hF hg)] with k h₀ h₁
    change S.wave 1 (p.single f) (k ∘ Fin.castAdd 1) = oneBody f (k ∘ Fin.castAdd 1) at h₀
    change S.wave 1 (p.single g) (k ∘ Fin.natAdd 1) = oneBody g (k ∘ Fin.natAdd 1) at h₁
    funext a
    simp only [addSlot, ← Function.comp_def, h₀, h₁]
  have hCoord {v : Amp} (hv : TensorOnly v) (i : Fin 2) :
      ∀ᵐ k : Shell 2 ∂volume, v (k i) sc = 0 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 2 => (volume : Measure Space3))
      (i := i)).eventually hv
  filter_upwards [orderedSplit_adjoint_wave S 1 1 (p.single f) (p.single g),
    symmetrize_ae_congr hProduct, ae_all_iff.mpr (hCoord hfTT), ae_all_iff.mpr (hCoord hgTT)]
    with k hk hp h₀ h₁ a ha
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, a i = sc := ha.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
  have hSum : (∑ σ : Equiv.Perm (Fin 2), f (k (σ 0)) (a (σ 0)) * g (k (σ 1)) (a (σ 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    have hScalar : a (σ (σ.symm i)) = sc := by simpa only [Equiv.apply_symm_apply] using hi
    have hCases : σ.symm i = 0 ∨ σ.symm i = 1 := by omega
    rcases hCases with h | h
    · rw [h] at hScalar
      rw [hScalar, h₀, zero_mul]
    · rw [h] at hScalar
      rw [hScalar, h₁, mul_zero]
  rw [hk]
  simp only [Pi.smul_apply, hp]
  change _ • ((∑ σ : Equiv.Perm (Fin 2), f (k (σ 0)) (a (σ 0)) *
    g (k (σ 1)) (a (σ 1))) / _) = (0 : ℂ)
  rw [hSum, zero_div, smul_zero]

private theorem parity_sectorInner_zero {v w : Sector 2}
    (hv : ∀ᵐ k ∂volume, ∀ a : Spins 2, a 0 ≠ sc → a 1 ≠ sc → v k a = 0)
    (hw : ∀ᵐ k ∂volume, ∀ a : Spins 2, (a 0 = sc ∨ a 1 = sc) → w k a = 0) :
    sectorInner v w = 0 := by
  unfold sectorInner
  calc
    _ = ∫ _ : Shell 2, (0 : ℂ) := by
      apply integral_congr_ae
      filter_upwards [hv, hw] with k h₀ h₁
      change (∑ a, conj (v k a) * w k a) = 0
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : a 0 = sc ∨ a 1 = sc
      · rw [h₁ a ha, mul_zero]
      · obtain ⟨ha₀, ha₁⟩ := not_or.mp ha
        simp [h₀ a ha₀ ha₁]
    _ = 0 := by simp

private theorem parity_gap_wave (p : Packets x) (hF : x.F = S.fock c.hbar)
    {u : Amp} (hu : Amplitude u) (hs : ScalarOnly u)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ a : Spins 2, a 0 ≠ sc → a 1 ≠ sc →
      datedGapRow c cut D n (S.wave 1 (p.single u)) k a = 0 := by
  let μ : Measure Space3 := volume
  have hAdd : Measure.QuasiMeasurePreserving (fun z : Space3 × Space3 => z.1 + z.2)
      (μ.prod μ) μ := by
    have ht : MeasurePreserving (fun z : Space3 × Space3 => (z.1, z.1 + z.2))
        (μ.prod μ) (μ.prod μ) := by
      simpa only [add_comm] using measurePreserving_prod_add_right μ μ
    exact Measure.quasiMeasurePreserving_snd.comp ht.quasiMeasurePreserving
  have hPair := volume_preserving_piFinTwo (fun _ : Fin 2 => Space3)
  have hSum : Measure.QuasiMeasurePreserving (fun k : Shell 2 => k 0 + k 1) volume μ :=
    hAdd.comp hPair.quasiMeasurePreserving
  have hSingle := (volume_preserving_funUnique (Fin 1) Space3).symm
    (MeasurableEquiv.funUnique (Fin 1) Space3)
  filter_upwards [(hSingle.quasiMeasurePreserving.comp hSum).ae (parity_single_wave p hF hu),
    hSum.ae hs] with k hk hScalar a h₀ h₁
  change S.wave 1 (p.single u) (fun _ => k 0 + k 1) = oneBody u (fun _ => k 0 + k 1) at hk
  unfold datedGapRow
  rw [hk]
  suffices (∑ t : Component,
      orderedPlaneCoefficient c cut D n (k 0, k 1) (a 0) (a 1) t *
        oneBody u (fun _ => k 0 + k 1) (fun _ => t)) = 0 by rw [this, mul_zero]
  apply Finset.sum_eq_zero
  intro t _
  rcases ha : a 0 with ⟨i, j⟩ | ⟨⟩
  · rcases hb : a 1 with ⟨l, m⟩ | ⟨⟩
    · rcases t with ⟨v, w⟩ | ⟨⟩
      · exact mul_eq_zero.mpr (Or.inr (hScalar v w))
      · simp [orderedPlaneCoefficient]
    · exact (h₁ hb).elim
  · exact (h₀ ha).elim

/-- The shear opening and every scheduled gap row are orthogonal to a
two-tensor join when the incident wave is scalar. -/
theorem datedTensor_parity (p : Packets x) (hF : x.F = S.fock c.hbar)
    {A : Shear c} {T : Op x.H} (hT : OrderedVertex S A T) (white : WhiteBasis)
    {u f g : Amp} (hu : Amplitude u) (hs : ScalarOnly u) (hf : Amplitude f) (hg : Amplitude g)
    (hfTT : TensorOnly f) (hgTT : TensorOnly g) :
    ⟪p.single u, (orderedOpening S T).adjoint (orderedPure (p.single f) (p.single g))⟫_ℂ = 0 ∧
      ∀ (cut : ShearCut) (D : RareGapCut) (n : ℕ),
        ⟪datedGapDaughters p S cut D n (p.single u),
          (orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g))⟫_ℂ = 0 := by
  let w := (orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g))
  have hw := parity_join_wave p hF hf hg hfTT hgTT
  constructor
  · have hCount (m : ℕ) (hm : m ≠ 2) : S.wave m w =ᵐ[volume] 0 := by
      have h := orderedCount_wave_other S hm w
      rwa [show orderedCount S 2 w = w from orderedSplit_adjoint_count S 1 1 _] at h
    have hs₁ (v : x.H.E) : (S.scaling 1).symm v = v := by
      apply (S.scaling 1).injective
      rw [LinearIsometryEquiv.apply_symm_apply, S.scaling_one]
    have hShear := datedScalar_shear_positive p hT white hF (L := 1) zero_lt_one hu hs
    have hDilate : dilate 1 u = u := by
      funext k a
      simp [dilate]
    rw [hs₁, hDilate, one_smul] at hShear
    have hOnly : ∀ᵐ k ∂volume, ∀ a : Spins 2, a 0 ≠ sc → a 1 ≠ sc →
        S.wave 2 (orderedCount S 2 (T (p.single u))) k a = 0 := by
      filter_upwards [hShear] with k hk a ha hb
      rw [hk]
      rcases h₀ : a 0 with ⟨i, j⟩ | ⟨⟩ <;> rcases h₁ : a 1 with ⟨l, m⟩ | ⟨⟩
      · simp [tensorScalarSector, tensorScalarValue, h₀, h₁]
      · exact (hb h₁).elim
      · exact (ha h₀).elim
      · exact (ha h₀).elim
    rw [ContinuousLinearMap.adjoint_inner_right, orderedOpening, ContinuousLinearMap.comp_apply,
      ← orderedSplit_count, ← ContinuousLinearMap.adjoint_inner_right]
    change ⟪orderedCount S 2 (T (p.single u)), w⟫_ℂ = 0
    rw [sector_only_pairing S hCount]
    exact parity_sectorInner_zero hOnly hw
  · intro cut D n
    change ⟪datedGapDaughters p S cut D n (p.single u), w⟫_ℂ = 0
    rw [← inner_conj_symm, datedGapDaughters_inner p hF]
    have hZero : sectorInner (datedGapRow c cut D n (S.wave 1 (p.single u))) (S.wave 2 w) = 0 :=
      parity_sectorInner_zero (parity_gap_wave p hF hu hs cut D n) hw
    rw [sectorInner, ← integral_conj]
    simpa [sectorInner, _root_.map_sum, map_mul, mul_comm] using hZero

end QG.Scalar.Scattering
