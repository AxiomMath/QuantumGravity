import QG.Scalar.Fields.Transfers.MovingDistinguishedPhysicalTransfer
import QG.Boson.Cone

/-! Spatial conservation of the original distinguished midpoint test.
The computed charge includes every unchanged spectator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition
open private movingDistinguishedJoin movingDistinguishedJoin_preserving
  from QG.Scalar.Fields.Transfers.MovingDistinguishedCoordinates

variable {H : Hilbert} {d e n : ℕ}

private def movingDistinguishedEndMomentum (h : ℝ)
    (p : MovingDistinguishedActive d × (Space3 × Modes n)) : Space3 :=
  h • ((p.2.1 + ∑ i : Fin d, p.1.2.1 i) + ∑ j : Fin n, p.2.2.1 j)

private theorem movingDistinguished_join_momentum (h : ℝ)
    (p : MovingDistinguishedActive d × (Space3 × Modes n)) :
    (freeTotal h (joinEquiv 1 (d+n) (movingDistinguishedJoin d n p)).1).2 =
      movingDistinguishedEndMomentum h p := by
  have hJoin : movingDistinguishedJoin d n p = ((fun _ => p.2.1,p.1.1),join p.1.2 p.2.2) := by
    change ((fun _ => p.2.1,p.1.1),joinEquiv d n (p.1.2,p.2.2)) = _
    rw [joinEquiv_apply]
  rw [hJoin, freeTotal_space, joinEquiv_apply, Fin.sum_univ_add]
  simp only [Removal.join, Fin.append_left, Fin.append_right, Fin.sum_univ_one]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, movingDistinguishedEndMomentum,
    smul_add, Finset.smul_sum, add_assoc]

private theorem movingDistinguished_momentum_conserved (h : ℝ)
    (p : (MovingDistinguishedActive d × (Space3 × Modes n)) × MovingDistinguishedActive e) :
    movingDistinguishedEndMomentum h (movingDistinguishedIncoming p) =
      movingDistinguishedEndMomentum h p.1 := by
  unfold movingDistinguishedEndMomentum movingDistinguishedIncoming
  simp only [movingDistinguishedPhysicalTransfer, div_one, one_smul]
  congr 2
  abel

private theorem movingDistinguished_additive_spatial (S : Sectors H) (h : ℝ)
    {B : Set Space3} (hB : MeasurableSet B) {a : Space3 → ℝ} (ha : Measurable a)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (u : H.E) :
    let Q := (S.fock h).charge.P (Prod.snd ⁻¹' B)
    let A := (sharpAdditiveObservable a ha).spectral S
    A.bounded f (Q u) = Q (A.bounded f u) := by
  intro Q A
  apply S.ext
  intro j
  filter_upwards [(sharpAdditiveObservable a ha).spectral_bounded S hf j (Q u),
    (sharpAdditiveObservable a ha).spectral_bounded S hf j u,
    (S.fock h).particles _ (measurable_snd hB) j u,
    (S.fock h).particles _ (measurable_snd hB) j (A.bounded f u)] with p h₁ h₂ h₃ h₄
  rw [h₁]
  change S.wave j (Q (A.bounded f u)) p =
    (if freeTotal h p ∈ Prod.snd ⁻¹' B then S.wave j (A.bounded f u) p else 0) at h₄
  rw [h₄]
  change S.wave j (Q u) p = (if freeTotal h p ∈ Prod.snd ⁻¹' B then S.wave j u p else 0) at h₃
  change S.wave j (A.bounded f u) p = _ at h₂
  rw [h₃, h₂]
  split <;> simp

private theorem movingDistinguished_prepare_spatial (S : Sectors H) (h : ℝ)
    (G : MovingDistinguishedGuard) {B : Set Space3} (hB : MeasurableSet B) (u : H.E) :
    let Q := (S.fock h).charge.P (Prod.snd ⁻¹' B)
    G.prepare S (Q u) = Q (G.prepare S u) := by
  simp only [MovingDistinguishedGuard.prepare, MovingDistinguishedGuard.softOp,
    ContinuousLinearMap.comp_apply]
  rw [movingDistinguished_additive_spatial S h hB G.softMeas G.softProfile_borel,
    movingDistinguished_additive_spatial S h hB G.hardMeas
      ⟨G.hardProfile_meas, G.hardNorm, G.hardProfile_bound⟩]

private theorem movingDistinguished_guardedMomentum_wave (S : Sectors H) (h : ℝ)
    (G : MovingDistinguishedGuard) {B : Set Space3} (hB : MeasurableSet B) (v : H.E) :
    let Q := (S.fock h).charge.P (Prod.snd ⁻¹' B)
    ∀ᵐ p ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n)),
      movingDistinguishedDividedWave G.hard G.soft
        (S.wave (1+(d+n)) (G.prepare S (Q v))) p =
      if movingDistinguishedEndMomentum h p ∈ B then
        movingDistinguishedDividedWave G.hard G.soft (S.wave (1+(d+n)) (G.prepare S v)) p else 0 := by
  intro Q
  rw [movingDistinguished_prepare_spatial S h G hB]
  let v' := G.prepare S v
  let P := (movingDistinguishedJoin d n).trans (joinEquiv 1 (d+n))
  have hJ : MeasurePreserving (joinEquiv 1 (d+n)) ((dm 1).prod (dm (d+n))) (dm (1+(d+n))) := by
    simpa only [funext (joinEquiv_apply (d := 1) (n := d+n)), Function.uncurry_def] using
      join_preserving 1 (d+n)
  have hP := (hJ.comp (movingDistinguishedJoin_preserving d n)).quasiMeasurePreserving
  have hWave := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Shell (1+(d+n))))) (ν := (Measure.count : Measure (Spins (1+(d+n)))))).ae
    ((S.fock h).particles _ (measurable_snd hB) (1+(d+n)) v')
  filter_upwards [hP.ae hWave] with p hp
  change S.wave (1+(d+n)) (Q v') (P p).1 =
    if (freeTotal h (P p).1).2 ∈ B then S.wave (1+(d+n)) v' (P p).1 else 0 at hp
  rw [show (freeTotal h (P p).1).2 = movingDistinguishedEndMomentum h p from
    movingDistinguished_join_momentum h p] at hp
  by_cases he : movingDistinguishedEndMomentum h p ∈ B
  · rw [ite_eq_left he] at hp ⊢
    simp only [P, Q, v', MeasurableEquiv.trans_apply] at hp
    simp only [movingDistinguishedDividedWave, movingDistinguishedSoftWave,
      movingDistinguishedCoordinates, movingDistinguishedWave, raw, ← joinEquiv_apply, hp]
  · rw [ite_eq_right he] at hp ⊢
    simp only [P, Q, v', MeasurableEquiv.trans_apply] at hp
    simp only [movingDistinguishedDividedWave, movingDistinguishedSoftWave,
      movingDistinguishedCoordinates, movingDistinguishedWave, raw, ← joinEquiv_apply, hp,
      Pi.zero_apply, mul_zero]

set_option maxHeartbeats 1100000 in
/-- Both guarded distinguished branches commute with every Borel
spatial-charge projection on the full original Fock space. -/
theorem movingDistinguished_physicalMomentum (S : Sectors H) (h : ℝ)
    (G₁ G₂ : MovingDistinguishedGuard) (K : ∀ n, MovingDistinguishedKernel d e n) (T : Op H)
    (hT : ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S
      (G₁.prepare S u) (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft
        (movingDistinguishedPhysicalTransfer 1 1) K)
    {B : Set Space3} (hB : MeasurableSet B) :
    Commute T ((S.fock h).charge.P (Prod.snd ⁻¹' B)) := by
  let Q := (S.fock h).charge.P (Prod.snd ⁻¹' B)
  ext v : 1
  apply ext_inner_left ℂ
  intro u
  change ⟪u,T (Q v)⟫_ℂ = ⟪u,Q (T v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left Q,
    ((S.fock h).charge.symm _ (measurable_snd hB)).adjoint_eq, hT, hT]
  unfold movingDistinguishedDividedForm
  apply tsum_congr
  intro n
  let μ := movingDistinguishedActiveMeasure d
  let ν := movingDistinguishedActiveMeasure e
  let q := movingDistinguishedPhysicalTransfer (d := d) (e := e) 1 1
  let U (u : H.E) := movingDistinguishedDividedWave G₁.hard G₁.soft (S.wave (1+(d+n)) (G₁.prepare S u))
  let V (v : H.E) := movingDistinguishedDividedWave G₂.hard G₂.soft (S.wave (1+(e+n)) (G₂.prepare S v))
  let Vf (p : MovingDistinguishedActive e × (Space3 × Modes n)) :=
    if movingDistinguishedEndMomentum h p ∈ B then V v p else 0
  have hV : movingDistinguishedTransfer ν q (K n) (V (Q v)) =ᵐ[μ.prod (volume.prod (dm n))]
      movingDistinguishedTransfer ν q (K n) Vf :=
    movingDistinguishedTransfer_congr μ ν (dm n) (movingDistinguishedPhysicalTransfer_measurable 1 1)
      (K n) (movingDistinguished_guardedMomentum_wave S h G₂ hB v)
  change (∫ p, conj (U u p) * movingDistinguishedTransfer ν q (K n) (V (Q v)) p
      ∂μ.prod (volume.prod (dm n))) =
    ∫ p, conj (U (Q u) p) * movingDistinguishedTransfer ν q (K n) (V v) p
      ∂μ.prod (volume.prod (dm n))
  apply integral_congr_ae
  filter_upwards [movingDistinguished_guardedMomentum_wave (d := d) (n := n) S h G₁ hB u, hV] with p hu hv
  change U (Q u) p = (if movingDistinguishedEndMomentum h p ∈ B then U u p else 0) at hu
  rw [hu, hv]
  have hMove : movingDistinguishedTransfer ν q (K n) Vf p =
      if movingDistinguishedEndMomentum h p ∈ B then movingDistinguishedTransfer ν q (K n) (V v) p else 0 := by
    unfold movingDistinguishedTransfer
    by_cases hp : movingDistinguishedEndMomentum h p ∈ B
    · rw [ite_eq_left hp]
      apply integral_congr_ae
      filter_upwards with a
      change K n (p,a) * Vf (movingDistinguishedIncoming (p,a)) =
        K n (p,a) * V v (movingDistinguishedIncoming (p,a))
      dsimp only [Vf]
      rw [movingDistinguished_momentum_conserved, ite_eq_left hp]
    · rw [ite_eq_right hp]
      calc
        _ = ∫ _ : MovingDistinguishedActive e, (0 : ℂ) ∂ν := by
          apply integral_congr_ae
          filter_upwards with a
          change K n (p,a) * Vf (movingDistinguishedIncoming (p,a)) = 0
          dsimp only [Vf]
          rw [movingDistinguished_momentum_conserved, ite_eq_right hp, mul_zero]
        _ = 0 := integral_zero _ _
  rw [hMove]
  split <;> simp

end QG.Scalar.Fields
