import QG.Scalar.Scattering.Transport.FieldPairEnergy
import QG.Scalar.Scattering.Delay.DelayPairProduct
import QG.Scalar.Scattering.Radial.OccupationSpectralDisintegration
import QG.Scalar.Scattering.PhaseSpace.PairTripleConservation

/-! Joint absolute continuity of spatial total and positive split phase energy. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private twoIndexEquiv from QG.Scalar.Scattering.Delay.DelayPairProduct
open private pairTimelike_massShell from QG.Scalar.Scattering.PhaseSpace.PairTripleConservation

private theorem fieldSpatialPhase_pair_quasi :
    QuasiMeasurePreserving (fun q : Shell 2 => ((total q).2, (total q).1))
      volume ((volume : Measure Space3).prod (volume : Measure ℝ)) := by
  let F (q : Shell 2) := ((total q).2, (total q).1)
  have htotal : Measurable (total (n := 2)) := by
    unfold total nullVec
    fun_prop
  have hF : Measurable F := htotal.snd.prodMk htotal.fst
  let μ := (volume : Measure Four).restrict futureCone
  let : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hvol : (volume : Measure (Shell 2)) ≪ pairSpectral := by
    have hr : (volume : Measure (Shell 2)).restrict pairTimelike = volume := by
      simpa only [occupationFirstPairTimelike_zero] using restrict_occupationFirstPairTimelike 0
    have hw : Measurable (fun q : Shell 2 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell q)) := by
      unfold onShell legMeasure
      fun_prop
    have hp : ∀ᵐ q ∂(volume : Measure (Shell 2)).restrict pairTimelike,
        ENNReal.ofReal ((2 * Real.pi)^4 * onShell q) ≠ 0 :=
      (ae_restrict_mem measurableSet_pairTimelike).mono fun q hq =>
        ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (by positivity) (onShell_pos (pairTimelike_massShell hq)))
    simpa only [pairSpectral, hr] using withDensity_absolutelyContinuous' hw.aemeasurable hp
  refine ⟨hF, Measure.AbsolutelyContinuous.mk fun U hU hnull => ?_⟩
  have hNull : ∀ᵐ z ∂(volume : Measure Space3).prod (volume : Measure ℝ), z ∉ U := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  have hswap : MeasurePreserving (Prod.swap : Four → Space3 × ℝ) volume
      ((volume : Measure Space3).prod (volume : Measure ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hproj := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := phaseTwo)
  have hp : ∀ᵐ z : Four × Angle ∂μ.prod phaseTwo, F (boostedRestPair z.1 z.2) ∉ U := by
    filter_upwards [hproj.ae (ae_restrict_mem isOpen_futureCone.measurableSet),
      hproj.ae (ae_restrict_of_ae (hswap.quasiMeasurePreserving.ae hNull))] with z hz hOut
    change (total (boostedRestPair z.1 z.2)).swap ∉ U
    rwa [total_boostedRestPair z.1 hz z.2]
  have hSpec : ∀ᵐ q ∂pairSpectral, F q ∉ U := by
    rw [pairSpectral_eq_map]
    exact (ae_map_iff measurable_boostedRestPair.aemeasurable (hF hU.compl)).mpr hp
  have hCartesian : ∀ᵐ q ∂(volume : Measure (Shell 2)), F q ∉ U := hvol.ae_le hSpec
  rw [Measure.map_apply hF hU]
  change (volume : Measure (Shell 2)) {q | F q ∈ U} = 0
  simpa only [ae_iff, not_not] using hCartesian

/-- With two active legs in distinct positive blocks, the spatial total and
phase energy have a jointly absolutely continuous law at every fixed spectator momentum. -/
theorem fieldSpatialPhase_ac (c : Constants) {g m n : ℕ} {π : SignedPhasePartition (m+n)}
    (hp : FieldBlocks g π) {B C : Finset (Fin (m+n))} (hb : (B,false) ∈ π)
    (hc : (C,false) ∈ π) (hbc : B ≠ C) (i j : Fin m)
    (hi : i.castAdd n ∈ B) (hj : j.castAdd n ∈ C) (w : Shell n) :
    (volume : Measure (Shell m)).map (fun q =>
      ((total q).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • q) w))) ≪
      (volume : Measure Space3).prod (volume : Measure ℝ) := by
  let F (q : Shell m) := ((total q).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • q) w))
  have hspatial : Measurable (fun q : Shell m => (total q).2) := by
    unfold total nullVec
    fun_prop
  have hF : Measurable F := hspatial.prodMk ((signedPhaseEnergy_continuous c π).measurable.comp
    ((fin_append_volume_preserving (V := Space3) m n).measurable.comp
      ((measurable_const_smul _).prodMk measurable_const)))
  obtain ⟨hdisj, _⟩ := fieldPairEnergy c hp hb hc hbc (i.castAdd n) (j.castAdd n) hi hj (0 : Shell (m+n))
  have hij : i ≠ j := fun h => Finset.disjoint_left.mp hdisj (h ▸ hi) hj
  let P (k : Fin m) := k = i ∨ k = j
  let Rest := {k : Fin m // ¬ P k} → Space3
  let pair := twoIndexEquiv hij
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => Space3) P
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : {k // P k} => Space3) pair
  let assemble : Rest × Shell 2 ≃ᵐ Shell m :=
    MeasurableEquiv.prodComm.trans ((reindex.prodCongr (MeasurableEquiv.refl Rest)).trans split.symm)
  have hassemble : MeasurePreserving assemble ((volume : Measure Rest).prod volume) volume :=
    ((volume_preserving_piEquivPiSubtypeProd (fun _ : Fin m => Space3) P).symm split).comp
      (((volume_measurePreserving_piCongrLeft (fun _ : {k // P k} => Space3) pair).prod
        (MeasurePreserving.id (volume : Measure Rest))).comp Measure.measurePreserving_swap)
  refine Measure.AbsolutelyContinuous.mk fun U hU hnull => ?_
  have hM : MeasurableSet {z : Rest × Shell 2 | F (assemble z) ∉ U} :=
    (hF.comp assemble.measurable) hU.compl
  have hOut : ∀ᵐ z ∂(volume : Measure Space3).prod (volume : Measure ℝ), z ∉ U := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  have hSections : ∀ᵐ u ∂(volume : Measure Rest), ∀ᵐ p ∂(volume : Measure (Shell 2)),
      F (assemble (u, p)) ∉ U := by
    apply Eventually.of_forall
    intro u
    have hselect (p : Shell 2) (k : Fin 2) :
        assemble (u,p) (pair k).val = p k := by
      change (if hk : P (pair k).val then reindex p ⟨_, hk⟩ else u ⟨_, hk⟩) = p k
      rw [dite_eq_left (pair k).property]
      exact @MeasurableEquiv.piCongrLeft_apply_apply _ _ pair (fun _ => Space3) (fun _ => inferInstance) p k
    have hrest (p : Shell 2) (k : {k // ¬ P k}) : assemble (u,p) k.val = u k := by
      change (if hk : P k.val then reindex p ⟨_, hk⟩ else u ⟨_, hk⟩) = u k
      rw [dite_eq_right k.property]
    have hsp (p : Shell 2) : (total (assemble (u,p))).2 =
        p 0 + p 1 + ∑ k : {k // ¬ P k}, u k := by
      simp only [total, Prod.snd_sum, nullVec]
      rw [← Fintype.sum_subtype_add_sum_subtype P (assemble (u,p)), ← pair.sum_comp]
      simp only [hselect, Fin.sum_univ_two, hrest]
    let full (p : Shell 2) := Fin.append (assemble (u,p)) (c.hbar • w)
    have hscaled (p : Shell 2) : c.hbar⁻¹ • full p =
        Fin.append (c.hbar⁻¹ • assemble (u,p)) w := by
      funext k
      cases k using Fin.addCases <;>
        simp only [full, Fin.append_left, Fin.append_right, Pi.smul_apply, inv_smul_smul₀ c.quantum.ne']
    obtain ⟨_, D, hD⟩ := fieldPairEnergy c hp hb hc hbc (i.castAdd n) (j.castAdd n) hi hj (full 0)
    let a := ∑ k ∈ B.erase (i.castAdd n), full 0 k
    let b := ∑ k ∈ C.erase (j.castAdd n), full 0 k
    have henergy (p : Shell 2) : (F (assemble (u,p))).2 = D + (‖p 0 + a‖ + ‖p 1 + b‖) := by
      change signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • assemble (u,p)) w) = _
      rw [← hscaled, hD (full p)]
      · have h0 := hselect p 0
        have h1 := hselect p 1
        change assemble (u,p) i = p 0 at h0
        change assemble (u,p) j = p 1 at h1
        simp only [full, Fin.append_left, h0, h1, a, b]
      · intro k hkᵢ hkⱼ
        cases k using Fin.addCases with
        | left k =>
          have hk : ¬ P k := fun h => h.elim
            (fun e => hkᵢ (congrArg (Fin.castAdd n) e)) (fun e => hkⱼ (congrArg (Fin.castAdd n) e))
          simp only [full, Fin.append_left, hrest _ ⟨k,hk⟩]
        | right k => simp only [full, Fin.append_right]
    let δ : Shell 2 := ![a,b]
    let e : Space3 × ℝ := ((∑ k : {k // ¬ P k}, u k) - a - b, D)
    have hEq (p : Shell 2) : F (assemble (u,p)) = ((total (p + δ)).2, (total (p + δ)).1) + e := by
      apply Prod.ext
      · change (total (assemble (u,p))).2 = (total (p + δ)).2 + e.1
        rw [hsp]
        simp only [total, Fin.sum_univ_two, Prod.snd_add, nullVec, Pi.add_apply, δ, e,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        abel
      · change (F (assemble (u,p))).2 = (total (p + δ)).1 + e.2
        rw [henergy]
        simp only [total, Fin.sum_univ_two, Prod.fst_add, nullVec, Pi.add_apply, δ, e,
          Matrix.cons_val_zero, Matrix.cons_val_one, add_comm D]
    have hShift : MeasurePreserving (fun z : Space3 × ℝ => z + e)
        ((volume : Measure Space3).prod (volume : Measure ℝ)) (volume.prod volume) :=
      measurePreserving_add_right _ e
    have h := (measurePreserving_add_right (volume : Measure (Shell 2)) δ).quasiMeasurePreserving.ae
      (fieldSpatialPhase_pair_quasi.ae (hShift.quasiMeasurePreserving.ae hOut))
    exact h.mono fun p hp' => by
      rw [hEq]
      exact hp'
  have hAvoid := (hassemble.symm assemble).quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hM).mpr hSections)
  rw [Measure.map_apply hF hU]
  have hAvoid' : ∀ᵐ p ∂(volume : Measure (Shell m)), F p ∉ U := by
    simpa only [assemble.apply_symm_apply] using hAvoid
  change (volume : Measure (Shell m)) {q | F q ∈ U} = 0
  simpa only [ae_iff, not_not] using hAvoid'

end QG.Scalar.Scattering
