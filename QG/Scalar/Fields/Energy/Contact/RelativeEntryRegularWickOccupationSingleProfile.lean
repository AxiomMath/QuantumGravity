import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

/-! The spin-summed momentum profile of the right annihilation row. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

open private countContact_join_preserving from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountFockContact
open private countContract_rows from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countOneMode_preserving from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

/-- The momentum profile before Fourier transform, including all spins of the
removed leg and the original normalized Fock wave. -/
def relativeEntry_wickSingleProfile {m : ℕ} (f : Amp) (u : Sector (1 + m))
    (p : Modes m × Space3) : ℂ :=
  ∑ i : Spins 1, conj (f p.2 (i 0)) * raw u ((fun _ => p.2), i) p.1

set_option maxHeartbeats 1000000 in
/-- The physical right profile is integrable on almost every spectator fibre
and square integrable jointly. Its transform is the original sector wave. -/
theorem relativeEntry_wickSingleProfile_spec {H : Hilbert} (S : Sectors H)
    (m : ℕ) {f : Amp} (hf : Amplitude f) {M : ℝ}
    (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ M) (v : H.E) :
    let g := relativeEntry_wickSingleProfile f (S.wave (1+m) v)
    (∀ᵐ x ∂dm m, Integrable (fun P => g (x,P))) ∧
      MemLp g 2 ((dm m).prod volume) ∧
      MemLp (fun p : Modes m × Space3 => regularRemovedFourier (fun P => g (p.1,P)) p.2)
        2 ((dm m).prod volume) ∧
      ∀ b, S.wave m (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hf b) v)
        =ᵐ[volume] fun q p => regularRemovedFourier (fun P => g ((q,p),P)) b := by
  let u := S.wave (1+m) v
  let U (p : (Modes m × Space3) × Spins 1) := raw u ((fun _ => p.1.2), p.2) p.1.1
  let F (i : Spins 1) (p : Modes m × Space3) := conj (f p.2 (i 0)) * U (p,i)
  let g := relativeEntry_wickSingleProfile f u
  have hU : MemLp U 2 (((dm m).prod volume).prod Measure.count) :=
    ((sector_memLp (S.valid (1+m) v)).comp_measurePreserving
      (countContact_join_preserving m)).const_mul _
  have hURow (i : Spins 1) : MemLp (fun p => U (p,i)) 2 ((dm m).prod volume) :=
    (memLp_two_iff_integrable_sq_norm
      (Measure.ae_count_iff.mp hU.aestronglyMeasurable.prodMk_right i)).mpr
      (Measure.ae_count_iff.mp (hU.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_left_ae i)
  have hF (i : Spins 1) : MemLp (F i) 2 ((dm m).prod volume) := by
    refine ((hURow i).norm.const_mul M).mono'
      (((hf.1 (i 0)).star.aestronglyMeasurable.comp_snd).mul (hURow i).aestronglyMeasurable) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := dm m)
      (ν := (volume : Measure Space3))).ae (hSup (i 0))] with p hp
    calc
      ‖F i p‖ = ‖f p.2 (i 0)‖ * ‖U (p,i)‖ := by simp [F]
      _ ≤ M * ‖U (p,i)‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hURows (i : Spins 1) : ∀ᵐ x ∂dm m, MemLp (fun P => U ((x,P),i)) 2 volume := by
    filter_upwards [(hURow i).aestronglyMeasurable.prodMk_left,
      ((hURow i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with x hx hix
    exact (memLp_two_iff_integrable_sq_norm hx).mpr hix
  have hInt : ∀ᵐ x ∂dm m, ∀ i, Integrable (fun P => F i (x,P)) volume := by
    rw [ae_all_iff]
    intro i
    exact (hURows i).mono fun x hx => (hf.1 (i 0)).star.integrable_mul hx
  have htransform (x : Modes m) (hx : ∀ i, Integrable (fun P => F i (x,P)) volume)
      (b : Space3) : regularRemovedFourier (fun P => g (x,P)) b =
        ∑ i : Spins 1, regularRemovedFourier (fun P => F i (x,P)) b := by
    unfold regularRemovedFourier
    simp only [show g = fun p => ∑ i, F i p from rfl, Finset.mul_sum]
    apply integral_finsetSum
    intro i _
    have hm : Measurable (fun P : Space3 => cis (-⟪P,b⟫_ℝ)) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_id.inner measurable_const).neg))
    refine (hx i).norm.mono' (hm.aestronglyMeasurable.mul (hx i).1) (ae_of_all _ fun P => ?_)
    rw [norm_mul, show ‖cis (-⟪P,b⟫_ℝ)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
  have hFourier := relativeEntry_countContact_fock_sector (S.valid (1+m) v)
    (ann := Set.univ) MeasurableSet.univ hf hSup
  simp only [Set.indicator_univ] at hFourier
  refine ⟨hInt.mono fun _ hx => integrable_finsetSum _ fun i _ => hx i,
    memLp_finsetSum _ fun i _ => hF i, hFourier.1.ae_eq ?_, ?_⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := dm m)
      (ν := (volume : Measure Space3))).ae hInt] with p hp
    exact (htransform p.1 hp p.2).symm
  · intro b
    filter_upwards [relativeEntry_countAnnihilation_translated S m hf v b,
      Measure.ae_ae_of_ae_prod hInt] with q hq hi
    funext p
    exact (hq p).trans (htransform (q,p) (Measure.ae_count_iff.mp hi p) b).symm

end QG.Scalar.Fields
