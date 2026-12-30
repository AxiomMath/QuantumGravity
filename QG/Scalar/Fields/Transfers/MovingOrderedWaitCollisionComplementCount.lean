import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionComplement

/-! The second binomial normalization, for hard occupation conditional
on a fixed soft annular occupation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private exists_trialPattern_perm trialActivePattern_perm
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount

private def complementPerm (p : ℕ) {q : ℕ} (e : Equiv.Perm (Fin q)) :
    Shell p × Shell q ≃ᵐ Shell p × Shell q :=
  (MeasurableEquiv.refl (Shell p)).prodCongr (trialShellPerm e)

private theorem complementPerm_apply (p : ℕ) {q : ℕ} (e : Equiv.Perm (Fin q))
    (z : Shell p × Shell q) :
    complementPerm p e z = (z.1,z.2 ∘ e) := by
  change (z.1, trialShellPerm e z.2) = (z.1,z.2 ∘ e)
  rw [show trialShellPerm e z.2 = z.2 ∘ e from funext (trialShellPerm_apply e z.2)]

private theorem complementPerm_preserving {V : Set Space3} (hV : MeasurableSet V)
    (p : ℕ) {q : ℕ} (e : Equiv.Perm (Fin q)) :
    MeasurePreserving (complementPerm p e) (trialAnnularMeasure V p q) (trialAnnularMeasure V p q) :=
  (MeasurePreserving.id _).prod (trialShellPerm_annulus_preserving hV.compl e)

private theorem complementCount_lintegral_perm {p q : ℕ} {V W : Set Space3}
    (hV : MeasurableSet V) (hW : MeasurableSet W) (I : Finset (Fin q))
    (e : Equiv.Perm (Fin q)) {f : Shell p × Shell q → ℝ≥0∞}
    (he : ∀ᵐ z ∂trialAnnularMeasure V p q, f (z.1,z.2 ∘ e) = f z) :
    ∫⁻ z in Prod.snd ⁻¹' trialActivePattern W I, f z ∂trialAnnularMeasure V p q =
      ∫⁻ z in Prod.snd ⁻¹' trialActivePattern W (I.map e.toEmbedding),
        f z ∂trialAnnularMeasure V p q := by
  have hm₁ : MeasurableSet ((Prod.snd : Shell p × Shell q → Shell q) ⁻¹' trialActivePattern W I) :=
    measurable_snd (trialActivePattern_measurable hW I)
  have hm₂ : MeasurableSet ((Prod.snd : Shell p × Shell q → Shell q) ⁻¹'
      trialActivePattern W (I.map e.toEmbedding)) :=
    measurable_snd (trialActivePattern_measurable hW (I.map e.toEmbedding))
  rw [← lintegral_indicator hm₁, ← lintegral_indicator hm₂,
    ← (complementPerm_preserving hV p e).lintegral_comp_emb (complementPerm p e).measurableEmbedding]
  apply lintegral_congr_ae
  filter_upwards [he] with z hz
  rw [complementPerm_apply]
  have h := trialActivePattern_perm W I e z.2
  by_cases hI : z.2 ∘ e ∈ trialActivePattern W I
  · rw [indicator_of_mem (show (z.1,z.2 ∘ e) ∈ _ from hI),
      indicator_of_mem (show z ∈ _ from h.mp hI), hz]
  · rw [indicator_of_notMem (show (z.1,z.2 ∘ e) ∉ _ from hI),
      indicator_of_notMem (show z ∉ _ from mt h.mpr hI)]

private theorem complementCount_lintegral {p q : ℕ} {V W : Set Space3}
    (hV : MeasurableSet V) (hW : MeasurableSet W) (I : Finset (Fin q))
    {f : Shell p × Shell q → ℝ≥0∞}
    (he : ∀ e : Equiv.Perm (Fin q), ∀ᵐ z ∂trialAnnularMeasure V p q, f (z.1,z.2 ∘ e) = f z) :
    ∫⁻ z in {z | (trialActiveLegs W z.2).card = I.card}, f z ∂trialAnnularMeasure V p q =
      (q.choose I.card : ℝ≥0∞) *
        ∫⁻ z in Prod.snd ⁻¹' trialActivePattern W I, f z ∂trialAnnularMeasure V p q := by
  let U := (Finset.univ : Finset (Fin q)).powersetCard I.card
  let A (J : Finset (Fin q)) : Set (Shell p × Shell q) := Prod.snd ⁻¹' trialActivePattern W J
  have hset : {z : Shell p × Shell q | (trialActiveLegs W z.2).card = I.card} =
      ⋃ J ∈ U, A J := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨trialActiveLegs W z.2, mem_iUnion.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hz⟩,rfl⟩⟩
    · intro hz
      obtain ⟨J,hJ,hz⟩ := mem_iUnion₂.mp hz
      exact (congrArg Finset.card (show trialActiveLegs W z.2 = J from hz)).trans
        (Finset.mem_powersetCard.mp hJ).2
  have hd : (↑U : Set (Finset (Fin q))).PairwiseDisjoint A :=
    fun J _ K _ h => disjoint_left.mpr fun z hz hw => h
      ((show trialActiveLegs W z.2 = J from hz).symm.trans hw)
  rw [hset, lintegral_biUnion_finset hd
    (fun J _ => measurable_snd (trialActivePattern_measurable hW J))]
  have hRow (J : Finset (Fin q)) (hJ : J ∈ U) :
      ∫⁻ z in A J, f z ∂trialAnnularMeasure V p q =
        ∫⁻ z in A I, f z ∂trialAnnularMeasure V p q := by
    obtain ⟨e,heq⟩ := exists_trialPattern_perm J I (Finset.mem_powersetCard.mp hJ).2
    simpa only [A, heq] using complementCount_lintegral_perm hV hW J e (he e)
  rw [Finset.sum_congr rfl hRow, Finset.sum_const, nsmul_eq_mul]
  simp [U,A]

/-- Among the inactive labels, retaining one hard pattern accounts for
exactly its binomial share of the whole hard-count class. The density
is the actual full-spin density of the normalized soft annular input. -/
theorem movingOrderedWait_collisionComplement_count_norm
    {H : Hilbert} {h₀ : ℝ} (F : Fock H h₀) {V W : Set Space3}
    (hV : MeasurableSet V) (hW : MeasurableSet W) (p q : ℕ)
    (I : Finset (Fin q)) (v : H.E) :
    let f := trialAnnularFockLabelledInput F hV p q v
    ∫⁻ z in {z | (trialActiveLegs W z.2).card = I.card}, ‖f z‖ₑ^2 ∂trialAnnularMeasure V p q =
      (q.choose I.card : ℝ≥0∞) *
        ∫⁻ z in Prod.snd ⁻¹' trialActivePattern W I, ‖f z‖ₑ^2 ∂trialAnnularMeasure V p q := by
  intro f
  apply complementCount_lintegral hV hW I
  intro e
  filter_upwards [movingOrderedWait_collisionComplement_bose F hV p q e v] with z hz
  let E := (Equiv.refl (Spins p)).prodCongr (Equiv.piCongrLeft (fun _ : Fin q => Component) e.symm)
  have hE (u : Spins p × Spins q) : E u = (u.1,u.2 ∘ e) := by
    apply Prod.ext
    · rfl
    · funext j
      simp [E,Equiv.piCongrLeft_apply_eq_cast]
  have hNorm : ‖f (z.1,z.2 ∘ e)‖ = ‖f z‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← E.sum_comp (fun u => ‖f (z.1,z.2 ∘ e) u‖^2)]
    exact Finset.sum_congr rfl fun u _ => by rw [hE,hz]
  have hnn : ‖f (z.1,z.2 ∘ e)‖₊ = ‖f z‖₊ := Subtype.ext hNorm
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, hnn]

end QG.Scalar.Fields
