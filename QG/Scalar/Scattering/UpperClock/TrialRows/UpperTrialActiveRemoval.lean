import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveNormalization

/-! The falling factorial uses the number of active legs on each
labelled annular pattern. The energy cap still includes the inactive
spectators. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson QG.Recognition
open private trialBlockPerm trialBlockPerm_append
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension
open private trialSectorDensity_ae_perm
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount

private theorem trialBlockPerm_active (p q : ℕ) (V : Set Space3)
    (σ : Equiv.Perm (Fin p)) (k : Shell (p+q)) :
    k ∘ trialBlockPerm σ (Equiv.refl (Fin q)) ∈ trialActivePattern V (trialAnnularPattern p q)
      ↔ k ∈ trialActivePattern V (trialAnnularPattern p q) := by
  obtain ⟨⟨z,t⟩,rfl⟩ := (trialAnnularAppend p q).surjective k
  rw [show trialAnnularAppend p q (z,t) ∘ trialBlockPerm σ (Equiv.refl (Fin q)) =
    trialAnnularAppend p q (z ∘ σ,t) by
    rw [trialAnnularAppend_apply, trialBlockPerm_append, trialAnnularAppend_apply]
    rfl]
  change (z ∘ σ,t) ∈ (trialAnnularAppend p q) ⁻¹' trialActivePattern V (trialAnnularPattern p q)
      ↔ (z,t) ∈ (trialAnnularAppend p q) ⁻¹' trialActivePattern V (trialAnnularPattern p q)
  rw [trialAnnularAppend_preimage]
  change ((∀ i, z (σ i) ∈ V) ∧ t ∈ trialLegSet Vᶜ q) ↔
    ((∀ i, z i ∈ V) ∧ t ∈ trialLegSet Vᶜ q)
  rw [Equiv.forall_congr_left σ]
  simp only [Equiv.apply_symm_apply]

private theorem trialBlockPerm_castAdd (p q : ℕ) (σ : Equiv.Perm (Fin p)) (i : Fin p) :
    trialBlockPerm σ (Equiv.refl (Fin q)) (i.castAdd q) = (σ i).castAdd q := by
  change trialBlockPerm σ (Equiv.refl (Fin q)) (finSumFinEquiv (Sum.inl i)) =
    finSumFinEquiv (Sum.inl (σ i))
  simp [trialBlockPerm, Equiv.permCongr, Equiv.sumCongr]

set_option maxHeartbeats 700000 in
/-- On the labelled active-first pattern, multiplying the squared
removal by the active falling factorial gives precisely the energy sum
over triples of distinct active labels. -/
theorem trialActiveTripleRemoval_lintegral {p q : ℕ} {V : Set Space3}
    (hV : MeasurableSet V) (e : Space3 → ℝ) (he : Measurable e)
    {ρ : Shell (p+q) → ℝ≥0∞} (hρ : AEMeasurable ρ volume)
    (hSym : ∀ σ : Equiv.Perm (Fin (p+q)), ∀ᵐ k ∂volume, ρ (k ∘ σ) = ρ k)
    (a : Fin 3 ↪ Fin p) :
    let A := trialActivePattern V (trialAnnularPattern p q)
    let f := fun (b : Fin 3 ↪ Fin p) (k : Shell (p+q)) =>
      ENNReal.ofReal (∏ i, e (k ((b i).castAdd q))) * ρ k
    (p.descFactorial 3 : ℝ≥0∞) * (∫⁻ k in A, f a k) =
      ∫⁻ k in A, ∑ b : Fin 3 ↪ Fin p, f b k := by
  classical
  intro A f
  have hA : MeasurableSet A := trialActivePattern_measurable hV _
  have hm (b : Fin 3 ↪ Fin p) : AEMeasurable (f b) volume :=
    ((ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ fun i _ => he.comp (measurable_pi_apply ((b i).castAdd q)))).aemeasurable).mul hρ
  rw [lintegral_finsetSum' _ fun b _ => (hm b).restrict]
  have h (b : Fin 3 ↪ Fin p) : (∫⁻ k in A, f b k) = ∫⁻ k in A, f a k := by
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair a b a.injective b.injective
    let τ := trialBlockPerm σ (Equiv.refl (Fin q))
    let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (p+q) => Space3) τ.symm
    have hE (k : Shell (p+q)) : E k = k ∘ τ := by
      funext j
      simp [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hP : MeasurePreserving E (volume : Measure (Shell (p+q))) volume := by
      change MeasurePreserving (⇑E : Shell (p+q) → Shell (p+q)) volume volume
      rw [funext hE]
      exact shell_perm_preserving τ
    rw [← lintegral_indicator hA, ← lintegral_indicator hA,
      ← hP.lintegral_comp_emb E.measurableEmbedding (A.indicator (f a))]
    apply lintegral_congr_ae
    filter_upwards [hSym τ] with k hk
    have hA' : E k ∈ A ↔ k ∈ A := by
      rw [hE]
      exact trialBlockPerm_active p q V σ k
    by_cases hin : k ∈ A
    · rw [indicator_of_mem hin, indicator_of_mem (hA'.mpr hin), hE]
      simp [f, τ, trialBlockPerm_castAdd, hσ, hk]
    · rw [indicator_of_notMem hin, indicator_of_notMem (mt hA'.mp hin)]
  simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin]

/-- The entire divided active falling factorial is paid by the upper
physical energy cut. All inactive energies are still included in the
cap. This is the estimate before the binomial normalization of the
labelled pattern. -/
theorem trialRawDividedPhysicalActiveRemoval {c : Constants} (x : Realized c)
    {a r : ℝ} (hr : 0 < r) {V : Set Space3} (hV : MeasurableSet V)
    {p q : ℕ} (u : x.H.E) (b : Fin 3 ↪ Fin p) :
    let A := trialActivePattern V (trialAnnularPattern p q)
    let e := fun k : Space3 => c.hbar * ‖k‖ / r^2
    let v := x.F.energy.P (Iic (c.mass*(4*a*r^2))) u
    let ρ := trialSectorDensity (x.F.wave (p+q) v)
    (p.descFactorial 3 : ℝ≥0∞) *
      (∫⁻ k in A, ENNReal.ofReal (∏ i, e (k ((b i).castAdd q))) * ρ k) ≤
      ENNReal.ofReal ((4*c.mass*a)^3) * ∫⁻ k in A, ρ k := by
  intro A e v ρ
  have he : Measurable e := by dsimp [e]; fun_prop
  have he₀ (k : Space3) : 0 ≤ e k :=
    div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) (sq_nonneg _)
  have hρ : AEMeasurable ρ volume := Finset.aemeasurable_fun_sum _ fun i _ =>
    ((x.F.valid _ v).1 i).aestronglyMeasurable.enorm.pow_const 2
  have hCap : ∀ᵐ k ∂volume, ρ k ≠ 0 → (∑ i, e (k i)) ≤ 4*c.mass*a := by
    have hw := fock_energy_bounded_wave x.F (indBB (s := Iic (c.mass*(4*a*r^2)))
      measurableSet_Iic) (p+q) u
    rw [boundedInd _ measurableSet_Iic] at hw
    filter_upwards [hw] with k hk hn
    change x.F.wave (p+q) v k = _ at hk
    have hb : (freeTotal c.hbar k).1 ≤ c.mass*(4*a*r^2) := by
      by_contra! h
      exact hn (by simp [ρ, trialSectorDensity, hk, ind, not_le.mpr h])
    simp only [e, ← Finset.sum_div, ← freeTotal_time]
    exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by convert hb using 1; ring)
  have hAct (k : Shell (p+q)) : (∑ i : Fin p, e (k (i.castAdd q))) ≤ ∑ i, e (k i) := by
    rw [Fin.sum_univ_add]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => he₀ _)
  rw [trialActiveTripleRemoval_lintegral hV e he hρ
    (trialSectorDensity_ae_perm (x.F.valid _ v)) b, ← lintegral_const_mul'' _ hρ.restrict]
  apply lintegral_mono_ae
  filter_upwards [hCap.filter_mono (ae_mono (Measure.restrict_le_self
    (μ := (volume : Measure (Shell (p+q)))) (s := A)))] with k hk
  by_cases hz : ρ k = 0
  · simp [hz]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    Finset.prod_nonneg fun _ _ => he₀ _)]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply ENNReal.ofReal_le_ofReal
  exact (trialOrderedRemoval_energy_pow (fun i : Fin p => e (k (i.castAdd q)))
    (fun i => he₀ _)).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => he₀ _) ((hAct k).trans (hk hz)) 3)

end QG.Scalar.Scattering
