import QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorAssembly

/-! Exact occupation and low-frequency support for the actual Fock product. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.Driven Recognition
open ScalarModel.BH.Driven (bandwidth loan soft)

open private shellParts shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave
open private restrictLeft from QG.Scalar.BlackHoles.Records.Outgoing.TensorWaveCoherent
open private housingSectors housingFrequencyBand_measurable from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

variable {c : Constants} (x : Realized c) (R ζ : ℝ)

private def housingHighObservable : ShellObservable Bool where
  value n k := decide (∀ i, 3 * bandwidth R < frequency c (k i))
  measurable n := by
    rw [show (fun k : Shell n => decide (∀ i, 3 * bandwidth R < frequency c (k i))) =
      fun k : Shell n => if ∀ i, 3 * bandwidth R < frequency c (k i) then true else false by
        funext k; split <;> simp_all]
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (continuous_const.mul (continuous_apply i).norm).measurable
  perm n π k := by
    apply decide_eq_decide.mpr
    exact ⟨fun h i => by simpa only [Function.comp_apply, π.apply_symm_apply] using h (π.symm i),
      fun h i => h (π i)⟩

/-- Every vector of the completed canonical high Fock factor has strictly
high momentum in all occupied slots, as an almost-everywhere wave statement. -/
theorem housingHighFock_wave (v : (housingHighFock x R).E) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, (∃ i, frequency c (k i) ≤ 3 * bandwidth R) →
      x.F.wave n (v : x.H.E) k = 0 := by
  let S := housingSectors x
  let P : Op x.H := ((housingHighObservable (c := c) R).spectral S).P {true}
  have hP (w : x.H.E) (j : ℕ) : ∀ᵐ k : Shell j ∂volume,
      x.F.wave j (P w) k = if ∀ i, 3 * bandwidth R < frequency c (k i) then x.F.wave j w k else 0 := by
    simpa only [P, S, housingSectors, housingHighObservable, Set.mem_singleton_iff, decide_eq_true_eq]
      using (housingHighObservable (c := c) R).spectral_event S {true} (measurableSet_singleton true) j w
  let I : Between (housingHighFock x R) x.H :=
    (QG.Scalar.Fields.sharpOffBand S (housingFrequencyBand (c := c) R)).subtypeL
  let T := (P - 1).comp I
  have hcoh (f : ValidAmp) : T (housingHighCoherent x R f) = 0 := by
    change P (housingHighCoherent x R f : x.H.E) - (housingHighCoherent x R f : x.H.E) = 0
    apply sub_eq_zero.mpr
    rw [(housingFrequencySplit_coherent x R f f).1]
    let g := (housingFrequencyBand (c := c) R)ᶜ.indicator (f : Amp)
    have hg : Amplitude g := amplitude_offBand (housingFrequencyBand_measurable R) f.property
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro j
    filter_upwards [hP (x.F.expVec g) j, x.F.exponential g hg j] with k hk he
    by_cases h : ∀ i, 3 * bandwidth R < frequency c (k i)
    · exact hk.trans (ite_eq_left h)
    · rw [hk, ite_eq_right h, he]
      obtain ⟨i, hi⟩ := not_forall.mp h
      have hi' : k i ∈ housingFrequencyBand (c := c) R := le_of_not_gt hi
      have hz : g (k i) = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi') _
      funext σ
      have hprod : (∏ i, g (k i) (σ i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hz (σ i))
      simp [exponentialSector, hprod]
  have hspan : Submodule.span ℂ (Set.range (housingHighCoherent x R)) ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    exact hcoh f
  have ht : v ∈ T.ker := closure_minimal hspan T.isClosed_ker
    ((totalSpan _).mp (housingHighCoherent_total x R) v)
  have hfix : P (v : x.H.E) = (v : x.H.E) := sub_eq_zero.mp ht
  filter_upwards [hP (v : x.H.E) n] with k hk h
  obtain ⟨i, hi⟩ := h
  rw [hfix, ite_eq_right (fun hall => hi.not_gt (hall i))] at hk
  exact hk

/-- The number of actual low-frequency slots in an ordered momentum shell. -/
def housingLowOccupation {N : ℕ} (k : Shell N) : ℕ :=
  Fintype.card {i : Fin N // frequency c (k i) ≤ 3 * bandwidth R}

/-- With an exact body occupation `a`, a nonzero output term has precisely
`N-a` low momenta, and that number lies in the original soft number cut. -/
theorem housingFrequencySplit_occupation_support {a : ℕ}
    (v : (housingHighFock x R).E) (w : (housingSoftSpace x R ζ).E)
    (hnum : ∀ j, j ≠ a → x.F.wave j (v : x.H.E) =ᵐ[volume] 0) (N : ℕ) :
    ∀ᵐ k : Shell N ∂volume,
      (N < a ∨ a + 2 * ⌈loan ζ R⌉₊ < N ∨ housingLowOccupation (c := c) R k ≠ N - a) →
      x.F.wave N ((housingFrequencySplit x R).pair v (housingCutToLowFock x R ζ w)) k = 0 := by
  let W := housingSoftIso x R ζ w
  have hsoft : soft x R ζ W := by
    have h : W ∈ Set.range (housingSoftIso x R ζ) := ⟨w, rfl⟩
    rwa [housingSoftIso_range] at h
  have hp (j : Fin (N+1)) (π : Equiv.Perm (Fin N)) : ∀ᵐ k : Shell N ∂volume,
      let h := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
      let z := shellParts h π k
      ((j.val ≠ a ∨ ∃ i, frequency c (z.1 i) ≤ 3 * bandwidth R) →
        x.F.wave j.val (v : x.H.E) z.1 = 0) ∧
      ((2 * ⌈loan ζ R⌉₊ < N - j.val ∨ ∃ i, 3 * bandwidth R < frequency c (z.2 i)) →
        x.F.wave (N-j.val) W z.2 = 0) := by
    let h := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
    let P := (shellParts_preserving h π).quasiMeasurePreserving
    have hleft : ∀ᵐ k : Shell j.val ∂volume,
        (j.val ≠ a ∨ ∃ i, frequency c (k i) ≤ 3 * bandwidth R) →
          x.F.wave j.val (v : x.H.E) k = 0 := by
      by_cases hj : j.val = a
      · simpa only [hj, ne_eq, not_true_eq_false, false_or] using housingHighFock_wave x R v j.val
      · exact (hnum j.val hj).mono fun _ hk _ => hk
    exact (P.ae (Measure.quasiMeasurePreserving_fst.ae hleft)).and
      (P.ae (Measure.quasiMeasurePreserving_snd.ae (hsoft (N-j.val))))
  filter_upwards [housingFrequencySplit_wave x R v (housingCutToLowFock x R ζ w) N,
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hp j)] with k hk hparts hbad
  rw [hk]
  funext σ
  change tensorWave (v : x.H.E) W N k σ = 0
  unfold tensorWave
  apply Finset.sum_eq_zero
  intro j _
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun π _ => ?_)
  let e₀ := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  let e : Fin j.val ⊕ Fin (N - j.val) ≃ Fin N := (finSumFinEquiv.trans (finCongr e₀)).trans π
  let center := shellParts e₀ π k
  by_cases hA : j.val = a
  · by_cases hB : ∀ i, 3 * bandwidth R < frequency c (center.1 i)
    · by_cases hC : ∀ i, frequency c (center.2 i) ≤ 3 * bandwidth R
      · have hz : housingLowOccupation (c := c) R k = N - a := by
          let p := fun i : Fin N => frequency c (k i) ≤ 3 * bandwidth R
          let q := restrictLeft ((Equiv.sumComm _ _).trans e) p hC (fun i => (hB i).not_ge)
          have hh := Fintype.card_congr q
          simpa only [housingLowOccupation, Fintype.card_fin, hA] using hh.symm
        have hcap : 2 * ⌈loan ζ R⌉₊ < N-j.val := by
          rcases hbad with hbad | hbad | hbad
          · have hle := Nat.le_of_lt_succ j.isLt
            omega
          · omega
          · exact (hbad hz).elim
        exact mul_eq_zero_of_right _ (congrFun ((hparts j π).2 (Or.inl hcap)) _)
      · push Not at hC
        exact mul_eq_zero_of_right _ (congrFun ((hparts j π).2 (Or.inr hC)) _)
    · push Not at hB
      exact mul_eq_zero_of_left (congrFun ((hparts j π).1 (Or.inr hB)) _) _
  · exact mul_eq_zero_of_left (congrFun ((hparts j π).1 (Or.inl hA)) _) _

end QG.Scalar.Records
