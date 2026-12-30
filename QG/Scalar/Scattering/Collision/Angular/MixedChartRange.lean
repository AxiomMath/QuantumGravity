import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection

/-! Every physical mixed pair is represented by an ordered angular section. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private def mixedOrderedPart (u : Sector 2) : Sector 2 := fun k i =>
  if i 0 = sc ∧ i 1 ≠ sc then 2 * u k i else 0

/-- Extract the physical invariant angular components of an ordered
Cartesian representative. -/
def mixedChartField (c : Constants) (u : Sector 2) : Four → Angular := fun P a j =>
  (Real.sqrt 2 : ℂ) * invariant c u (boostedRestPair P a) ![sc, .inl j]

theorem measurable_mixedChartField (c : Constants) {u : Sector 2}
    (hu : ∀ i, Measurable (fun k => u k i)) (j : Hel) :
    Measurable (fun z : Four × Angle => mixedChartField c u z.1 z.2 j) := by
  have hJ : Measurable (fun p : Shell 2 => (jac c p : ℂ)) := by unfold jac; fun_prop
  have h : Measurable (fun p : Shell 2 => invariant c u p ![sc, .inl j]) :=
    hJ.mul ((hu _).comp (measurable_const_smul _))
  exact measurable_const.mul (h.comp measurable_boostedRestPair)

private theorem mixedChartLabel_field (c : Constants) (u : Sector 2) {p : Shell 2}
    (hp : total p ∈ futureCone) :
    mixedChartLabel (mixedChartField c u) p = invariant c (mixedOrderedPart u) p := by
  obtain ⟨a, ha⟩ := pair_has_restAngle p hp
  have hchart : mixedChartLabel (mixedChartField c u) (boostedRestPair (total p) a) =
      invariant c (mixedOrderedPart u) (boostedRestPair (total p) a) := by
    funext i
    cases h₀ : i 0 <;> cases h₁ : i 1
    case inr.inl b j =>
      have hi : i = ![sc, Sum.inl j] := by
        funext l
        fin_cases l
        · cases b
          exact h₀
        · exact h₁
      rw [hi, mixedChartLabel_boosted _ hp, mixedChartField]
      have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      simp [invariant, mixedOrderedPart, sc]
      linear_combination (jac c (boostedRestPair (total p) a) : ℂ) *
        u (c.hbar⁻¹ • boostedRestPair (total p) a) ![Sum.inr (), .inl j] * hsqrt
    all_goals simp [mixedChartLabel, invariant, mixedOrderedPart, h₀, h₁, sc]
  simpa only [← ha] using hchart

private theorem cartesian_mixedChartLabel_field (c : Constants) (u : Sector 2) :
    cartesian c (mixedChartLabel (mixedChartField c u)) =ᵐ[volume] mixedOrderedPart u := by
  have htimelike : ∀ᵐ p : Shell 2 ∂volume, total p ∈ futureCone :=
    (ae_occupationFirstPairTimelike 0).mono fun p hp => by
      rw [occupationFirstPairTimelike_zero] at hp
      exact hp
  have hscaled := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
    c.quantum.ne').ae htimelike
  filter_upwards [hscaled, ae_cartesian_invariant c (mixedOrderedPart u)] with k hk he
  funext i
  rw [cartesian, mixedChartLabel_field c u hk, ← cartesian, he]

private theorem ordered_mixedOrderedPart {u : Sector 2} (hu : SymmetricSector u) :
    Ordered (mixedOrderedPart u) := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i 0 = sc ∧ i 1 ≠ sc
    · simpa only [mixedOrderedPart, ite_eq_left hi] using (hu.1 i).const_mul (2 : ℂ)
    · simpa only [mixedOrderedPart, ite_eq_right hi] using
        (MemLp.zero' : MemLp (fun _ : Shell 2 => (0 : ℂ)) 2 volume)
  · filter_upwards [hu.2.2] with k hk i j
    fin_cases j
    · change Screen (k 0) (fun a => mixedOrderedPart u k (Function.update i 0 a))
      simp [Screen, tt, mixedOrderedPart, sc]
    · change Screen (k 1) (fun a => mixedOrderedPart u k (Function.update i 1 a))
      by_cases h : i 0 = sc
      · simpa [Screen, tt, mixedOrderedPart, h, sc] using Boson.screen_smul (2 : ℂ) (hk i 1)
      · change i 0 ≠ Sum.inr () at h
        simp [Screen, tt, mixedOrderedPart, h, sc]

private theorem symmetrize_mixedOrderedPart {u : Sector 2} (hu : SymmetricSector u)
    (hspin : ∀ᵐ k ∂volume, ∀ i, ¬mixedPairOccupation i → u k i = 0) :
    symmetrize (mixedOrderedPart u) =ᵐ[volume] u := by
  filter_upwards [hu.2.1 (Equiv.swap 0 1), hspin] with k hk h₀
  funext i
  rw [symmetrize_two_slots]
  change (mixedOrderedPart u k i +
    mixedOrderedPart u (k ∘ Equiv.swap 0 1) (i ∘ Equiv.swap 0 1)) / 2 = u k i
  by_cases h : mixedPair i
  · rcases h with h | h
    · simp [mixedOrderedPart, h.1, h.2]
    · simp [mixedOrderedPart, h.1, h.2, hk i]
  · have hg := h₀ i (fun hd => h ((mixedPairOccupation_two _).mp hd))
    have h₁ : ¬ (i 0 = sc ∧ i 1 ≠ sc) := fun h₁ => h (Or.inl h₁)
    have h₂ : ¬ ((i ∘ Equiv.swap 0 1) 0 = sc ∧ (i ∘ Equiv.swap 0 1) 1 ≠ sc) :=
      fun h₂ => h ((mixedPair_perm i _).mp (Or.inl h₂))
    simp only [mixedOrderedPart, ite_eq_right h₁, ite_eq_right h₂, add_zero, zero_div, hg]

/-- The mixed projection has exactly the range of the ordered chart
injection on measurable labels that are admissible in Cartesian space. -/
theorem exists_mixedChartLabel_inject {c : Constants} {x : Realized c}
    (p : Packets x) {v : x.H.E} (hv : mixedPairProjection x v = v) :
    ∃ f : Four → Angular, (∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i)) ∧
      Ordered (cartesian c (mixedChartLabel f)) ∧ p.inject 2 (mixedChartLabel f) = v := by
  let w := x.F.wave 2 v
  have hw := x.F.valid 2 v
  let h (i : Spins 2) := (hw.1 i).aestronglyMeasurable.aemeasurable
  let u : Sector 2 := fun k i => (h i).mk (fun k => w k i) k
  have hu (i : Spins 2) : Measurable (fun k => u k i) := (h i).measurable_mk
  have huw : u =ᵐ[volume] w :=
    (ae_all_iff.2 fun i => (h i).ae_eq_mk.symm).mono fun _ hs => funext hs
  let f := mixedChartField c u
  have hcart : cartesian c (mixedChartLabel f) =ᵐ[volume] mixedOrderedPart w :=
    (cartesian_mixedChartLabel_field c u).trans (huw.mono fun k hk => by
      funext i
      simp only [mixedOrderedPart, show u k = w k from hk])
  have hOrdered : Ordered (cartesian c (mixedChartLabel f)) := by
    obtain ⟨hLp, hScr⟩ := ordered_mixedOrderedPart hw
    refine ⟨fun i => (hLp i).ae_eq (hcart.symm.mono fun _ he => congrFun he i), ?_⟩
    filter_upwards [hcart, hScr] with k hk hs
    simpa [hk] using hs
  refine ⟨f, measurable_mixedChartField c hu, hOrdered, ?_⟩
  have hs (n : ℕ) := mixedPairProjection_wave x n v
  simp only [hv] at hs
  apply wave_extensionality x.F
  intro n
  by_cases hn : n = 2
  · subst n
    have hspin : ∀ᵐ k ∂volume, ∀ i, ¬mixedPairOccupation i → w k i = 0 := by
      filter_upwards [hs 2] with k hk i hi
      simpa [w, hi] using hk i
    refine (p.same 2 _ hOrdered).trans ?_
    have he : ∀ᵐ k ∂volume, ∀ σ : Equiv.Perm (Fin 2),
        cartesian c (mixedChartLabel f) (k ∘ σ) = mixedOrderedPart w (k ∘ σ) :=
      ae_all_iff.2 fun σ => (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae hcart
    have hwave : symmetrize (cartesian c (mixedChartLabel f)) =ᵐ[volume]
        symmetrize (mixedOrderedPart w) := he.mono fun k hk => by
      funext i
      simp only [symmetrize, hk]
    exact hwave.trans (symmetrize_mixedOrderedPart hw hspin)
  · refine (p.others 2 _ hOrdered n (Ne.symm hn)).trans ?_
    filter_upwards [hs n] with k hk
    funext i
    have hnot : ¬mixedPairOccupation i := fun h => hn h.1
    simpa [hnot] using (hk i).symm

end QG.Scalar.Scattering
