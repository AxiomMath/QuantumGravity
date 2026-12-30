import QG.Scalar.BlackHoles.Records.Outgoing.HousingSoftSector
import QG.Scalar.BlackHoles.Records.Outgoing.PhysicalRecord
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

/-! The orthogonal Fock splitting of the actual field at the housing
frequency threshold, including the full transverse and scalar modes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Recognition Witness Boson QG.Scalar.Fields

private abbrev outsideHilbert {K : Hilbert} (S : Sectors K) (V : Set Space3) : Hilbert where
  E := sharpOffBand S V
  complete := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

open private amplitude_offBand sharpOffBand_projection_expVec
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

private def maskedCoherent {K : Hilbert} (S : Sectors K) (V : Set Space3)
    (f : ValidAmp) : (outsideHilbert S V).E :=
  (sharpOffBand S V).orthogonalProjectionOnto (S.expVec f)

private theorem maskedCoherent_val {K : Hilbert} (S : Sectors K) {V : Set Space3}
    (hV : MeasurableSet V) (f : ValidAmp) :
    (maskedCoherent S V f : K.E) = S.expVec (Vᶜ.indicator f) := by
  exact sharpOffBand_projection_expVec S hV f.property

private theorem maskedCoherent_total {K : Hilbert} (S : Sectors K) (V : Set Space3) :
    Total (maskedCoherent S V) := by
  let Q := (sharpOffBand S V).orthogonalProjectionOnto
  have hQ : Function.Surjective Q := fun v => ⟨v, by simp [Q]⟩
  have hd := hQ.denseRange.comp S.total Q.continuous
  have he : (Q ∘ Finsupp.linearCombination ℂ (fun f : ValidAmp => S.expVec f)) =
      Finsupp.linearCombination ℂ (maskedCoherent S V) := by
    funext v
    simp only [Function.comp_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_smul, Q, maskedCoherent]
  rw [he] at hd
  exact hd

private theorem pair_masked_total {K L : Hilbert} (S : Sectors K) (V : Set Space3)
    (J : Split (outsideHilbert S V) (outsideHilbert S Vᶜ) L) :
    Total (fun f : ValidAmp × ValidAmp =>
      J.pair (maskedCoherent S V f.1) (maskedCoherent S Vᶜ f.2)) := by
  rw [totalSpan]
  let P := Submodule.span ℂ (range fun f : ValidAmp × ValidAmp =>
    J.pair (maskedCoherent S V f.1) (maskedCoherent S Vᶜ f.2))
  have hmap {H : Hilbert} {v : ValidAmp → H.E} (hv : Total v) (A : Between H L)
      (hA : ∀ i, A (v i) ∈ P.topologicalClosure) (w : H.E) :
      A w ∈ P.topologicalClosure := by
    have hspan : Submodule.span ℂ (range v) ≤ P.topologicalClosure.comap A.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hA i)
    exact closure_minimal hspan (P.isClosed_topologicalClosure.preimage A.continuous)
      ((totalSpan _).mp hv w)
  have hP : Submodule.span ℂ {v | ∃ a b, v = J.pair a b} ≤ P.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, rfl⟩
    refine hmap (maskedCoherent_total S Vᶜ) (pairWith (swapLegs J) a) (fun g => ?_) b
    exact hmap (maskedCoherent_total S V) (pairWith J (maskedCoherent S Vᶜ g))
      (fun f => P.le_topologicalClosure (Submodule.subset_span (mem_range_self (f, g)))) a
  intro v
  exact closure_minimal hP P.isClosed_topologicalClosure (J.full v)

private def bandJoin (V : Set Space3) (f g : Amp) : Amp :=
  Vᶜ.indicator f + V.indicator g

private theorem bandJoin_valid {V : Set Space3} (hV : MeasurableSet V)
    (f g : ValidAmp) : Amplitude (bandJoin V f g) := by
  apply amplitude_add (amplitude_offBand hV f.property)
  simpa only [compl_compl] using amplitude_offBand hV.compl g.property

private theorem bandJoin_pair {V : Set Space3} (hV : MeasurableSet V)
    (f g p q : ValidAmp) :
    pairAmp (bandJoin V f g) (bandJoin V p q) =
      pairAmp (Vᶜ.indicator (f : Amp)) (Vᶜ.indicator (p : Amp)) +
        pairAmp (V.indicator (g : Amp)) (V.indicator (q : Amp)) := by
  have he : ∀ k : Space3, (∑ j, conj (bandJoin V f g k j) * bandJoin V p q k j) =
      (∑ j, conj (Vᶜ.indicator (f : Amp) k j) * Vᶜ.indicator (p : Amp) k j) +
      (∑ j, conj (V.indicator (g : Amp) k j) * V.indicator (q : Amp) k j) := by
    intro k
    by_cases hk : k ∈ V <;> simp [bandJoin, hk]
  unfold pairAmp
  rw [← integral_add
    (amplitude_integrable (amplitude_offBand hV f.property) (amplitude_offBand hV p.property))
    (amplitude_integrable
      (by simpa only [compl_compl] using amplitude_offBand hV.compl g.property)
      (by simpa only [compl_compl] using amplitude_offBand hV.compl q.property))]
  exact integral_congr_ae (ae_of_all _ he)

private theorem bandJoin_total {K : Hilbert} (S : Sectors K) (V : Set Space3) :
    Total (fun f : ValidAmp × ValidAmp => S.expVec (bandJoin V f.1 f.2)) := by
  rw [totalSpan]
  apply ((totalSpan _).mp S.total).mono
  apply Submodule.span_mono
  rintro _ ⟨f, rfl⟩
  refine ⟨(f, f), congrArg S.expVec ?_⟩
  funext k
  by_cases hk : k ∈ V <;> simp [bandJoin, hk]

private theorem frequencySplit_exists {K : Hilbert} (S : Sectors K)
    {V : Set Space3} (hV : MeasurableSet V) :
    ∃ J : Split (outsideHilbert S V) (outsideHilbert S Vᶜ) K,
      ∀ f g : ValidAmp, J.pair (maskedCoherent S V f) (maskedCoherent S Vᶜ g) =
        S.expVec (bandJoin V f g) := by
  obtain ⟨L, ⟨J⟩⟩ := hasSplit (outsideHilbert S V) (outsideHilbert S Vᶜ)
  obtain ⟨U, hU⟩ := totalEquiv (bandJoin_total S V) (pair_masked_total S V J)
    (Matrix.ext fun f g => by
      rw [Matrix.gram_apply, Matrix.gram_apply, J.inner,
        S.coherent_pair (bandJoin_valid hV f.1 f.2) (bandJoin_valid hV g.1 g.2)]
      change _ = ⟪(maskedCoherent S V f.1 : K.E), (maskedCoherent S V g.1 : K.E)⟫_ℂ *
        ⟪(maskedCoherent S Vᶜ f.2 : K.E), (maskedCoherent S Vᶜ g.2 : K.E)⟫_ℂ
      simp only [maskedCoherent_val S hV, maskedCoherent_val S hV.compl, compl_compl]
      have hf : ∀ a : ValidAmp, Amplitude (V.indicator (a : Amp)) := fun a => by
        simpa only [compl_compl] using amplitude_offBand hV.compl a.property
      rw [S.coherent_pair (amplitude_offBand hV f.1.property)
        (amplitude_offBand hV g.1.property), S.coherent_pair (hf f.2) (hf g.2),
        ← Complex.exp_add, bandJoin_pair hV f.1 f.2 g.1 g.2])
  exact ⟨transportSplit J U, fun f g => U.symm_apply_eq.mpr (hU (f, g)).symm⟩

variable {c : Constants} (x : Realized c) (R ζ : ℝ)

private def housingSectors : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

/-- Both physical momentum factors use the same canonical frequency. -/
def housingFrequencyBand : Set Space3 := {k | frequency c k ≤ 3 * bandwidth R}

private theorem housingFrequencyBand_measurable : MeasurableSet (housingFrequencyBand (c := c) R) :=
  measurableSet_le (by unfold frequency; fun_prop) measurable_const

abbrev housingHighFock : Hilbert :=
  outsideHilbert (housingSectors x) (housingFrequencyBand (c := c) R)

abbrev housingLowFock : Hilbert :=
  outsideHilbert (housingSectors x) (housingFrequencyBand (c := c) R)ᶜ

/-- The complete Fock space splits at the original frequency cut. -/
def housingFrequencySplit : Split (housingHighFock x R) (housingLowFock x R) x.H :=
  (frequencySplit_exists (housingSectors x) (housingFrequencyBand_measurable (c := c) R)).choose

private theorem housingFrequencySplit_coherent_projected (f g : ValidAmp) :
    (housingFrequencySplit x R).pair
      (maskedCoherent (housingSectors x) (housingFrequencyBand (c := c) R) f)
      (maskedCoherent (housingSectors x) (housingFrequencyBand (c := c) R)ᶜ g) =
    (housingSectors x).expVec (bandJoin (housingFrequencyBand (c := c) R) f g) :=
  (frequencySplit_exists (housingSectors x) (housingFrequencyBand_measurable (c := c) R)).choose_spec f g

/-- The prescribed number-cut soft space embeds in the all-number
low-frequency factor without changing any physical vector. -/
def housingCutToLowFock : Iso (housingSoftSpace x R ζ) (housingLowFock x R) where
  toLinearMap := (housingSoftIso x R ζ).toLinearMap.codRestrict _
    (fun v => by
      apply sharpOffBand_mem_of_wave _ (housingFrequencyBand_measurable (c := c) R).compl
      have hs : soft x R ζ (housingSoftIso x R ζ v) := by
        have hm : housingSoftIso x R ζ v ∈ range (housingSoftIso x R ζ) := mem_range_self v
        rwa [housingSoftIso_range] at hm
      intro n
      filter_upwards [hs n] with k hk σ hσ i hi
      have he : 3 * bandwidth R < frequency c (k i) := lt_of_not_ge hi
      exact hσ (congrFun (hk (Or.inr ⟨i, he⟩)) σ))
  norm_map' _ := rfl

theorem housingCutToLowFock_val (v : (housingSoftSpace x R ζ).E) :
    (housingCutToLowFock x R ζ v : x.H.E) = housingSoftIso x R ζ v := rfl

/-- A body already assembled in the prescribed high bands lies in
the physical complementary Fock factor, with unchanged norm. -/
def housingBodyToHighFock {B : Hilbert} (V : Iso B x.H)
    (hV : ∀ v n, ∀ᵐ k : Shell n ∂volume,
      (∃ i, frequency c (k i) ≤ 3 * bandwidth R) → x.F.wave n (V v) k = 0) :
    Iso B (housingHighFock x R) where
  toLinearMap := V.toLinearMap.codRestrict _ (fun v => by
    apply sharpOffBand_mem_of_wave _ (housingFrequencyBand_measurable (c := c) R)
    intro n
    filter_upwards [hV v n] with k hk σ hσ i hi
    exact hσ (congrFun (hk ⟨i, hi⟩) σ))
  norm_map' := V.norm_map

/-- The product of the complete body input and the full number-cut
soft sector embeds into the original Fock carrier. Its columns are the
restriction of the physical frequency split to these two inputs. -/
theorem exists_housingProduct {B : Hilbert} (V : Iso B x.H)
    (hV : ∀ v n, ∀ᵐ k : Shell n ∂volume,
      (∃ i, frequency c (k i) ≤ 3 * bandwidth R) → x.F.wave n (V v) k = 0) :
    ∃ (L : Hilbert) (J : Split B (housingSoftSpace x R ζ) L) (U : Iso L x.H),
      ∀ a b, U (J.pair a b) =
        (housingFrequencySplit x R).pair (housingBodyToHighFock x R V hV a)
          (housingCutToLowFock x R ζ b) := by
  obtain ⟨L, ⟨J⟩⟩ := hasSplit B (housingSoftSpace x R ζ)
  obtain ⟨K, ⟨D⟩⟩ := hasSplit (housingHighFock x R) (housingSoftSpace x R ζ)
  obtain ⟨A, hA, _⟩ := spectator_isometry (swapLegs J) (swapLegs D)
    (housingBodyToHighFock x R V hV)
  obtain ⟨U, hU, _⟩ := spectator_isometry D (housingFrequencySplit x R)
    (housingCutToLowFock x R ζ)
  refine ⟨L, J, U.comp A, fun a b => ?_⟩
  change U (A ((swapLegs J).pair b a)) = _
  rw [hA]
  exact hU _ _

private theorem housingSectors_expVec {f : Amp} (hf : Amplitude f) :
    (housingSectors x).expVec f = x.F.expVec f := by
  apply (housingSectors x).ext
  intro n
  exact ((housingSectors x).exponential hf n).trans (x.F.exponential f hf n).symm

/-- The physical high-frequency coherent column associated to an
arbitrary one-particle amplitude. -/
def housingHighCoherent (f : ValidAmp) : (housingHighFock x R).E :=
  maskedCoherent (housingSectors x) (housingFrequencyBand (c := c) R) f

/-- The physical low-frequency coherent column before applying the
number cut. -/
def housingLowCoherent (f : ValidAmp) : (housingLowFock x R).E :=
  maskedCoherent (housingSectors x) (housingFrequencyBand (c := c) R)ᶜ f

theorem housingHighCoherent_total : Total (housingHighCoherent x R) :=
  maskedCoherent_total _ _

theorem housingLowCoherent_total : Total (housingLowCoherent x R) :=
  maskedCoherent_total _ _

/-- The all-number physical high and low columns combine by adding
their orthogonal one-particle amplitudes. -/
theorem housingFrequencySplit_coherent (f g : ValidAmp) :
    (↑(housingHighCoherent x R f) =
      x.F.expVec ((housingFrequencyBand (c := c) R)ᶜ.indicator (f : Amp))) ∧
    (↑(housingLowCoherent x R g) =
      x.F.expVec ((housingFrequencyBand (c := c) R).indicator (g : Amp))) ∧
    (housingFrequencySplit x R).pair (housingHighCoherent x R f) (housingLowCoherent x R g) =
      x.F.expVec ((housingFrequencyBand (c := c) R)ᶜ.indicator (f : Amp) +
        (housingFrequencyBand (c := c) R).indicator (g : Amp)) := by
  let I := housingFrequencyBand (c := c) R
  have hI : MeasurableSet I := housingFrequencyBand_measurable (c := c) R
  refine ⟨?_, ?_, (housingFrequencySplit_coherent_projected x R f g).trans
    (housingSectors_expVec x (bandJoin_valid hI f g))⟩
  · exact (maskedCoherent_val (housingSectors x) hI f).trans
      (housingSectors_expVec x (amplitude_offBand hI f.property))
  · have hg : Amplitude (I.indicator (g : Amp)) := by
      simpa only [compl_compl] using amplitude_offBand hI.compl g.property
    simpa only [housingLowCoherent, compl_compl] using
      (maskedCoherent_val (housingSectors x) hI.compl g).trans
        (housingSectors_expVec x (by simpa only [compl_compl] using hg))

end QG.Scalar.Records
