import QG.Canonical.BlackHoles.TravelSplit
import QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptTensorGaussianCore

/-! The full optical Fock space splits into the travelling chart and its complement. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.OccupiedOpticalBand

open ScalarModel ScalarModel.BH Boson Recognition Witness QG.Canonical.ReleasedColumn
open QG.Scalar.Fields
open QG.Scalar.Records (swapLegs)

open private outsideHilbert housingSectors frequencySplit_exists maskedCoherent
  maskedCoherent_val maskedCoherent_total pair_masked_total bandJoin bandJoin_valid
  housingSectors_expVec from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand sharpOffBand_expVec_mem
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private sharpBandCount_eq_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
open private indicator_amp exterior_pair_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
open private displacement_offBand_mem from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptTensorGaussianCore

variable {c : Constants} (x : Realized c) (j : ℕ)

theorem chart_measurable : MeasurableSet (travelChart c j) := by
  have h : Measurable (fun k : Space3 => r j * frequency c k) := by
    unfold frequency
    fun_prop
  exact h (show MeasurableSet (plateau (r j) 16) from measurableSet_Icc)

abbrev other : Hilbert := outsideHilbert (housingSectors x) (travelChart c j)

abbrev band : Hilbert := outsideHilbert (housingSectors x) (travelChart c j)ᶜ

def optical : Split (other x j) (band x j) x.H :=
  (frequencySplit_exists (housingSectors x) (chart_measurable (c := c) j)).choose

def otherInsert : Iso (other x j) x.H :=
  (sharpOffBand (housingSectors x) (travelChart c j)).subtypeₗᵢ

def insert : Iso (band x j) x.H :=
  (sharpOffBand (housingSectors x) (travelChart c j)ᶜ).subtypeₗᵢ

def otherCoherent (f : ValidAmp) : (other x j).E :=
  maskedCoherent (housingSectors x) (travelChart c j) f

def bandCoherent (f : ValidAmp) : (band x j).E :=
  maskedCoherent (housingSectors x) (travelChart c j)ᶜ f

theorem otherCoherent_total : Total (otherCoherent x j) := maskedCoherent_total _ _

theorem bandCoherent_total : Total (bandCoherent x j) := maskedCoherent_total _ _

theorem pairCoherent_total : Total (fun p : ValidAmp × ValidAmp =>
    (optical x j).pair (otherCoherent x j p.1) (bandCoherent x j p.2)) :=
  pair_masked_total _ _ _

theorem otherInsert_coherent (f : ValidAmp) :
    otherInsert x j (otherCoherent x j f) =
      x.F.expVec ((travelChart c j)ᶜ.indicator (f : Amp)) :=
  (maskedCoherent_val (housingSectors x) (chart_measurable j) f).trans
    (housingSectors_expVec x (amplitude_offBand (chart_measurable j) f.property))

theorem insert_coherent (f : ValidAmp) :
    insert x j (bandCoherent x j f) =
      x.F.expVec ((travelChart c j).indicator (f : Amp)) := by
  have h := chart_measurable (c := c) j
  change (maskedCoherent (housingSectors x) (travelChart c j)ᶜ f : x.H.E) = _
  simpa only [compl_compl] using
    (maskedCoherent_val (housingSectors x) h.compl f).trans
      (housingSectors_expVec x (amplitude_offBand h.compl f.property))

theorem optical_coherent (f g : ValidAmp) :
    (optical x j).pair (otherCoherent x j f) (bandCoherent x j g) =
      x.F.expVec ((travelChart c j)ᶜ.indicator (f : Amp) +
        (travelChart c j).indicator (g : Amp)) :=
  ((frequencySplit_exists (housingSectors x) (chart_measurable j)).choose_spec f g).trans
    (housingSectors_expVec x (bandJoin_valid (chart_measurable j) f g))

private theorem wave_support {H : Hilbert} (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {v : H.E} :
    v ∈ sharpOffBand S V ↔ ∀ n, ∀ᵐ k : Shell n ∂volume,
      (∃ i : Fin n, k i ∈ V) → S.wave n v k = 0 := by
  constructor
  · intro hv n
    have hfix : ((sharpBandCount V hV).spectral S).P {0} v = v :=
      (sharpBandCount_zero_projection S hV v).trans
        ((sharpOffBand S V).starProjection_eq_self_iff.mpr hv)
    filter_upwards [(sharpBandCount V hV).spectral_event S {0}
      (measurableSet_singleton 0) n v] with k hk ⟨i, hi⟩
    have hne : (sharpBandCount V hV).value n k ∉ ({0} : Set ℝ) := by
      intro hz
      exact (sharpBandCount_eq_zero hV).mp (mem_singleton_iff.mp hz) i hi
    rw [hfix, ite_eq_right hne] at hk
    exact hk
  · intro hv
    apply sharpOffBand_mem_of_wave S hV
    intro n
    filter_upwards [hv n] with k hk σ hσ i hi
    exact hσ (congrFun (hk ⟨i, hi⟩) σ)

theorem otherRange : Set.range (otherInsert x j) = {v |
    ∀ n, ∀ᵐ k : Shell n ∂volume,
      (∃ i : Fin n, k i ∈ travelChart c j) → x.F.wave n v k = 0} := by
  ext v
  change (∃ u : (other x j).E, (u : x.H.E) = v) ↔ _
  exact (show (∃ u : (other x j).E, (u : x.H.E) = v) ↔
    v ∈ sharpOffBand (housingSectors x) (travelChart c j) from
      ⟨fun ⟨u, hu⟩ => hu ▸ u.property, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩).trans
    (wave_support (housingSectors x) (chart_measurable j))

theorem bandRange : Set.range (insert x j) = {v | chartSupported x j v} := by
  ext v
  change (∃ u : (band x j).E, (u : x.H.E) = v) ↔ _
  exact (show (∃ u : (band x j).E, (u : x.H.E) = v) ↔
    v ∈ sharpOffBand (housingSectors x) (travelChart c j)ᶜ from
      ⟨fun ⟨u, hu⟩ => hu ▸ u.property, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩).trans
    (wave_support (housingSectors x) (chart_measurable j).compl)

theorem vacuum : x.F.o ∈ Set.range (insert x j) := by
  refine ⟨bandCoherent x j ⟨0, zero_amplitude⟩, ?_⟩
  rw [insert_coherent]
  change x.F.expVec ((travelChart c j).indicator (0 : Amp)) = x.F.expVec 0
  rw [indicator_zero']

private theorem physical_displacement {g : Amp} (hg : Amplitude g) :
    unitaryOp ((housingSectors x).displacement g) = unitaryOp (x.F.D g) := by
  apply onTotal (housingSectors x).total
  intro f
  change (housingSectors x).displacement g ((housingSectors x).expVec f) =
    x.F.D g ((housingSectors x).expVec f)
  rw [(housingSectors x).ordinary hg f.property,
    housingSectors_expVec x (amplitude_add hg f.property),
    housingSectors_expVec x f.property, x.F.ordinary g f hg f.property]
  rfl

theorem weyl (g : Amp) (hg : Amplitude g)
    (hs : ∀ᵐ k ∂volume, k ∉ travelChart c j → g k = 0) :
    ∃ W : Op (band x j), (optical x j).right.pull W = unitaryOp (x.F.D g) ∧
      ∀ v, insert x j (W v) = x.F.D g (insert x j v) := by
  let V := travelChart c j
  let K := sharpOffBand (housingSectors x) Vᶜ
  have hV : MeasurableSet V := chart_measurable j
  have hmem (v : (band x j).E) : x.F.D g (insert x j v) ∈ K := by
    have h := displacement_offBand_mem (housingSectors x) hg hs v.property
    change unitaryOp ((housingSectors x).displacement g) (insert x j v) ∈ K at h
    rwa [physical_displacement x hg] at h
  let W : Op (band x j) := ((unitaryOp (x.F.D g)).comp
    (insert x j).toContinuousLinearMap).codRestrict K hmem
  have hinsert (v : (band x j).E) : insert x j (W v) = x.F.D g (insert x j v) := rfl
  refine ⟨W, ?_, hinsert⟩
  apply onTotal (pairCoherent_total x j)
  rintro ⟨f, h⟩
  change (optical x j).right.pull W
      ((optical x j).pair (otherCoherent x j f) (bandCoherent x j h)) =
    x.F.D g ((optical x j).pair (otherCoherent x j f) (bandCoherent x j h))
  rw [(optical x j).second]
  let q : Amp := g + V.indicator (h : Amp)
  have hf : Amplitude (Vᶜ.indicator (f : Amp)) := amplitude_offBand hV f.property
  have hh : Amplitude (V.indicator (h : Amp)) := indicator_amp hV h.property
  have hq : Amplitude q := amplitude_add hg hh
  have hqmask : V.indicator q =ᵐ[volume] q := by
    filter_upwards [hs] with k hk
    by_cases hmem : k ∈ V
    · exact indicator_of_mem hmem _
    · simp [q, hmem, hk hmem]
  have hexp {a b : Amp} (ha : Amplitude a) (hb : Amplitude b)
      (hab : a =ᵐ[volume] b) : x.F.expVec a = x.F.expVec b := by
    rw [← housingSectors_expVec x ha, ← housingSectors_expVec x hb]
    exact (housingSectors x).expVec_congr ha hb hab
  let e : ValidAmp := ⟨q, hq⟩
  have hW : W (bandCoherent x j h) = shiftCoeff g (V.indicator (h : Amp)) • bandCoherent x j e := by
    apply (insert x j).injective
    rw [hinsert, map_smul, insert_coherent, insert_coherent, x.F.ordinary g _ hg hh]
    change _ = shiftCoeff g (V.indicator (h : Amp)) • x.F.expVec (V.indicator q)
    rw [hexp (indicator_amp hV hq) hq hqmask]
    rfl
  rw [hW]
  let P := pairWith (swapLegs (optical x j)) (otherCoherent x j f)
  change P (_ • bandCoherent x j e) = _
  rw [map_smul]
  change _ • (optical x j).pair (otherCoherent x j f) (bandCoherent x j e) = _
  rw [optical_coherent, optical_coherent, x.F.ordinary g _ hg (amplitude_add hf hh)]
  have hzero : pairAmp g (Vᶜ.indicator (f : Amp)) = 0 :=
    exterior_pair_zero hs (ae_of_all _ fun k hk => by simp [V, hk])
  rw [pair_add_right hf hh hg, hzero, zero_add]
  change shiftCoeff g (V.indicator (h : Amp)) •
    x.F.expVec (Vᶜ.indicator (f : Amp) + V.indicator q) =
      shiftCoeff g (V.indicator (h : Amp)) •
        x.F.expVec (g + (Vᶜ.indicator (f : Amp) + V.indicator (h : Amp)))
  congr 1
  apply hexp (amplitude_add hf (indicator_amp hV hq)) (amplitude_add hg (amplitude_add hf hh))
  filter_upwards [hqmask] with k hk
  change Vᶜ.indicator (f : Amp) k + V.indicator q k =
    g k + (Vᶜ.indicator (f : Amp) k + V.indicator (h : Amp) k)
  rw [hk]
  change _ + (g k + _) = _
  rw [add_left_comm]

end QG.Scalar.Binding.OccupiedOpticalBand
