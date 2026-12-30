import QG.Scalar.BlackHoles.Evaporation.Observations.SortedNewPrice
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
import QG.Approximation.Symbols.DiagonalSymbol

/-! The canonical coherent history expansion determines the occupied frequency
bands of the very same physical count vectors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Bin Mesh spacing)
open QG.Canonical QG.Canonical.BH.IdleLaw QG.Boson

namespace QG.Scalar.Evaporation.SortedHistoryBands

open SortedNewPrice

variable {c : Constants} {x : Realized c}

/-- The frequency support of the original dilated port mode is pointwise. -/
theorem gridWave_band {u : IdleLaw.Setting} (d : Mesh u) (H : Harmonics) (q : Bin)
    (a : ℤ) {k : Space3} {i : Component}
    (hne : IdleLaw.wave c H d q a k i ≠ 0) :
    frequency c k ∈ PartnerPorts.portBand d q.2 := by
  by_contra hout
  have hz := image_eq_zero_of_notMem_tsupport
    (fun hm => hout (idlePort_tsupport_subset d q.2 a hm))
  have hL : 0 ≤ c.length := (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).le
  have he : ‖c.length • k‖ = frequency c k := by rw [norm_smul, Real.norm_of_nonneg hL, frequency]
  apply hne
  unfold IdleLaw.wave dilate mode
  rw [he, hz, zero_mul, zero_div, mul_zero]

private def occupationSector {n : ℕ} (g : Fin n → Amp) : Sector n :=
  (n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n), productSector (g ∘ π)

private theorem occupationSector_valid {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ j, Amplitude (g j)) : SymmetricSector (occupationSector g) := by
  refine ⟨fun i => ?_, fun ρ => Eventually.of_forall fun k i => ?_, ?_⟩
  · have hsum := memLp_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun π _ => product_mem (f := g ∘ π) (fun j => hg (π j)) i)
    simpa only [occupationSector, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
      hsum.const_mul (n.factorial : ℂ)⁻¹
  · have hπ (π : Equiv.Perm (Fin n)) :
        productSector (g ∘ π) (k ∘ ρ) (i ∘ ρ) = productSector (g ∘ (π * ρ.symm)) k i := by
      simpa only [productSector, Function.comp_apply, Equiv.Perm.mul_apply,
        Equiv.symm_apply_apply] using
        (Equiv.prod_comp ρ (fun j => g ((π * ρ.symm) j) (k j) (i j)))
    simp only [occupationSector, Pi.smul_apply, Finset.sum_apply, hπ]
    exact congrArg ((n.factorial : ℂ)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulRight ρ.symm) (fun π => productSector (g ∘ π) k i))
  · have he : ∀ᵐ k ∂volume, ∀ π : Equiv.Perm (Fin n), ∀ i j,
        Screen (k j) fun a => productSector (g ∘ π) k (Function.update i j a) :=
      ae_all_iff.mpr fun π => product_screen (fun j => hg (π j))
    filter_upwards [he] with k hk i j
    let G (π : Equiv.Perm (Fin n)) : Fibre :=
      fun a => productSector (g ∘ π) k (Function.update i j a)
    have hsum : Screen (k j) (∑ π, G π) :=
      Finset.sum_induction G (Screen (k j)) (fun _ _ => screen_add)
        (screen_zero _) (fun π _ => hk π i j)
    convert screen_smul (n.factorial : ℂ)⁻¹ hsum using 1
    funext a
    simp only [occupationSector, Pi.smul_apply, Finset.sum_apply, G]

private def occupationVector (x : Realized c) {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ j, Amplitude (g j)) : x.H.E :=
  (QG.Scalar.Binding.vacancyFock_singleSector x.F (occupationSector_valid hg)).choose

private theorem occupationVector_wave {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ j, Amplitude (g j)) :
    x.F.wave n (occupationVector x hg) =ᵐ[volume] occupationSector g :=
  (QG.Scalar.Binding.vacancyFock_singleSector x.F (occupationSector_valid hg)).choose_spec.1

private theorem occupationVector_other {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ j, Amplitude (g j)) {m : ℕ} (hm : m ≠ n) :
    x.F.wave m (occupationVector x hg) =ᵐ[volume] 0 :=
  (QG.Scalar.Binding.vacancyFock_singleSector x.F (occupationSector_valid hg)).choose_spec.2 m hm

private theorem occupationVector_pair {n : ℕ} {g : Fin n → Amp} {f : Amp}
    (hg : ∀ j, Amplitude (g j)) (hf : Amplitude f) :
    ⟪x.F.expVec f, occupationVector x hg⟫_ℂ =
      (Real.sqrt n.factorial : ℂ)⁻¹ * ∏ j, pairAmp f (g j) := by
  rw [QG.Scalar.Binding.vacancyFock_pairing x.F (x.F.exponential f hf n)
    (occupationVector_wave hg) (fun m hm => occupationVector_other hg hm),
    exponential_factor, sector_smul_left, map_inv₀, Complex.conj_ofReal, occupationSector,
    sector_smul_right]
  congr 1
  let p := productSector (fun _ : Fin n => f)
  let h (π : Equiv.Perm (Fin n)) (k : Shell n) :=
    ∑ i : Spins n, conj (p k i) * productSector (g ∘ π) k i
  have hi (π : Equiv.Perm (Fin n)) : Integrable (h π) :=
    integrable_finsetSum _ fun i _ => (product_mem (fun _ : Fin n => hf) i).star.integrable_mul
      (product_mem (f := g ∘ π) (fun j => hg (π j)) i)
  have he : sectorInner p (∑ π : Equiv.Perm (Fin n), productSector (g ∘ π)) =
      ∑ π : Equiv.Perm (Fin n), sectorInner p (productSector (g ∘ π)) := by
    change integral volume (fun k => ∑ i, conj (p k i) *
      (∑ π : Equiv.Perm (Fin n), productSector (g ∘ π)) k i) = _
    simp only [Finset.sum_apply, Finset.mul_sum]
    refine (integral_congr_ae (Eventually.of_forall (fun k => ?_))).trans
      (integral_finsetSum _ (fun π _ => hi π))
    exact Finset.sum_comm
  change (n.factorial : ℂ)⁻¹ * sectorInner p _ = _
  rw [he]
  have hp (π : Equiv.Perm (Fin n)) :
      sectorInner p (productSector (g ∘ π)) = ∏ j, pairAmp f (g j) := by
    dsimp only [p]
    rw [product_inner]
    exact Equiv.prod_comp π (fun j => pairAmp f (g j))
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]

variable {w : Field x} {F : Barrier} {f : Factors x} {J : ℝ}
  {B : QG.Canonical.BH.System w f J F} {T : Table B}

variable (s : Live B)
private abbrev RecordAt := QG.Canonical.BH.IdleLaw.Record (s := s) (T.atKey s)

private def bandMode (a : ℕ) (q : BandLabel) : Amp :=
  IdleLaw.wave c B.H (T.atKey s).d q.2 (-(q.1.getD a : ℤ))

private theorem bandMode_valid (a : ℕ) {q : BandLabel} (hq : 0 < q.2.2) :
    Amplitude (bandMode (T := T) s a q) :=
  QG.Scalar.Microscopic.visitWave_valid _ (T.atKey s).ports.spacingPositive _ _ _ hq _

private def bandList (u : RecordAt (T := T) s) (ν : IdleLaw.Word) : List BandLabel :=
  (historyBands s u ν).toList

private theorem bandList_coe (u : RecordAt (T := T) s) (ν : IdleLaw.Word) :
    (bandList s u ν : Multiset BandLabel) = historyBands s u ν := Multiset.coe_toList _

/-- The Fock insertion uses the actual ordinary slot and the actual partner
crossing slot while assigning only the recorded radial frequency bins. -/
private theorem occupationVector_bandAssignments (u : RecordAt (T := T) s) (a : ℕ)
    {ν : IdleLaw.Word} (hν : ν ∈ (T.atKey s).ports.usedWords)
    (hA : ∀ j, Amplitude (bandMode (T := T) s a ((bandList s u ν).get j))) :
    RowBandAssignments s u (occupationVector x hA) := by
  let L := bandList s u ν
  intro m
  by_cases hm : m = L.length
  · subst m
    filter_upwards [occupationVector_wave hA] with k hk
    intro i hne
    rw [hk] at hne
    have hex : ∃ π : Equiv.Perm (Fin L.length),
        productSector ((bandMode (T := T) s a ∘ L.get) ∘ π) k i ≠ 0 := by
      by_contra! hz
      apply hne
      have hsum : (∑ π : Equiv.Perm (Fin L.length),
          productSector ((bandMode (T := T) s a ∘ L.get) ∘ π) k i) = 0 :=
        Finset.sum_eq_zero (fun π _ => hz π)
      change occupationSector (bandMode (T := T) s a ∘ L.get) k i = 0
      simp only [occupationSector, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hsum, mul_zero]
    obtain ⟨π, hπ⟩ := hex
    refine ⟨ν, hν, L.get ∘ π, ?_, fun j => ?_⟩
    · calc
        _ = ((List.ofFn L.get : List BandLabel) : Multiset BandLabel) :=
          Quot.sound (π.ofFn_comp_perm L.get)
        _ = _ := (congrArg (fun l : List BandLabel => (l : Multiset BandLabel))
          (List.ofFn_get L)).trans (bandList_coe s u ν)
    · have hfactor : bandMode (T := T) s a (L.get (π j)) (k j) (i j) ≠ 0 :=
        (Finset.prod_ne_zero_iff.mp hπ) j (Finset.mem_univ j)
      exact gridWave_band _ _ _ _ hfactor
  · filter_upwards [occupationVector_other hA hm] with k hk i hne
    exact (hne (by rw [hk]; rfl)).elim

private theorem partnerWord_positive {ν : IdleLaw.Word}
    (hν : ν ∈ (T.atKey s).ports.usedWords) {i : Bin} (hi : i ∈ ν.support) : 0 < i.2 := by
  let P := (T.atKey s).ports
  have hc : IdleLaw.mass s.val i.2 ∈ PartnerPorts.portBand (T.atKey s).d i.2 := by
    rw [idlePortBand_eq_Ioo _ P.spacingPositive]
    exact ⟨by linarith [P.spacingPositive], by linarith [P.spacingPositive]⟩
  have hlo := (P.bands i.2 (P.usedLines ν hν i hi) hc).1
  have hr : 0 < r s.val.1 := by unfold r; positivity
  have hp := (div_pos (Real.rpow_pos_of_pos hr (2 / 5 : ℝ))
    (zero_lt_one.trans P.large)).trans_le hlo
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h, IdleLaw.mass] at hp

private theorem bandList_positive (u : RecordAt (T := T) s)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    {ν : IdleLaw.Word} (hν : ν ∈ (T.atKey s).ports.usedWords)
    (j : Fin (bandList s u ν).length) : 0 < ((bandList s u ν).get j).2.2 := by
  let q := (bandList s u ν).get j
  change 0 < q.2.2
  have hq : q ∈ historyBands s u ν := by
    rw [← bandList_coe]
    exact Multiset.mem_coe.mpr (List.get_mem _ _)
  rw [historyBands, Multiset.mem_add, Multiset.mem_sum] at hq
  rcases hq with ⟨k, hk, hq⟩ | hq
  · obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp hq
    rw [← he]
    exact (hu k (Finset.mem_range.mp hk) i ((Finsupp.mem_toMultiset _ _).mp hi)).1
  · obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp hq
    rw [← he]
    exact partnerWord_positive s hν ((Finsupp.mem_toMultiset _ _).mp hi)

private def wordNorm (ν : IdleLaw.Word) : ℂ :=
  ν.prod fun _ n => (Real.sqrt n.factorial : ℂ)⁻¹

private def historyNorm (u : RecordAt (T := T) s) (ν : IdleLaw.Word) : ℂ :=
  (∏ k ∈ Finset.range (T.atKey s).noSlots, wordNorm (u.emitted k)) * wordNorm ν

private theorem wordOverlap_conj {u : IdleLaw.Setting} (d : Mesh u) (H : Harmonics)
    (a : ℤ) (ν : IdleLaw.Word) (g : Amp) :
    conj (PartnerPorts.wordOverlap c H d a ν g) =
      (ν.toMultiset.map (fun i => pairAmp g (IdleLaw.wave c H d i a))).prod * wordNorm ν := by
  rw [← Multiset.prod_map_toList, QG.Approximation.product_letters]
  unfold PartnerPorts.wordOverlap wordNorm Finsupp.prod
  rw [map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_div₀, map_pow, pair_conj, Complex.conj_ofReal, div_eq_mul_inv]

private theorem bareHistory_pair (u : RecordAt (T := T) s) (a : ℕ) (ν : IdleLaw.Word)
    (g : Amp) :
    (∏ j : Fin (bandList s u ν).length,
      pairAmp g (bandMode (T := T) s a ((bandList s u ν).get j))) * historyNorm s u ν =
      PartnerHistory.ordinaryOverlap c B.H (T.atKey s).d (T.atKey s).noSlots u.emitted g *
        conj (PartnerPorts.wordOverlap c B.H (T.atKey s).d (-(a : ℤ)) ν g) := by
  let e := fun q : BandLabel => pairAmp g (bandMode (T := T) s a q)
  have hprod : (∏ j : Fin (bandList s u ν).length, e ((bandList s u ν).get j)) =
      ((historyBands s u ν).map e).prod := by
    rw [← List.prod_ofFn]
    change (List.ofFn (e ∘ (bandList s u ν).get)).prod = _
    rw [← List.map_ofFn, List.ofFn_get]
    exact Multiset.prod_map_toList _ _
  change (∏ j : Fin (bandList s u ν).length, e ((bandList s u ν).get j)) * _ = _
  rw [hprod, historyBands, Multiset.map_add, Multiset.prod_add,
    ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_map, Function.comp_def, e,
    bandMode, Option.getD_some, Option.getD_none, historyNorm, PartnerHistory.ordinaryOverlap,
    wordOverlap_conj, Finset.prod_mul_distrib]
  ring

/-- A single ordinary history and legal partner word, represented as one
symmetrized occupation vector on the physical Fock carrier. -/
private def frequencyRow (u : RecordAt (T := T) s) (a : ℕ)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    (ν : IdleLaw.Word) : x.H.E :=
  if hν : ν ∈ (T.atKey s).ports.usedWords then
    (historyNorm s u ν * (Real.sqrt (bandList s u ν).length.factorial : ℂ)) •
      occupationVector x (fun j => bandMode_valid (T := T) s a (bandList_positive s u hu hν j))
  else 0

private theorem frequencyRow_pair (u : RecordAt (T := T) s) (a : ℕ)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    {ν : IdleLaw.Word} (hν : ν ∈ (T.atKey s).ports.usedWords) {g : Amp} (hg : Amplitude g) :
    ⟪x.F.expVec g, frequencyRow s u a hu ν⟫_ℂ =
      PartnerHistory.ordinaryOverlap c B.H (T.atKey s).d (T.atKey s).noSlots u.emitted g *
        conj (PartnerPorts.wordOverlap c B.H (T.atKey s).d (-(a : ℤ)) ν g) := by
  rw [frequencyRow, dite_eq_left hν, inner_smul_right, occupationVector_pair _ hg,
    ← mul_assoc, mul_assoc (historyNorm s u ν), mul_inv_cancel₀, mul_one, mul_comm]
  · exact bareHistory_pair s u a ν g
  · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

private def bandSubmodule (u : RecordAt (T := T) s) : Submodule ℂ x.H.E where
  carrier := {v | RowBandAssignments s u v}
  zero_mem' := by
    let S := QG.Scalar.Microscopic.visitSectors x
    intro n
    have hz := S.wave_smul n 0 (0 : x.H.E)
    simp only [zero_smul] at hz
    filter_upwards [hz] with k hk σ hne
    exact (hne (congrFun hk σ)).elim
  add_mem' := by
    let S := QG.Scalar.Microscopic.visitSectors x
    intro v w hv hw n
    filter_upwards [S.wave_add n v w, hv n, hw n] with k hk hvk hwk σ hne
    by_cases h : x.F.wave n v k σ = 0
    · apply hwk σ
      intro he
      exact hne (by
        have hx := congrFun hk σ
        change x.F.wave n (v + w) k σ = x.F.wave n v k σ + x.F.wave n w k σ at hx
        simpa only [h, he, add_zero] using hx)
    · exact hvk σ h
  smul_mem' := by
    let S := QG.Scalar.Microscopic.visitSectors x
    intro z v hv n
    filter_upwards [S.wave_smul n z v, hv n] with k hk hvk σ hne
    apply hvk σ
    intro he
    exact hne (by
      have hx := congrFun hk σ
      change x.F.wave n (z • v) k σ = z • x.F.wave n v k σ at hx
      simpa only [he, smul_zero] using hx)

private theorem frequencyRow_mem (u : RecordAt (T := T) s) (a : ℕ)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    (ν : IdleLaw.Word) : frequencyRow s u a hu ν ∈ bandSubmodule s u := by
  unfold frequencyRow
  split
  · rename_i hν
    apply (bandSubmodule s u).smul_mem
    exact occupationVector_bandAssignments s u a hν _
  · exact (bandSubmodule s u).zero_mem

private theorem encoded_used {j : (T.atKey s).partnerFrame.Index}
    {τ : IdleLaw.Word} (hτ : τ ∈ ((T.atKey s).ports.angle j.1).support) (π : Equiv.Perm (Fin 3)) :
    (T.atKey s).ports.layout.encode j.2 τ π ∈ (T.atKey s).ports.usedWords := by
  apply Finset.mem_biUnion.mpr
  exact ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨τ, hτ, Finset.mem_image.mpr ⟨π, Finset.mem_univ _, rfl⟩⟩⟩

private def expandedFrequencyRow (u : RecordAt (T := T) s) (a : ℕ)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    (j : (T.atKey s).partnerFrame.Index) : x.H.E :=
  let P := (T.atKey s).ports
  (P.angle j.1).sum fun τ z =>
    if j.2.1 then
      z • ((Real.sqrt 6 : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) •
          frequencyRow s u a hu (P.layout.encode j.2 τ π))
    else z • frequencyRow s u a hu (P.layout.encode j.2 τ 1)

private theorem expandedFrequencyRow_mem (u : RecordAt (T := T) s) (a : ℕ)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    (j : (T.atKey s).partnerFrame.Index) :
    expandedFrequencyRow s u a hu j ∈ bandSubmodule s u := by
  unfold expandedFrequencyRow Finsupp.sum
  apply (bandSubmodule s u).sum_mem
  intro τ _
  split
  · apply (bandSubmodule s u).smul_mem
    apply (bandSubmodule s u).smul_mem
    apply (bandSubmodule s u).sum_mem
    intro π _
    exact (bandSubmodule s u).smul_mem _ (frequencyRow_mem s u a hu _)
  · exact (bandSubmodule s u).smul_mem _ (frequencyRow_mem s u a hu _)

private theorem physicalRow_eq (u : RecordAt (T := T) s) {a : ℕ} (ha : a < (T.atKey s).noSlots)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    (j : (T.atKey s).partnerFrame.Index) :
    (T.atKey s).history.vector (T.atKey s).noSlots u.emitted a j =
      expandedFrequencyRow s u a hu j := by
  apply QG.Recognition.eqByTotal (QG.Scalar.Microscopic.visitSectors x).total
  intro g
  rw [QG.Scalar.Microscopic.visitSectors_expVec x g.val g.property]
  let M := T.atKey s
  rw [M.history.product _ _ hu a ha j g.val g.property,
    M.history.ordinaryExpansion _ _ hu g.val g.property, M.ports.expansion _ _ _ g.property]
  unfold expandedFrequencyRow Finsupp.sum
  rw [Finset.mul_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  have hpair (π : Equiv.Perm (Fin 3)) :=
    frequencyRow_pair s u a hu (encoded_used s (j := j) hτ π) g.property
  by_cases hsign : j.2.1 = true
  · let O := PartnerHistory.ordinaryOverlap c B.H M.d M.noSlots u.emitted g.val
    let W (π : Equiv.Perm (Fin 3)) :=
      conj (PartnerPorts.wordOverlap c B.H M.d (-(a : ℤ)) (M.ports.layout.encode j.2 τ π) g.val)
    let z (π : Equiv.Perm (Fin 3)) : ℂ := (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ)
    have hs : (∑ π, z π * (O * W π)) = O * ∑ π, z π * W π := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp only [PartnerPorts.signedOverlap, ite_eq_left hsign, inner_smul_right, inner_sum, hpair]
    change O * ((M.ports.angle j.1) τ * ((∑ π, z π * W π) / (Real.sqrt 6 : ℂ))) =
      (M.ports.angle j.1) τ * ((Real.sqrt 6 : ℂ)⁻¹ * ∑ π, z π * (O * W π))
    rw [hs]
    ring
  · simp only [PartnerPorts.signedOverlap, ite_eq_right hsign, inner_smul_right, hpair]
    ring

/-- On each nonzero spin component, the actual canonical row has the
exact recorded ordinary histogram and a physical partner word. -/
theorem rowBandAssignments (u : RecordAt (T := T) s)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    {a : ℕ} (ha : a < (T.atKey s).noSlots) (j : (T.atKey s).partnerFrame.Index) :
    RowBandAssignments s u ((T.atKey s).history.vector (T.atKey s).noSlots u.emitted a j) := by
  rw [physicalRow_eq s u ha hu j]
  exact expandedFrequencyRow_mem s u a hu j

/-- The physical count generators satisfy the band premise of the clipped
frequency bound using just the canonical history and partner data. -/
theorem countBandAssignments (counts : SortedCountCoverage.CountFamily T) :
    CountBandAssignments s counts := by
  intro l
  dsimp only
  intro a ha _ j
  exact rowBandAssignments s ((counts s).result l) ((counts s).packet l).1 ha j

end QG.Scalar.Evaporation.SortedHistoryBands
