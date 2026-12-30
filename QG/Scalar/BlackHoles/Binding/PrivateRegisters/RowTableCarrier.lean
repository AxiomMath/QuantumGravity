import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTablePrice
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowEnergy
import QG.Boson.Diagonal

/-! The scalar-carrier sets of the canonical rows and the global measurable
ordinary Fock table. The default price on the complement is zero. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Boson
open scoped Topology Classical BigOperators
open QG.Canonical.BindingRanges (scale rowSpan)

namespace QG.Scalar.Binding.RowTableCarrier

open RowTablePrice

variable {b : Radius} (p : Body.Calibration b) (c : Constants)

set_option maxHeartbeats 900000 in
private theorem measurable_scalarRow (a : ℝ) (copy hard : Bool) (n : ℕ) :
    MeasurableSet {z : Space3 × Shell n | Body.row p c a copy hard z.1 z.2 (fun _ => sc)} := by
  let q := fun z : Space3 × Shell n => z.1
  let k := fun z : Space3 × Shell n => z.2
  have hq : Measurable q := measurable_fst
  have hk : Measurable k := measurable_snd
  have hlow := (measurable_bandSum c (n := n) (I := Body.low a) measurableSet_Ioc).comp hk
  have hhard := (measurable_bandSum c (n := n) (I := Body.hardBand a) measurableSet_Ioo).comp hk
  have hhn := (measurable_num c (n := n) (I := Body.hardBand a) measurableSet_Ioo).comp hk
  have hsecSet : MeasurableSet {v : ℝ | Body.secondMarker a v} := by
    unfold Body.secondMarker
    exact measurableSet_le ((measurable_id.sub_const (a^(-3/5:ℝ))).abs)
      (measurable_const (a := a^(-3/5:ℝ)/30))
  have hsec := (measurable_num c (n := n) hsecSet).comp hk
  have hfreq (i : Fin n) := (measurable_frequency_at c i).comp hk
  have hQ : MeasurableSet {z | ‖q z‖ ≤ a^(-7/8:ℝ)} :=
    measurableSet_le hq.norm measurable_const
  have hN : MeasurableSet {z : Space3 × Shell n | (n : ℝ) + 3 ≤ a ^ 5} :=
    MeasurableSet.const _
  have hsum : Measurable (fun z => ∑ i, k z i) :=
    Finset.univ.measurable_sum fun i _ => (measurable_pi_apply i).comp hk
  have hL : Measurable (fun _ : Space3 × Shell n => c.length) := measurable_const
  have htotal : Measurable (fun z => q z + c.length • ∑ i, k z i) := hq.add (hL.smul hsum)
  have ht : MeasurableSet {z | ‖q z + c.length • ∑ i, k z i‖ ≤
      (if copy then a/50 else a^(1/16:ℝ))} :=
    measurableSet_le htotal.norm measurable_const
  let price (z : Space3 × Shell n) :=
    Body.price p c a hard (k z) - if hard then Body.bandSum c (k z) (Body.low a) else 0
  have hprice : Measurable price := by
    unfold price
    apply ((measurable_price p c (n := n) a hard).comp hk).sub
    split
    · exact hlow
    · exact measurable_const
  have hp : MeasurableSet {z | |price z - a| ≤ 8 * a^(3/4:ℝ)} :=
    measurableSet_le (hprice.sub measurable_const).abs measurable_const
  have hlegs : MeasurableSet {z | ∀ i,
      frequency c (k z i) ∈ Body.low a ∨ frequency c (k z i) ∈ Body.filling a ∨
      (sc = sc ∧ (frequency c (k z i) ∈ Body.hardBand a ∨
        copy = true ∧ Body.secondMarker a (frequency c (k z i))))} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact ((hfreq i) measurableSet_Ioc).union (((hfreq i) measurableSet_Icc).union
      ((MeasurableSet.const (sc = sc)).inter
        (((hfreq i) measurableSet_Ioo).union
          ((MeasurableSet.const (copy = true)).inter ((hfreq i) hsecSet)))))
  have he : MeasurableSet {z | Body.num c (k z) {v | Body.secondMarker a v} = 0 ∨
      copy = true ∧ Body.num c (k z) {v | Body.secondMarker a v} = 3} :=
    (measurableSet_eq_fun hsec measurable_const).union
      ((MeasurableSet.const (copy = true)).inter (measurableSet_eq_fun hsec measurable_const))
  have htail : MeasurableSet {z | if hard then
      (Body.num c (k z) (Body.hardBand a) = 8 ∨ Body.num c (k z) (Body.hardBand a) = 9) ∧
        Body.bandSum c (k z) (Body.low a) ≤ (if copy then 2*a else a/3) ∧
        |Body.bandSum c (k z) (Body.hardBand a) - price z| ≤ a^(1/10:ℝ)
      else ¬ copy ∧ Body.num c (k z) (Body.hardBand a) = 0 ∧
        Body.bandSum c (k z) (Body.low a) ≤ a^(17/16:ℝ)} := by
    cases hard
    · change MeasurableSet (_ ∩ (_ ∩ _))
      exact (MeasurableSet.const (¬ copy)).inter
        ((measurableSet_eq_fun hhn measurable_const).inter
          (measurableSet_le hlow measurable_const))
    · change MeasurableSet (_ ∩ (_ ∩ _))
      exact ((measurableSet_eq_fun hhn measurable_const).union
        (measurableSet_eq_fun hhn measurable_const)).inter
          ((measurableSet_le hlow measurable_const).inter
            (measurableSet_le (hhard.sub hprice).abs measurable_const))
  change MeasurableSet ({z | ‖q z‖ ≤ a^(-7/8:ℝ)} ∩
    ({z : Space3 × Shell n | (n : ℝ) + 3 ≤ a ^ 5} ∩
    ({z | ‖q z + c.length • ∑ i, k z i‖ ≤ (if copy then a/50 else a^(1/16:ℝ))} ∩
    ({z | |price z - a| ≤ 8 * a^(3/4:ℝ)} ∩ (_ ∩ (_ ∩ _))))))
  exact hQ.inter (hN.inter (ht.inter (hp.inter (hlegs.inter (he.inter htail)))))

private def witnessCarrier (m : ℕ) (copy : Bool) {n : ℕ}
    (hard : Bool) (τ : Equiv.Perm (Fin (n + 3))) (w : Shell (n + 3)) : Prop :=
  let y (i : Fin 3) := τ (Fin.natAdd n i)
  let z (i : Fin n) := τ (Fin.castAdd 3 i)
  let q := c.length • ∑ i, w (y i)
  (∀ i, Body.marker (scale m) copy (frequency c (w (y i))) ≠ 0) ∧
    Body.row p c (scale m) copy hard q (w ∘ z) (fun _ => sc)

/-- A momentum point belongs to a row carrier when some permutation
picks its three markers and a paid scalar residual row. -/
def carrier (m : ℕ) (copy : Bool) : (n : ℕ) → Set (Shell n)
  | _n+3 => {w | ∃ hard τ, witnessCarrier p c m copy hard τ w}
  | _ => ∅

private theorem marker_measurable (a : ℝ) (copy : Bool) :
    Measurable (Body.marker a copy) := by
  unfold Body.marker baseBump
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) measurable_const
  · fun_prop
  · exact measurable_const

theorem carrier_measurable (m : ℕ) (copy : Bool) :
    ∀ n, MeasurableSet (carrier p c m copy n) := by
  intro n
  match n with
  | 0 | 1 | 2 => exact MeasurableSet.empty
  | n+3 =>
    change MeasurableSet {w | ∃ hard τ, witnessCarrier p c m copy hard τ w}
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro hard
    apply MeasurableSet.iUnion
    intro τ
    let y (i : Fin 3) := τ (Fin.natAdd n i)
    let z (i : Fin n) := τ (Fin.castAdd 3 i)
    let Q (w : Shell (n+3)) := c.length • ∑ i, w (y i)
    let K (w : Shell (n+3)) := w ∘ z
    have hQ : Measurable Q := by
      have hs : Measurable (fun w : Shell (n+3) => ∑ i : Fin 3, w (y i)) :=
        Finset.univ.measurable_sum fun i _ => measurable_pi_apply (y i)
      exact (measurable_const (a := c.length)).smul hs
    have hK : Measurable K := Measurable.of_eval fun i => measurable_pi_apply (z i)
    refine MeasurableSet.inter ?_ ((hQ.prodMk hK) (measurable_scalarRow p c (scale m) copy hard n))
    change MeasurableSet {w : Shell (n+3) | ∀ i, Body.marker (scale m) copy (frequency c (w (y i))) ≠ 0}
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact (measurableSet_eq_fun ((marker_measurable _ _).comp (measurable_frequency_at c (y i)))
      measurable_const).compl

theorem carrier_perm (m : ℕ) (copy : Bool) (n : ℕ) (π : Equiv.Perm (Fin n)) (w : Shell n) :
    w ∘ π ∈ carrier p c m copy n ↔ w ∈ carrier p c m copy n := by
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 =>
    change (∃ hard τ, witnessCarrier p c m copy hard τ (w ∘ π)) ↔
      (∃ hard τ, witnessCarrier p c m copy hard τ w)
    constructor
    · rintro ⟨hard, τ, h⟩
      exact ⟨hard, τ.trans π, h⟩
    · rintro ⟨hard, τ, h⟩
      refine ⟨hard, τ.trans π.symm, ?_⟩
      simpa [witnessCarrier, Function.comp_def] using h

theorem sectionWave_mem_carrier {x : Realized c} {m n : ℕ} {copy hard : Bool} {U : Set ℝ}
    {g : Space3 → Sector n} {w : Shell (n + 3)} {σ : Spins (n+3)}
    (h : Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0) :
    w ∈ carrier p c m copy (n+3) := by
  obtain ⟨τ, hmarker, hrow, _⟩ := MarkerRows.sectionWave_witness p h
  change ∃ hard τ, witnessCarrier p c m copy hard τ w
  refine ⟨hard, τ, (fun i => (hmarker i).2), ?_⟩
  obtain ⟨hq, hn, ht, hp, hlegs, he, htail⟩ := hrow
  refine ⟨hq, hn, ht, hp, fun i => ?_, he, htail⟩
  rcases hlegs i with h | h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨rfl, h⟩)

private theorem marker_nonneg (a : ℝ) (copy : Bool) (d : ℝ) :
    0 ≤ Body.marker a copy d := by
  unfold Body.marker baseBump
  split_ifs <;> positivity

theorem carrier_sectionWave_exists (x : Realized c) {m n : ℕ} {copy : Bool}
    {w : Shell (n + 3)} (hw : w ∈ carrier p c m copy (n+3)) :
    ∃ hard, Body.sectionWave p x (scale m) copy hard Set.univ
      (fun _ _ _ => 1) w (fun _ => sc) ≠ 0 := by
  change ∃ hard τ, witnessCarrier p c m copy hard τ w at hw
  obtain ⟨hard, τ, hmarker, hrow⟩ := hw
  refine ⟨hard, ?_⟩
  let F (π : Equiv.Perm (Fin (n+3))) : ℝ :=
    if Body.row p c (scale m) copy hard (c.length • ∑ i : Fin 3, w (π (Fin.natAdd n i)))
        (w ∘ fun i => π (Fin.castAdd 3 i)) (fun _ => sc)
      then ∏ i : Fin 3, Body.marker (scale m) copy (frequency c (w (π (Fin.natAdd n i))))
      else 0
  have hterm : Body.sectionWave p x (scale m) copy hard Set.univ (fun _ _ _ => 1) w (fun _ => sc) =
      ((∑ π, F π : ℝ) : ℂ) := by
    unfold Body.sectionWave
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro π _
    have hs : (fun _ : Fin (n+3) => sc) ∘ (fun i : Fin n => π (Fin.castAdd 3 i)) =
        fun _ : Fin n => sc := rfl
    simp only [eq_self, forall_const, true_and, Set.mem_univ, and_true, mul_one, hs]
    dsimp only [F]
    by_cases hπ : Body.row p c (scale m) copy hard
        (c.length • ∑ i : Fin 3, w (π (Fin.natAdd n i)))
        (w ∘ fun i => π (Fin.castAdd 3 i)) (fun _ => sc)
    · rw [ite_eq_left hπ, ite_eq_left hπ, Complex.ofReal_prod]
    · rw [ite_eq_right hπ, ite_eq_right hπ, Complex.ofReal_zero]
  rw [hterm, Complex.ofReal_ne_zero]
  have hnonneg (π : Equiv.Perm (Fin (n+3))) : 0 ≤ F π := by
    unfold F
    split_ifs
    · exact Finset.prod_nonneg fun i _ => marker_nonneg _ _ _
    · exact le_rfl
  have hpos : 0 < F τ := by
    dsimp only [F]
    rw [ite_eq_left hrow]
    exact Finset.prod_pos fun i _ => lt_of_le_of_ne (marker_nonneg _ _ _) (hmarker i).symm
  exact ne_of_gt (hpos.trans_le (Finset.single_le_sum (fun π _ => hnonneg π) (Finset.mem_univ τ)))

theorem carrier_disjoint (x : Realized c) {first : ℕ}
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first)
    {m k : ℕ} (hm : max 1024 first ≤ m) (hk : max 1024 first ≤ k)
    {copy copy' : Bool} (hdiff : (m, copy) ≠ (k, copy')) (n : ℕ) :
    Disjoint (carrier p c m copy n) (carrier p c k copy' n) := by
  match n with
  | 0 | 1 | 2 => simp [carrier]
  | n+3 =>
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    obtain ⟨hard₁, h₁⟩ := carrier_sectionWave_exists p c x hw₁
    obtain ⟨hard₂, h₂⟩ := carrier_sectionWave_exists p c x hw₂
    exact GlobalRowSpans.sectionWavesApart p (Real.rpow_pos_of_pos p.price.1 _) enclosure hm hk hdiff h₁ h₂

private def admitted (first n : ℕ) (i : ℕ × Bool) : Set (Shell n) :=
  if max 1024 first ≤ i.1 then carrier p c i.1 i.2 n else ∅

private theorem admitted_measurable (first n : ℕ) (i : ℕ × Bool) :
    MeasurableSet (admitted p c first n i) := by
  unfold admitted
  split_ifs
  · exact carrier_measurable p c _ _ n
  · exact MeasurableSet.empty

private theorem admitted_perm (first n : ℕ) (i : ℕ × Bool)
    (π : Equiv.Perm (Fin n)) (w : Shell n) :
    w ∘ π ∈ admitted p c first n i ↔ w ∈ admitted p c first n i := by
  unfold admitted
  split_ifs
  · exact carrier_perm p c _ _ n π w
  · rfl

private theorem admitted_pairwise {first : ℕ} (x : Realized c)
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first)
    (n : ℕ) : Pairwise (fun i j => Disjoint (admitted p c first n i) (admitted p c first n j)) := by
  intro i j hij
  unfold admitted
  by_cases hi : max 1024 first ≤ i.1
  · by_cases hj : max 1024 first ≤ j.1
    · rw [ite_eq_left hi, ite_eq_left hj]
      exact carrier_disjoint p c x enclosure hi hj hij n
    · simp [hi, hj]
  · simp [hi]

/-- One row symbol on each admitted carrier, and zero on their complement. -/
def value (first n : ℕ) (w : Shell n) : ℝ :=
  if h : ∃ i, w ∈ admitted p c first n i then tablePrice p c h.choose.1 w else 0

private theorem value_eq_of_admitted {first n : ℕ} (hApart :
    Pairwise (fun i j => Disjoint (admitted p c first n i) (admitted p c first n j)))
    {i : ℕ × Bool} {w : Shell n} (hw : w ∈ admitted p c first n i) :
    value p c first n w = tablePrice p c i.1 w := by
  have h : ∃ j, w ∈ admitted p c first n j := ⟨i, hw⟩
  have heq : h.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (hApart hn) h.choose_spec hw
  unfold value
  rw [dite_eq_left h, heq]

private theorem value_measurable {first n : ℕ} (hApart :
    Pairwise (fun i j => Disjoint (admitted p c first n i) (admitted p c first n j))) :
    Measurable (value p c first n) := by
  intro U hU
  have hpre : (value p c first n) ⁻¹' U =
      (⋃ i, admitted p c first n i ∩ (tablePrice p c i.1) ⁻¹' U) ∪
        ((⋃ i, admitted p c first n i)ᶜ ∩ {w | (0 : ℝ) ∈ U}) := by
    ext w
    by_cases hw : ∃ i, w ∈ admitted p c first n i
    · obtain ⟨i, hi⟩ := hw
      constructor
      · intro h
        rw [mem_preimage, value_eq_of_admitted p c hApart hi] at h
        exact Or.inl (mem_iUnion.mpr ⟨i, hi, h⟩)
      · rintro (h | h)
        · obtain ⟨j, hj, ht⟩ := mem_iUnion.mp h
          change value p c first n w ∈ U
          rwa [value_eq_of_admitted p c hApart hj]
        · exact (h.1 (mem_iUnion.mpr ⟨i, hi⟩)).elim
    · have h0 : value p c first n w = 0 := dite_eq_right hw
      simp only [mem_preimage, h0, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff,
        mem_ofPred_eq]
      exact ⟨fun h => Or.inr ⟨hw, h⟩, fun h =>
        h.elim (fun ⟨i, hi, _⟩ => (hw ⟨i, hi⟩).elim) And.right⟩
  rw [hpre]
  exact (MeasurableSet.iUnion fun i => (admitted_measurable p c first n i).inter
    (measurable_tablePrice p c i.1 n hU)).union
    ((MeasurableSet.iUnion fun i => admitted_measurable p c first n i).compl.inter
      (MeasurableSet.const ((0 : ℝ) ∈ U)))

private theorem value_perm {first n : ℕ} (hApart :
    Pairwise (fun i j => Disjoint (admitted p c first n i) (admitted p c first n j)))
    (π : Equiv.Perm (Fin n)) (w : Shell n) :
    value p c first n (w ∘ π) = value p c first n w := by
  by_cases hw : ∃ i, w ∈ admitted p c first n i
  · obtain ⟨i, hi⟩ := hw
    have hp : w ∘ π ∈ admitted p c first n i := (admitted_perm p c first n i π w).mpr hi
    rw [value_eq_of_admitted p c hApart hp, value_eq_of_admitted p c hApart hi]
    exact tablePrice_perm p c i.1 w π
  · have hp : ¬ ∃ i, w ∘ π ∈ admitted p c first n i := fun ⟨i, hi⟩ =>
      hw ⟨i, (admitted_perm p c first n i π w).mp hi⟩
    simp [value, hw, hp]


private theorem carrier_neg (m : ℕ) (copy : Bool) (n : ℕ) (w : Shell n) :
    -w ∈ carrier p c m copy n ↔ w ∈ carrier p c m copy n := by
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 =>
    change (∃ hard τ, witnessCarrier p c m copy hard τ (-w)) ↔
      (∃ hard τ, witnessCarrier p c m copy hard τ w)
    have hw (hard : Bool) (τ : Equiv.Perm (Fin (n+3))) :
        witnessCarrier p c m copy hard τ (-w) ↔ witnessCarrier p c m copy hard τ w := by
      unfold witnessCarrier
      dsimp only
      rw [show (-w) ∘ (fun i : Fin n => τ (Fin.castAdd 3 i)) =
          -(w ∘ (fun i : Fin n => τ (Fin.castAdd 3 i))) from rfl]
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, smul_neg, RowMate.row_neg,
        frequency, norm_neg]
    simp only [hw]

private theorem admitted_neg (first n : ℕ) (i : ℕ × Bool) (w : Shell n) :
    -w ∈ admitted p c first n i ↔ w ∈ admitted p c first n i := by
  unfold admitted
  split
  · exact carrier_neg p c i.1 i.2 n w
  · rfl

/-- The common Fock table is invariant under conjugate reflection's
momentum reversal, including its entire complementary zero level. -/
theorem value_neg {first : ℕ} (x : Realized c)
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first)
    (n : ℕ) (w : Shell n) : value p c first n (-w) = value p c first n w := by
  by_cases h : ∃ i, w ∈ admitted p c first n i
  · obtain ⟨i, hi⟩ := h
    have hj := (admitted_neg p c first n i w).mpr hi
    rw [value_eq_of_admitted p c (admitted_pairwise p c x enclosure n) hi,
      value_eq_of_admitted p c (admitted_pairwise p c x enclosure n) hj]
    have hn : Body.num c (-w) (Body.hardBand (scale i.1)) =
        Body.num c w (Body.hardBand (scale i.1)) := by
      unfold Body.num
      exact congrArg Finset.card (Finset.filter_congr fun k _ => by simp [frequency])
    rw [tablePrice, tablePrice, hn, RowMate.price_neg]
  · have hn : ¬ ∃ i, -w ∈ admitted p c first n i := by simpa only [admitted_neg] using h
    rw [value, dite_eq_right hn, value, dite_eq_right h]

/-- The single permutation-invariant ordinary observable for every admitted
row. It preserves the actual momentum measure on the whole Fock space. -/
def tableObservable {first : ℕ} (x : Realized c)
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first) :
    ShellObservable ℝ where
  value := value p c first
  measurable n := value_measurable p c (admitted_pairwise p c x enclosure n)
  perm n := value_perm p c (admitted_pairwise p c x enclosure n)

/-- Agreement with the canonical tuple price on all coefficient supports
of each admitted scale and copy. -/
theorem tableObservable_section {first : ℕ} (x : Realized c)
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first)
    {m n : ℕ} (hm : max 1024 first ≤ m) {copy hard : Bool} {U : Set ℝ}
    {g : Space3 → Sector n} {w : Shell (n+3)} {σ : Spins (n+3)}
    (h : Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0) :
    (tableObservable p c x enclosure).value (n+3) w = tablePrice p c m w := by
  change value p c first (n+3) w = tablePrice p c m w
  apply value_eq_of_admitted p c (admitted_pairwise p c x enclosure (n+3)) (i := (m, copy))
  rw [admitted, ite_eq_left hm]
  exact sectionWave_mem_carrier p c h

end QG.Scalar.Binding.RowTableCarrier
