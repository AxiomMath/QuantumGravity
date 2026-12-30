import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalArrivalOrientation
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningEntry
import QG.Scalar.BlackHoles.Records.Memory.Readout

/-! Ordered admission at exhaustion (Volume V, onset). The entropy
price is a function of the actual hard mass. It works for both pulses
at a key, before the launch radius or any mixer is chosen. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH (oldEntropy sourceEnd mf startTime)
open QG.Canonical.BH.IdleLaw (Live entry actualAt arrive)
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Evaporation.TerminalAdmission

open QG.Scalar.Microscopic PhysicalStationaryOpening PhysicalArrival
open private retainedFraction_mem from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalArrival
open private meshReciprocal meshReciprocal_antitone meshReciprocal_bounds meshReciprocal_tendsto
  from QG.Scalar.BlackHoles.Records.Histories.Mesh

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- Per unit of squared *hard* mass, the exhaustion cost is independent
of both the pulse and the radius. -/
def exhaustionCost (F : Barrier) : ℝ :=
  sigmaRate F / (2 * alpha F) * (1 - retainedFraction F ^ 2)

theorem oldEntropy_exhaustion (B : QG.Canonical.BH.System w f J F) (i : Bool) :
    oldEntropy B.pair F i (sourceEnd B.pair i) = exhaustionCost F * mf B.pair i ^ 2 := by
  rw [QG.Canonical.BH.oldEntropy, min_self]
  change _ * (_ - QG.Canonical.BH.atExhaustion B.pair F i ^ 2) = _
  rw [exhaustion_eq_retained (B := B) i, exhaustionCost]
  ring

theorem exhaustionCost_nonneg (F : Barrier) : 0 ≤ exhaustionCost F := by
  have h := retainedFraction_mem F
  have ha := Barriers.alpha_pos F
  have hs := Barriers.sigmaRate_pos F
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (by
    simpa using pow_le_pow_left₀ h.1 h.2 2))

theorem exhaustionCost_lt (B : QG.Canonical.BH.System w f J F)
    (hσ : sigmaRate F ≤ 0.0036) : exhaustionCost F < 9/10 := by
  have h := (Barriers.oldEntropy_at_exhaustion_mesh B.pair F false hσ).1
  rw [oldEntropy_exhaustion] at h
  have hm := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 31/32)
    (Barriers.mf_bounds B.pair false).1.le 2
  linarith only [h, mul_le_mul_of_nonneg_left hm (exhaustionCost_nonneg F)]

/-- A common envelope for the occupied span, including the finite grids,
spin orbits and both signs. At a fixed stage the slack is positive. -/
def admissionSize (F : Barrier) (k : ℕ) (s : IdleLaw.Setting) : ℕ :=
  ⌊Real.exp ((exhaustionCost F + meshReciprocal k / 8) * M (tag s) ^ 2)⌋₊

theorem admissionSize_pos (F : Barrier) (k : ℕ) (s : IdleLaw.Setting) :
    0 < admissionSize F k s := by
  have h := exhaustionCost_nonneg F
  have ht := (meshReciprocal_bounds k).1
  exact (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr (by positivity))

theorem log_le_of_admitted {k n : ℕ} {s : IdleLaw.Setting} (hn : 0 < n)
    (h : n ≤ admissionSize F k s) :
    Real.log n ≤ (exhaustionCost F + meshReciprocal k / 8) * M (tag s) ^ 2 :=
  (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hn)).mpr
    ((Nat.cast_le.mpr h).trans (Nat.floor_le (Real.exp_pos _).le))

private theorem mesh_half (k : ℕ) : meshReciprocal k ≤ 1 / 2 :=
  (meshReciprocal_antitone (Nat.zero_le k)).trans_eq (by norm_num [meshReciprocal])

theorem log_admissionSize_le (l : Live B) (k : ℕ) (hσ : sigmaRate F ≤ 0.0036) :
    Real.log (admissionSize F k l.val) ≤ l.val.2.1 ^ 2 := by
  have hmass : 0 ≤ l.val.2.1 :=
    (mul_nonneg (by norm_num) (by unfold r; positivity)).trans l.property.2.1.1
  have hp : prompt (tag l.val) ∈ Icc 0 (1/16) :=
    ⟨le_min l.property.1.2.2.1 (by norm_num), min_le_right _ _⟩
  have hM : 0 ≤ M (tag l.val) := mul_nonneg hmass (by linarith only [hp.2])
  have hM' : M (tag l.val) ≤ l.val.2.1 :=
    mul_le_of_le_one_right hmass (sub_le_self _ hp.1)
  exact (log_le_of_admitted (admissionSize_pos F k l.val) le_rfl).trans
    ((mul_le_of_le_one_left (sq_nonneg _) (by
      linarith only [exhaustionCost_lt B hσ, mesh_half k])).trans
        (pow_le_pow_left₀ hM hM' 2))

/-- Changing only the main-band cutoff leaves the rounded price and
entry invariant. This gives a fixed lower bound on the *actual* entry,
even as the cutoff tends to zero. -/
theorem eventually_entry_capacity (k : ℕ) (D : StageDesign) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      ∀ L : LivePartnerLayout B.clock.s l.val,
        let d := D.mesh L k
        l.val.2.1 ^ 2 + 1/16 * r l.val.1 ^ 2 ≤ d.rate * mass l.val (entry d B) ^ 2 := by
  filter_upwards [eventually_stationaryOpeningEntry (B := B) D.C (12/25) (by norm_num)]
    with j hj l hl L d
  let d' : Mesh l.val := { d with
    x₀ := 12/25
    allowed := by
      obtain ⟨h₁, h₂, h₃, _, hrest⟩ := d.allowed
      exact ⟨h₁, h₂, h₃, ⟨by norm_num, by norm_num⟩, hrest⟩ }
  have hm : 12/25 * l.val.2.1 ≤ mass l.val (entry d B) :=
    (hj l hl d' le_rfl le_rfl).2.1.1
  have hprice : 0.45 * r l.val.1 ≤ l.val.2.1 := l.property.2.1.1
  have hR : 0 < r l.val.1 := by unfold r; positivity
  have hpos : 0 ≤ l.val.2.1 := (by positivity : 0 ≤ 0.45 * r l.val.1).trans hprice
  have hrate : 6 ≤ d.rate := by
    change 6 ≤ 4 * Real.pi * (1 - meshReciprocal k)
    have hu := mul_le_mul_of_nonneg_left (mesh_half k) Real.pi_pos.le
    linarith only [hu, Real.pi_gt_three]
  calc
    _ ≤ 6 * (12/25 * l.val.2.1)^2 := by
      linarith only [pow_le_pow_left₀ (by positivity) hprice 2, sq_nonneg (r l.val.1)]
    _ ≤ _ := mul_le_mul hrate (pow_le_pow_left₀ (by positivity) hm 2)
      (sq_nonneg _) (by linarith only [hrate])

/-- Exponentially many copies fit alongside the admitted basis at the
actual initial level. The proof uses the original floor dimension. -/
theorem admitted_copies {l : Live B} (k : ℕ) (d : Mesh l.val)
    (hσ : sigmaRate F ≤ 0.0036)
    (hgap : l.val.2.1 ^ 2 + 1/16 * r l.val.1 ^ 2 ≤ d.rate * mass l.val (entry d B) ^ 2) :
    admissionSize F k l.val * ⌊Real.exp (1/16 * r l.val.1 ^ 2)⌋₊ ≤ dimension d (entry d B) := by
  refine Nat.le_floor ?_
  rw [Nat.cast_mul]
  calc
    _ ≤ Real.exp (Real.log (admissionSize F k l.val)) * Real.exp (1/16 * r l.val.1 ^ 2) := by
      rw [Real.exp_log (Nat.cast_pos.mpr (admissionSize_pos _ _ _))]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      exact (add_le_add_left (log_admissionSize_le l k hσ) _).trans hgap

/-- Put the ordered old basis on the initial axes. The full spin action
and its polynomial representatives belong to the same occupied basis. -/
def orderedEntrance {l : Live B} (k : ℕ) (d : Mesh l.val)
    (hσ : sigmaRate F ≤ 0.0036)
    (hgap : l.val.2.1 ^ 2 + 1/16 * r l.val.1 ^ 2 ≤ d.rate * mass l.val (entry d B) ^ 2)
    (n : ℕ) (hn : n ≤ admissionSize F k l.val)
    (rotate : Mat3 → Unitary (Dits n) (Dits n))
    (action : ∀ g h, spinFrame g → spinFrame h → rotate (g * h) = (rotate h).trans (rotate g))
    (spin : ∀ v w, ∃ p ∈ Driven.degree ⌊r l.val.1 ^ 2⌋₊,
      ∀ g, spinFrame g → p g = ⟪v, rotate g w⟫_ℂ) : Entrance B d where
  orient := n
  rotate := rotate
  action := action
  spin := spin
  enter := by
    have h₁ : 1 ≤ ⌊Real.exp (1/16 * r l.val.1 ^ 2)⌋₊ :=
      (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr (by positivity))
    have hc := hn.trans ((Nat.le_mul_of_pos_right _ h₁).trans (admitted_copies k d hσ hgap))
    exact Records.labelIso ⟨Fin.castLE hc, Fin.castLE_injective hc⟩

/-- Both pulses and their spin, sign and mesh labels can be collected
before choosing the ordered span. This pays the cardinality of the
whole list out of half the positive excess at each fixed stage. -/
theorem eventually_sum_le_admissionSize (k C : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      ∀ {ι : Type*} [Fintype ι] (rank : ι → ℕ),
        (Fintype.card ι : ℝ) ≤ r j ^ C →
        (∀ a, (rank a : ℝ) ≤ Real.exp (exhaustionCost F * M (tag l.val) ^ 2 +
          (meshReciprocal k / 100) * r j ^ 2)) →
        ∑ a, rank a ≤ admissionSize F k l.val := by
  have ht := (meshReciprocal_bounds k).1
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop ((C : ℝ) / (meshReciprocal k / 100))]
    with j hR l hl ι _ rank hcard hsize
  subst j
  have hr₀ : 0 < r l.val.1 := by unfold r; positivity
  have hp : prompt (tag l.val) ≤ 1/16 := min_le_right _ _
  have hm : 2/5 * r l.val.1 ≤ M (tag l.val) := calc
    _ ≤ 0.45 * r l.val.1 * (1 - 1/16) := by linarith
    _ ≤ _ := mul_le_mul l.property.2.1.1 (sub_le_sub_left hp 1)
      (by norm_num) ((by positivity : 0 ≤ 0.45 * r l.val.1).trans l.property.2.1.1)
  have hpoly : r l.val.1 ^ C ≤ Real.exp (meshReciprocal k / 100 * r l.val.1 ^ 2) := by
    rw [← Real.log_le_iff_le_exp (pow_pos hr₀ _), Real.log_pow]
    calc
      _ ≤ C * r l.val.1 :=
        mul_le_mul_of_nonneg_left (Real.log_le_self hr₀.le) (Nat.cast_nonneg C)
      _ ≤ _ := by
        have hc := (div_le_iff₀ (by positivity)).mp hR
        linarith only [mul_le_mul_of_nonneg_right hc hr₀.le]
  refine Nat.le_floor ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum (fun a _ => hsize a)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hcard.trans hpoly) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) ht.le]

section Table

variable {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (l : Live B) (L : LivePartnerLayout B.clock.s l.val),
    RoundedContact B l L k (D k) → Prop}
  (A : RoundedTail D accept) (defaults : EarlyRoundedDefaults A)
  {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
  (hfloor : charts.floor ≤ B.clock.s.floor)

local notation "T₀" => Family.table (A.family defaults charts copy hfloor)

/-- Use the actual hard-mass label of each source, so a single
preassigned size works even for overlapping pulses at different R. -/
theorem orientation_on_source (i : Bool)
    (hcount : ∀ (a : Live B) (h : A.floor ≤ a.val.1),
      (A.select a h).val.entrance.orient ≤ admissionSize F (A.stage a.val.1) a.val) :
    ∀ ε > (0 : ℝ), ∃ ζ > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ l ∈ sourceLabels B i R ζ, ∀ hk : QG.Canonical.BH.IdleLaw.activeKey B (key l),
      Real.log ((T₀).atKey ⟨key l, hk⟩).orient ≤
        R ^ 2 * (oldEntropy B.pair F i (sourceEnd B.pair i) + ε) := by
  intro ε hε
  let z := mf B.pair i
  let f (u : ℝ) := (exhaustionCost F + u) * (z + u) ^ 2
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have h₀ : f 0 < oldEntropy B.pair F i (sourceEnd B.pair i) + ε := by
    rw [oldEntropy_exhaustion]
    simpa only [f, z, add_zero] using lt_add_of_pos_right (exhaustionCost F * z ^ 2) hε
  obtain ⟨ζ, hζ, hc⟩ := (eventually_mem_nhdsWithin.and
    ((hf.eventually (gt_mem_nhds h₀)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  have ht := ((meshReciprocal_tendsto.comp A.cofinal).div_const (8 : ℝ)).eventually_le_const
    (show (0 : ℝ) / 8 < ζ by simpa using (show 0 < ζ from hζ))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ((eventually_ge_atTop A.floor).and ht)
  refine ⟨ζ, hζ, ?_⟩
  filter_upwards [eventually_gt_atTop (4 * r j₀), eventually_gt_atTop (0 : ℝ)]
    with R hlate hR l hl hk
  have hj : j₀ ≤ l.1 := by
    by_contra! h
    have hr : r l.1 ≤ r j₀ := pow_le_pow_right₀ (by norm_num) h.le
    linarith only [hl.2.1.1, hlate, hr]
  obtain ⟨hfloor', hs⟩ := hj₀ l.1 hj
  rw [roundedTable_entrance_count A defaults charts copy hfloor ⟨key l, hk⟩ hfloor']
  have hn := hcount ⟨key l, hk⟩ hfloor'
  have hm : 0 ≤ M l := mul_nonneg
    ((mul_nonneg (by norm_num) (by unfold r; positivity)).trans hk.2.1.1)
    (sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num)))
  have hmax : M l ≤ (z + ζ) * R := by
    apply (div_le_iff₀ hR).mp
    have h := (abs_le.mp hl.2.2.2.2.1).2
    dsimp only [z]
    linarith only [h]
  have hb := exhaustionCost_nonneg F
  have hζ₀ : 0 < ζ := hζ
  have hlog : Real.log (A.select ⟨key l, hk⟩ hfloor').val.entrance.orient ≤
      (exhaustionCost F + meshReciprocal (A.stage l.1) / 8) * M l ^ 2 := by
    by_cases he : (A.select ⟨key l, hk⟩ hfloor').val.entrance.orient = 0
    · rw [he, Nat.cast_zero, Real.log_zero]
      have ht' := (meshReciprocal_bounds (A.stage l.1)).1
      positivity
    · exact log_le_of_admitted (Nat.pos_of_ne_zero he) hn
  calc
    _ ≤ _ := hlog
    _ ≤ (exhaustionCost F + ζ) * ((z + ζ) * R) ^ 2 :=
      mul_le_mul (add_le_add_right hs _) (pow_le_pow_left₀ hm hmax 2) (sq_nonneg _) (by positivity)
    _ = R ^ 2 * f ζ := by unfold f; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc.le (sq_nonneg R)

/-- The measured old rank and grid hypotheses of the arrival theorem
now follow from the chosen stage and its occupied-section envelope. -/
theorem arrive_on_admitted_table (Occ : QG.Canonical.BH.Occupation B) (i : Bool)
    (hσ : sigmaRate F ≤ 0.0036)
    (hstage : ∀ᶠ j : ℕ in atTop, (D (A.stage j)).C ≤ r j ^ (1/5 : ℝ))
    (hcount : ∀ (a : Live B) (h : A.floor ≤ a.val.1),
      (A.select a h).val.entrance.orient ≤ admissionSize F (A.stage a.val.1) a.val)
    (hsource : ∀ η > (0 : ℝ), ∀ q > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ h : R ≥ Occ.first,
      ∀ v : Letters.E, ‖v‖ = 1 →
        1 - R ^ (-q) ≤ (B.Y.μ (startTime B R) (actualAt Occ i h (startTime B R) v)).real
          (sourceLabels B i R η)) :
    ∀ ε > (0 : ℝ), ∀ q > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ h : R ≥ Occ.first,
      arrive (T := T₀) Occ i h (R ^ (-q)) ε :=
  arrive_eventually Occ T₀ i (C := 1) zero_le_one hσ
    (by simpa only [one_mul] using eventually_roundedTable_grid A defaults charts copy hfloor hstage)
    (orientation_on_source A defaults charts copy hfloor i hcount) hsource

end Table

end QG.Scalar.Evaporation.TerminalAdmission
