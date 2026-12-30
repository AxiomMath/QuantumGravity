import QG.Scalar.BlackHoles.Evaporation.Observations.SortedTapeOrder
import QG.Scalar.BlackHoles.Evaporation.Observations.PartnerCountRead
import QG.Scalar.BlackHoles.Evaporation.Observations.CoupledPower
import QG.Scalar.BlackHoles.Records.Memory.Flagged
import QG.Scalar.BlackHoles.Evaporation.Observations.Collection

/-! The physical count read covers the accepted padded columns and its
missed mass transfers from the ideal sections to the reached sections. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape
open QG.Canonical QG.Canonical.BH.IdleLaw
open QG.Recognition QG.Scalar.Records

namespace QG.Scalar.Evaporation.SortedCountCoverage

open SortedSectionClock (Section)
open SortedTapeOrder
open private sumProjection from QG.Scalar.BlackHoles.Evaporation.Observations.CoupledPower

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {T : Table B} {P : Tape} {settings : Finset (Live B)}
  {lastOld : Fin P.n} {release : Live B → ℕ → Fin P.n}

abbrev CountFamily (T : Table B) := ∀ s, Counts (T := T) (s := s) (T.atKey s)

variable (L : PaddedSort.Layout T R P settings lastOld release) (counts : CountFamily T)

/-- Each accepted decoded history appears with the same ordinary word in
every slot. The crossing itself follows from the level recursion. -/
def Enumerates : Prop :=
  ∀ s ∈ settings, ∀ a, L.accepts s a →
    ∃ l : Fin (counts s).n, ∀ k < (T.atKey s).noSlots,
      ((counts s).result l).emitted k = (L.symbol s a k).1

/-- The sum of the physical, orthogonal count effects. -/
def countSum (s : Live B) : Op x.H := ∑ l, (counts s).take l

theorem countSum_projection (s : Live B) : IsStarProjection (countSum counts s) :=
  sumProjection (counts s).take (counts s).measure.1 (counts s).measure.2 Finset.univ

private theorem history_vector_eq {s : Live B} {u v : ℕ → IdleLaw.Word}
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u)
    (hv : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots v)
    (he : ∀ k < (T.atKey s).noSlots, u k = v k) {b : ℕ}
    (hb : b < (T.atKey s).noSlots) (j : (T.atKey s).partnerFrame.Index) :
    (T.atKey s).history.vector (T.atKey s).noSlots u b j =
      (T.atKey s).history.vector (T.atKey s).noSlots v b j := by
  let M := T.atKey s
  have htotal : Total (fun a : QG.Boson.ValidAmp => x.F.expVec a) := by
    rw [totalSpan, QG.Boson.coherent_range]
    exact x.F.total
  apply eqByTotal htotal
  intro a
  rw [M.history.product _ u hu b hb j a a.property,
    M.history.product _ v hv b hb j a a.property,
    M.history.ordinaryExpansion _ u hu a a.property,
    M.history.ordinaryExpansion _ v hv a a.property]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [he k (Finset.mem_range.mp hk)]

private theorem count_take_emitted {s : Live B} {a : P.String} (ha : L.accepts s a)
    {l : Fin (counts s).n}
    (he : ∀ k < (T.atKey s).noSlots, ((counts s).result l).emitted k = (L.symbol s a k).1) :
    (counts s).take l (L.emitted s a) = L.emitted s a := by
  let M := T.atKey s
  let u := (counts s).result l
  obtain ⟨hu, b, hb, hcross, hproject⟩ := (counts s).packet l
  obtain ⟨_, _, _, hsep, _, m, hm0, _, hm⟩ := ha
  have hlevels : ∀ k ≤ M.noSlots, u.m k = m k := by
    intro k
    induction k with
    | zero => exact fun _ => u.initial.trans hm0.symm
    | succ k ih =>
      intro hk
      have hk' : k < M.noSlots := hk
      have h₁ := u.down k
      rw [he k hk', ih hk'.le] at h₁
      have h₂ := (hm k hk').2.1
      exact Nat.add_right_cancel (h₁.trans h₂.symm)
  obtain ⟨d, _, hUnique⟩ := record_partner_firstCrossing T s u
  unfold PaddedSort.Layout.emitted
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  apply Finset.sum_congr rfl
  intro j _
  split
  next hj =>
    have hs : (L.symbol s a k).2.isSome := by simp [hj]
    have hc : PartnerWalk.crossing s.val (m k) (m (k + 1)) := (hm k hk').2.2.2.mp hs
    have hc' : PartnerWalk.crossing s.val (u.m k) (u.m (k + 1)) := by
      rw [hlevels k hk'.le, hlevels (k + 1) hk']
      exact hc
    have hkb : k = b := (hUnique k ⟨hk', hc'⟩).trans (hUnique b ⟨hb, hcross⟩).symm
    subst k
    rw [← history_vector_eq hu hsep he hb j]
    exact M.history.countIncludes hproject j
  next => exact map_zero _

/-- The finite physical count sum fixes the actual sum in
`PaddedSort.Layout.emitted` for every accepted string. -/
theorem countSum_emitted (hcount : Enumerates L counts) {s : Live B} (hs : s ∈ settings)
    {a : P.String} (ha : L.accepts s a) :
    countSum counts s (L.emitted s a) = L.emitted s a := by
  obtain ⟨l, hl⟩ := hcount s hs a ha
  have hfix := count_take_emitted L counts ha hl
  rw [countSum, sum_apply, Finset.sum_eq_single l]
  · exact hfix
  · intro k _ hkl
    rw [← hfix]
    exact DFunLike.congr_fun ((counts s).measure.2 hkl) (L.emitted s a)
  · exact fun hl' => (hl' (Finset.mem_univ l)).elim

/-- The original right-leg count sum fixes the literal old/new pair at
each terminal point, including the zero columns at other settings. -/
theorem countSum_vector (hcount : Enumerates L counts) {s : Live B} (hs : s ∈ settings)
    (a : P.String) (p : Four × Mat3 × PartnerFrame.Signs) :
    (T.atKey s).join.joint.right.pull (countSum counts s) (L.vector s a p) = L.vector s a p := by
  unfold PaddedSort.Layout.vector
  split
  next ha => rw [(T.atKey s).join.joint.second, countSum_emitted L counts hcount hs ha]
  next => exact map_zero _

/-- Pointwise rejected-count operator on the full old/new terminal fibre. -/
def rejectOp (s : Live B) : Op (T.atKey s).join.total :=
  1 - (T.atKey s).join.joint.right.pull (countSum counts s)

theorem rejectOp_projection (s : Live B) : IsStarProjection (rejectOp counts s) :=
  (split_left_projection (swapLegs (T.atKey s).join.joint) (countSum_projection counts s)).one_sub

/-- Reject each terminal value by the complement of the original right-leg count sum. -/
def rejectSection (s : Live B) : Section T s →L[ℂ] Section T s :=
  (rejectOp counts s).compLpL 2 (terminalMeasure (T.atKey s).frame.μ)

theorem rejectSection_accepted (hcount : Enumerates L counts)
    (G : SectionGram L) (fail : Hilbert) {s : Live B} (hs : s ∈ settings)
    (v : (Register (Accepted L)).E) :
    rejectSection counts s (SortedSectionClock.view T settings fail s (acceptedIso L G fail v)) =
      0 := by
  let V := (SortedSectionClock.view T settings fail s).comp
    (acceptedIso L G fail).toContinuousLinearMap
  have h : (rejectSection counts s).comp V = 0 := by
    apply onTotal (ket_total (Accepted L))
    intro a
    change rejectSection counts s
      (SortedSectionClock.view T settings fail s (acceptedIso L G fail (ket a))) = 0
    rw [acceptedIso_ket]
    let z := SortedSectionClock.view T settings fail s (column L G fail a)
    apply Lp.ext
    filter_upwards [(rejectOp counts s).coeFn_compLpL z,
      view_column L G fail hs a,
      Lp.coeFn_zero (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ)] with p hp hv hz
    change (rejectSection counts s z) p = (0 : Section T s) p
    change (rejectSection counts s z) p = _ at hp
    rw [hp, hz]
    change rejectOp counts s (SortedSectionClock.view T settings fail s (column L G fail a) p) = 0
    rw [hv]
    simp only [rejectOp, sub_apply, one_apply_eq_self, countSum_vector L counts hcount hs, sub_self]
  exact DFunLike.congr_fun h v

section Reached

variable {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {D : Placement Y T} {C : Chart D} {N : Link D C}
  {Z : Sorted N A i h} {G : QG.ScalarModel.BH.IdleLaw.Smoother}

private theorem view_branch (Z : Sorted N A i h) (s : Live B) (v : Letters.E) :
    Z.view s (Z.branch s v) = Z.view s (Z.state v) := by
  have hh : Z.seen s (Z.state v - Z.seen s (Z.state v)) = 0 := by
    have hi : Z.seen s (Z.seen s (Z.state v)) = Z.seen s (Z.state v) :=
      DFunLike.congr_fun (Z.setting.1 s).2 (Z.state v)
    rw [map_sub, hi, sub_self]
  have hz : Z.view s (Z.state v - Z.seen s (Z.state v)) = 0 := by
    apply norm_eq_zero.mp
    rw [← Z.norm, hh, norm_zero]
  exact (sub_eq_zero.mp (by simpa only [map_sub, Sorted.branch] using hz)).symm

private theorem view_inner_re (Z : Sorted N A i h) (s : Live B) {u v : Z.K.E}
    (hu : Z.seen s u = u) (hv : Z.seen s v = v) :
    (⟪u, v⟫_ℂ).re = (⟪Z.view s u, Z.view s v⟫_ℂ).re := by
  change RCLike.re ⟪u, v⟫_ℂ = RCLike.re ⟪Z.view s u, Z.view s v⟫_ℂ
  rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
    re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four, ← map_add, ← map_sub,
    ← Z.norm, ← Z.norm, map_add, map_sub, hu, hv]

/-- The reached count deficit at a setting is exactly the squared
norm of its rejected terminal section. -/
theorem count_deficit_eq (photo : Photo G Z) (s : Live B) (v : Letters.E) :
    Z.weight s v - ∑ l, freqWeight photo v s l =
      ‖rejectSection photo.counts s (Z.view s (Z.state v))‖ ^ 2 := by
  let u := Z.branch s v
  let Q := countSum photo.counts s
  let U := (Z.leg s true).pull (1 - Q)
  let z := Z.view s u
  have hu : Z.seen s u = u := DFunLike.congr_fun (Z.setting.1 s).2 (Z.state v)
  have hU : Z.seen s (U u) = U u := by
    calc
      Z.seen s (U u) = U (Z.seen s u) := DFunLike.congr_fun (Z.onLeg s true (1 - Q)).1.eq u
      _ = U u := by rw [hu]
  have hview : Z.view s (U u) = rejectSection photo.counts s z := by
    apply Lp.ext
    filter_upwards [(Z.onLeg s true (1 - Q)).2 u,
      (rejectOp photo.counts s).coeFn_compLpL z] with t ht ht'
    change (rejectSection photo.counts s z) t = _ at ht'
    change (Z.view s (U u)) t = (rejectSection photo.counts s z) t
    rw [ht']
    change (Z.view s (U u)) t =
      (1 - (T.atKey s).join.joint.right.pull Q) (z t)
    change (Z.view s (U u)) t =
      (T.atKey s).join.joint.right.pull (1 - Q) (z t) at ht
    rwa [map_sub, (T.atKey s).join.joint.right.total] at ht
  have hinner : ⟪z, rejectSection photo.counts s z⟫_ℂ =
      ⟪rejectSection photo.counts s z, rejectSection photo.counts s z⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(rejectOp photo.counts s).coeFn_compLpL z] with t ht
    change (rejectSection photo.counts s z) t = _ at ht
    rw [ht]
    let E := rejectOp photo.counts s
    have hE := rejectOp_projection photo.counts s
    have hIdem : E (E (z t)) = E (z t) :=
      DFunLike.congr_fun hE.isIdempotentElem.eq (z t)
    have he := (hE.isSelfAdjoint.isSymmetric (z t) (E (z t))).symm
    change ⟪z t, E (E (z t))⟫_ℂ = ⟪E (z t), E (z t)⟫_ℂ at he
    rwa [hIdem] at he
  calc
    _ = (ev u U).re := by
      simp only [Q, U, u, Sorted.weight, freqWeight, Sorted.mean, ev, countSum,
        map_sub, map_sum, (Z.leg s true).total, sub_apply, one_apply_eq_self,
        inner_sub_right, inner_self_eq_norm_sq_to_K, Complex.sub_re,
        RCLike.ofReal_eq_complex_ofReal, sum_apply, inner_sum, Complex.re_sum,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = (⟪z, rejectSection photo.counts s z⟫_ℂ).re := by
      change (⟪u, U u⟫_ℂ).re = _
      rw [view_inner_re Z s hu hU, hview]
    _ = ‖rejectSection photo.counts s (Z.view s (Z.state v))‖ ^ 2 := by
      rw [hinner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [show z = Z.view s (Z.state v) from view_branch Z s v]

/-- The local difference of sections bounds the missed count mass as
soon as the ideal section is covered by the physical counts. -/
theorem count_deficit_le (photo : Photo G Z) (s : Live B) (v : Letters.E)
    (ideal : Section T s) (hideal : rejectSection photo.counts s ideal = 0) :
    Z.weight s v - ∑ l, freqWeight photo v s l ≤ ‖Z.view s (Z.state v) - ideal‖ ^ 2 := by
  rw [count_deficit_eq]
  let z := Z.view s (Z.state v)
  have he : rejectSection photo.counts s z = rejectSection photo.counts s (z - ideal) := by
    rw [map_sub, hideal, sub_zero]
  rw [he]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    ‖rejectSection photo.counts s (z - ideal)‖ ≤ ‖rejectOp photo.counts s‖ * ‖z - ideal‖ :=
      (rejectOp photo.counts s).norm_compLp_le (z - ideal)
    _ ≤ ‖z - ideal‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (rejectOp_projection photo.counts s).norm_le

/-- A uniform squared section budget on unit logical inputs bounds the
entire count mass lost within retained settings. -/
theorem retained_count_deficit_le (photo : Photo G Z)
    (layout : PaddedSort.Layout T R Z.tape Z.settings Z.lastOld Z.release)
    (hcount : Enumerates layout photo.counts) (gram : SectionGram layout) (fail : Hilbert)
    (idealInput : Letters.E → (Register (Accepted layout)).E) (δ : ℝ)
    (budget : ∀ v : Letters.E, ‖v‖ = 1 →
      (∑ s ∈ Z.settings, ‖Z.view s (Z.state v) - SortedSectionClock.view T Z.settings fail s
        (acceptedIso layout gram fail (idealInput v))‖ ^ 2) ≤ δ ^ 2)
    (v : Letters.E) (hv : ‖v‖ = 1) :
    (∑ s ∈ Z.settings, (Z.weight s v - ∑ l, freqWeight photo v s l)) ≤ δ ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun s hs => ?_) (budget v hv)
  exact count_deficit_le photo s v _
    (rejectSection_accepted layout photo.counts hcount gram fail hs (idealInput v))

/-- Adding the separate missed-setting budget controls the total
missing probability of the canonical count signal. -/
theorem total_count_deficit_le (photo : Photo G Z) (δ β : ℝ)
    (hcount : ∀ v : Letters.E, ‖v‖ = 1 →
      (∑ s ∈ Z.settings, (Z.weight s v - ∑ l, freqWeight photo v s l)) ≤ δ ^ 2)
    (hsetting : ∀ v : Letters.E, ‖v‖ = 1 →
      ‖(1 - ∑ s ∈ Z.settings, Z.seen s) (Z.state v)‖ ^ 2 ≤ β)
    (v : Letters.E) (hv : ‖v‖ = 1) :
    1 - signal photo v (fun _ _ => 1) ≤ δ ^ 2 + β := by
  have he := collection_setting_complement Z v hv
  have hc := hcount v hv
  rw [Finset.sum_sub_distrib] at hc
  simp only [signal, mul_one]
  linarith [hsetting v hv]

end Reached

end QG.Scalar.Evaporation.SortedCountCoverage
