import QG.Canonical.BlackHoles.ClockRun
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockTests
import QG.Scalar.BlackHoles.Records.Memory.Processing

/-! Recovery of the joint terminal column and its padded clock reading. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.BH.IdleLaw

namespace QG.Scalar.Evaporation

/-- The clock resolution at the actual opening frame's probability law. -/
def openingClockBasis {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {s : QG.ScalarModel.BH.IdleLaw.Setting} (P : QG.Canonical.BH.IdleLaw.Opening B s) :
    @TerminalCarrier P.frame.μ P.frame.uniform.1 :=
  clockBasis P.frame.μ P.frame.uniform.1

/-- Change the first terminal coordinate between elapsed time and the age
coordinate of `idealExit`, retaining centre, frame and signs. -/
def receiptOffset (t : ℝ) (p : ReceiptPoint) : ReceiptPoint :=
  (OldSpectrum.offset t p.1, p.2)

theorem receiptOffset_preserves (μ : Measure Mat3) [SFinite μ] (t : ℝ) :
    MeasurePreserving (receiptOffset t) (terminalMeasure μ) (terminalMeasure μ) :=
  (OldSpectrum.offset_preserves t).prod (MeasurePreserving.id _)

theorem receiptOffset_twice (t : ℝ) (p : ReceiptPoint) :
    receiptOffset t (receiptOffset t p) = p := by
  simp [receiptOffset, OldSpectrum.offset]

/-- The age reparametrization is isometric on the entire joint section. -/
def receiptPullback (H : Hilbert) (μ : Measure Mat3) [SFinite μ] (t : ℝ) :
    Lp H.E 2 (terminalMeasure μ) →ₗᵢ[ℂ] Lp H.E 2 (terminalMeasure μ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (receiptOffset t) (receiptOffset_preserves μ t)

theorem receiptPullback_ae {H : Hilbert} {μ : Measure Mat3} [SFinite μ] (t : ℝ)
    (v : Lp H.E 2 (terminalMeasure μ)) :
    receiptPullback H μ t v =ᵐ[terminalMeasure μ] fun p => v (receiptOffset t p) :=
  Lp.coeFn_compMeasurePreserving v (receiptOffset_preserves μ t)

theorem receiptPullback_twice {H : Hilbert} {μ : Measure Mat3} [SFinite μ] (t : ℝ)
    (v : Lp H.E 2 (terminalMeasure μ)) :
    receiptPullback H μ t (receiptPullback H μ t v) = v := by
  apply Lp.ext
  refine (receiptPullback_ae t (receiptPullback H μ t v)).trans
    (((receiptOffset_preserves μ t).quasiMeasurePreserving.ae_eq_comp
      (receiptPullback_ae t v)).trans ?_)
  exact Eventually.of_forall fun p => congrArg (fun q => v q) (receiptOffset_twice t p)

private theorem squared_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H : Hilbert} {f : α → H.E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ q, ENNReal.ofReal (‖f q‖ ^ 2) ∂μ := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf)

private theorem orthogonal_sum_sq {ι : Type*} {H : Hilbert} (S : Finset ι)
    (P : ι → Op H) (hSelf : ∀ i, (P i).adjoint = P i)
    (hApart : Pairwise fun i j => P i * P j = 0) (u : ι → H.E) :
    ‖∑ i ∈ S, P i (u i)‖ ^ 2 = ∑ i ∈ S, ‖P i (u i)‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum]
  change (∑ i ∈ S, ∑ j ∈ S, ⟪P j (u j), P i (u i)⟫_ℂ).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  · intro j _ hji
    have hz : P j (P i (u i)) = 0 := DFunLike.congr_fun (hApart hji) (u i)
    rw [← (P j).adjoint_inner_right, hSelf, hz, inner_zero_right]
  · exact fun h => (h hi).elim

private theorem l2Error_projected_sum {α : Type} {ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {H : Hilbert} (S : Finset ι) (P : ι → Op H)
    (hProj : ∀ i, IsStarProjection (P i)) (hApart : Pairwise fun i j => P i * P j = 0)
    (hSum : ∀ v, (∑ i ∈ S, P i v) = v) (u : ι → α → H.E) (v : α → H.E)
    (hv : MemLp v 2 μ) (hu : ∀ i ∈ S, MemLp (u i) 2 μ) :
    QG.Canonical.BH.OldSource.l2Error (H := H) μ (fun q : α => ∑ i ∈ S, P i (u i q)) v ^ 2 ≤
      ∑ i ∈ S, QG.Canonical.BH.OldSource.l2Error (H := H) μ (u i) (fun q : α => P i (v q)) ^ 2 := by
  have hRead (i : ι) : MemLp (fun q => P i (v q)) 2 μ := hv.continuousLinearMap_comp _
  let err := fun i q => u i q - P i (v q)
  have hErr (i : ι) (hi : i ∈ S) : MemLp (err i) 2 μ := (hu i hi).sub (hRead i)
  have hActual : MemLp (fun q => ∑ i ∈ S, P i (u i q)) 2 μ := by
    simpa only [Finset.sum_apply] using memLp_finsetSum S fun i hi =>
      (hu i hi).continuousLinearMap_comp (P i)
  have hBoth (q : α) : (∑ i ∈ S, P i (u i q)) - v q = ∑ i ∈ S, P i (err i q) := by
    simp only [err, map_sub, Finset.sum_sub_distrib]
    congr 1
    calc
      v q = ∑ i ∈ S, P i (v q) := (hSum (v q)).symm
      _ = _ := Finset.sum_congr rfl fun i _ =>
        (DFunLike.congr_fun (hProj i).isIdempotentElem.eq (v q)).symm
  rw [QG.Canonical.BH.OldSource.l2Error, ite_eq_left ⟨hv, hActual⟩,
    squared_eLpNorm (hActual.sub hv).aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ q, ∑ i ∈ S, ENNReal.ofReal (‖err i q‖ ^ 2) ∂μ := by
      apply lintegral_mono
      intro q
      change ENNReal.ofReal (‖(∑ i ∈ S, P i (u i q)) - v q‖ ^ 2) ≤ _
      rw [hBoth, orthogonal_sum_sq S P (fun i => (hProj i).isSelfAdjoint.adjoint_eq) hApart,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
      apply Finset.sum_le_sum
      intro i _
      apply ENNReal.ofReal_le_ofReal
      have hNorm : ‖P i (err i q)‖ ≤ ‖err i q‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (by
            simpa only [one_mul] using
              (mul_le_mul_of_nonneg_right (IsStarProjection.norm_le _ (hProj i))
                (norm_nonneg (err i q))))
      exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ = _ := by
      rw [lintegral_finsetSum' S (fun i hi =>
        ((hErr i hi).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [QG.Canonical.BH.OldSource.l2Error, ite_eq_left ⟨hRead i, hu i hi⟩]
      exact (squared_eLpNorm (hErr i hi).aestronglyMeasurable).symm

section Selected

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {b : Radius} {p : QG.ScalarModel.BH.Body.Calibration b} {Y : QG.ScalarModel.BH.Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : R ≥ A.first}

/-- Add the collection and order errors on the full physical array before
passing to any cut. The equality identifying the recorded channel is `Sorted.pass`. -/
theorem delivered_of_collection_and_order (Z : Sorted N A i h) (sorted : Iso Letters Z.tape.H)
    {ε δ : ℝ}
    (hCollect : ErrorLE
      (isometry (actualAt A i h Z.col) ∘ Z.collect.pull ∘ Z.split.right.pull)
      (isometry Z.state) ε)
    (hOrder : ErrorLE (isometry Z.state ∘ Z.order.pull) (isometry sorted) δ) :
    ErrorLE Z.Y.record.pull (isometry sorted) (ε + δ) := by
  obtain ⟨V, W, hMap, hBound⟩ := QG.Scalar.Records.ErrorLE_triangle
    (QG.Scalar.Records.ErrorLE_post Z.order hCollect) hOrder
  exact ⟨V, W, fun U => ⟨(Z.pass U).trans (hMap U).1, (hMap U).2⟩, hBound⟩

/-- Once a comparison has been made on the full delivered array, restrict that
same comparison to every tape prefix. In particular this applies to the prefix
ending at the last old cell. -/
theorem delivered_prefixes (Z : Sorted N A i h) (sorted : Iso Letters Z.tape.H)
    {δ : ℝ} (hDelivered : ErrorLE Z.Y.record.pull (isometry sorted) δ) :
    ∀ y : ℝ, ErrorLE (Z.Y.record.pull ∘ Z.Y.d.past y) (isometry sorted ∘ Z.Y.d.past y) δ := by
  intro y
  exact QG.Scalar.Records.ErrorLE_post (Z.Y.d.split (Z.tape.through y)).left hDelivered

/-- The layout's cut through the last old cell contains exactly the early cells
and the clock cell. All actual release cells are after that cut. -/
theorem through_lastOld (Z : Sorted N A i h)
    (_layout : QG.Canonical.PaddedSort.Layout T R Z.tape Z.settings Z.lastOld Z.release)
    (j : Fin Z.tape.n) :
    j ∈ Z.tape.through (Z.tape.time Z.lastOld) ↔ j ≤ Z.lastOld := by
  simp only [Tape.through, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hj => le_of_not_gt fun hlt => (not_le_of_gt (_layout.later j hlt)) hj,
    fun hj => Z.tape.ordered hj⟩

private theorem right_pull_mul {H K W : Hilbert} (J : Split H K W) (U V : Op K) :
    J.right.pull (U * V) = J.right.pull U * J.right.pull V := by
  apply QG.Recognition.onTotal (QG.Witness.pairTotal J)
  rintro ⟨x, y⟩
  simp only [J.second, mul_apply_eq_comp]

private theorem erasedDate_setting (Z : Sorted N A i h) (s : Live B)
    (v : Z.K.E) (u : x.H.E)
    (hFin : (∑' a : Option ℕ, let P := T.atKey s
      QG.Canonical.BH.OldSource.l2Error (terminalMeasure P.frame.μ) (rewindDate N s Z.col a u)
        (fun q => P.join.joint.right.pull ((N.source s).E.Z a) (Z.view s v q)) ^ 2) ≠ ∞) :
    QG.Canonical.BH.OldSource.l2Error (terminalMeasure (T.atKey s).frame.μ)
      (eraseDate Z s u) (Z.view s v) ^ 2 ≤
    ∑' a : Option ℕ, let P := T.atKey s
      QG.Canonical.BH.OldSource.l2Error (terminalMeasure P.frame.μ) (rewindDate N s Z.col a u)
        (fun q => P.join.joint.right.pull ((N.source s).E.Z a) (Z.view s v q)) ^ 2 := by
  let P := T.atKey s
  let eta := terminalMeasure P.frame.μ
  let X := (N.source s).E
  let Q a := P.join.joint.right.pull (X.Z a)
  let S : Finset (Option ℕ) := insert none
    ((Finset.range (⌈(r s.val.1) ^ 3⌉₊ + 1)).map ⟨some, fun _ _ hab => Option.some.inj hab⟩)
  let err (a : Option ℕ) := QG.Canonical.BH.OldSource.l2Error eta
    (rewindDate N s Z.col a u) (fun q => Q a (Z.view s v q)) ^ 2
  have hXzero (a) (ha : a ∉ S) : X.Z a = 0 := by
    cases a with
    | none => exact (ha (by simp [S])).elim
    | some k =>
      apply X.dates k
      have hk : ⌈(r s.val.1) ^ 3⌉₊ + 1 ≤ k := le_of_not_gt fun hk =>
        ha (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast (Nat.lt_of_succ_le hk))
  have hQzero (a) (ha : a ∉ S) : Q a = 0 := by simp [Q, hXzero a ha]
  have hProj (a) : IsStarProjection (Q a) := by
    obtain ⟨hself, hidem⟩ := X.resolve.1 a
    exact ⟨by dsimp only [Q, IsIdempotentElem]; rw [← right_pull_mul, hidem],
      ContinuousLinearMap.isSelfAdjoint_iff'.mpr (by
        change (P.join.joint.right.pull (X.Z a)).adjoint = _
        rw [← QG.Witness.pullAdjoint, hself.adjoint_eq])⟩
  have hApart : Pairwise fun a b => Q a * Q b = 0 := by
    intro a b hab
    simp only [Q, ← right_pull_mul, X.resolve.2.1 hab, map_zero]
  have hXsum : ∑ a ∈ S, X.Z a = 1 := by
    ext y
    change (∑ a ∈ S, X.Z a) y = y
    rw [sum_apply]
    exact (tsum_eq_sum (fun a ha => by simp [hXzero a ha])).symm.trans (X.resolve.2.2 y).tsum_eq
  have hQsum (z : P.join.total.E) : ∑ a ∈ S, Q a z = z := by
    rw [← sum_apply]
    change (∑ a ∈ S, P.join.joint.right.pull (X.Z a)) z = z
    rw [← map_sum, hXsum, P.join.joint.right.total]
    rfl
  have hU (a : Option ℕ) : MemLp (rewindDate N s Z.col a u) 2 eta := by
    by_contra hNot
    have hErr : err a = ∞ := by
      simp [err, QG.Canonical.BH.OldSource.l2Error, hNot]
    exact hFin (top_unique (hErr ▸ ENNReal.le_tsum a))
  have hErase (q : ReceiptPoint) : eraseDate Z s u q = ∑ a ∈ S, Q a (rewindDate N s Z.col a u q) := by
    change (∑' a : Option ℕ, Q a (rewindDate N s Z.col a u q)) = _
    exact tsum_eq_sum (fun a ha => by simp [hQzero a ha])
  have hBound := l2Error_projected_sum S Q hProj hApart hQsum
    (fun a => rewindDate N s Z.col a u) (Z.view s v) (Lp.memLp _) (fun a _ => hU a)
  rw [show eraseDate Z s u = _ from funext hErase]
  exact hBound.trans (ENNReal.sum_le_tsum S)

/-- Recombining the last-date projections is contractive in the summed squared
error. All dates, including `none`, contribute to the joint error. -/
theorem erasedDates_of_terminalInverse (E : Balance N R) (Z : Sorted N A i h) {δ : ℝ}
    (hInv : terminalInverse E Z δ) : erasedDates E Z δ := by
  intro v hv
  let u := ordinary x (actualAt A i h Z.col v)
  let rewind (s : Live B) (a : Option ℕ) :=
    let P := T.atKey s
    QG.Canonical.BH.OldSource.l2Error (terminalMeasure P.frame.μ)
      (rewindDate N s Z.col a (E.keep s u))
      (fun q => P.join.joint.right.pull ((N.source s).E.Z a) (Z.view s (Z.state v) q)) ^ 2
  let readErr (s : Live B) (a : Option ℕ) :=
    let P := T.atKey s
    QG.Canonical.BH.OldSource.l2Error (terminalMeasure P.frame.μ)
      (fun q => P.join.joint.right.pull ((N.source s).E.Z a) (Z.view s (Z.state v) q))
      (fun _ => 0) ^ 2
  have hTot : (∑ s ∈ Z.settings, ((∑' a, rewind s a) + readErr s none +
        (∑' a : ℕ, if (T.atKey s).noSlots ≤ a then readErr s (some a) else 0))) ≤
      ENNReal.ofReal (δ ^ 2) := hInv.2 v hv
  have hSum : (∑ s ∈ Z.settings, ∑' a, rewind s a) ≤ ENNReal.ofReal (δ ^ 2) :=
    (Finset.sum_le_sum fun _ _ => (le_self_add : _ ≤ _ + _).trans le_self_add).trans hTot
  refine le_trans (Finset.sum_le_sum ?_) hSum
  intro s hs
  exact erasedDate_setting Z s (Z.state v) (E.keep s u)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
      (Finset.single_le_sum (f := fun s => ∑' a, rewind s a) (fun _ _ => bot_le) hs).trans hSum)

variable (E : Balance N R) (s : Live B) (m : ℕ)

/-- Extend the two coordinate isometries of the selected atom by zero on its
orthogonal complement. This leaves commutation with the charge operators as an
input on the actual atom. -/
def appliedInverseOfAtomIsometries
    (freq : LinearMap.range (E.atom s m).toLinearMap →ₗᵢ[ℂ]
      Lp x.H.E 2 (QG.Canonical.BH.OldSource.readMeasure (T.atKey s).frame.μ
        (T.atKey s).partnerFrame.n))
    (pos : LinearMap.range (E.atom s m).toLinearMap →ₗᵢ[ℂ]
      Lp (T.atKey s).join.total.E 2 (QG.Canonical.BH.OldSource.readMeasure (T.atKey s).frame.μ
        (T.atKey s).partnerFrame.n))
    (closed : ∀ U ∈ [E.η, E.waves, E.grid], Commute U (E.atom s m)) :
    AppliedInverse E s m where
  frequency := ⟨freq.toContinuousLinearMap.comp
    ((E.atom s m).codRestrict _ fun v => ⟨v, rfl⟩), fun _ => freq.norm_map _⟩
  position := ⟨pos.toContinuousLinearMap.comp
    ((E.atom s m).codRestrict _ fun v => ⟨v, rfl⟩), fun _ => pos.norm_map _⟩
  closed := closed

/-- An atom rejected by the canonical price window has both coordinate maps
zero, and its zero projection commutes with the charge operators. -/
def rejectedAppliedInverse (hm : ¬priceWindow R s (T.atKey s) m) : AppliedInverse E s m where
  frequency := ⟨0, by intro v; simp [E.rejected s m hm]⟩
  position := ⟨0, by intro v; simp [E.rejected s m hm]⟩
  closed U _ := by rw [E.rejected s m hm]; exact Commute.zero_right U

end Selected

end QG.Scalar.Evaporation
