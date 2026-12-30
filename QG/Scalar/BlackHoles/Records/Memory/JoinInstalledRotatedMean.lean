import QG.Scalar.BlackHoles.Records.Memory.JoinOldTrainMean

/-! Transfer of the rotated join price with a separate count-excess payment. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Labels (V : Run Q r) := ↥(centralFinalCutLabels V (joinOnlyPart Q))
private abbrev Modes := ↥(joinOnlyPart Q)
private abbrev Flags (V : Run Q r) := ↥(joinCountOverflowLabels V)

set_option linter.style.haveILetI false in
set_option maxHeartbeats 2000000 in
private theorem joinSpectralBasis_flag (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (a : Labels V) (ha : V.oldReceipt.cap < cutNumber (joinOnlyPart Q) a.val) :
    joinSpectralBasis V U a = ket a := by
  letI : DecidableEq (Modes (Q := Q)) := Classical.decEq _
  let L := registerNumberRelabel (joinNumberEquiv V)
  let D := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℂ) 2
    (fun _ : CappedNumberString (Modes (Q := Q)) V.oldReceipt.cap ⊕ Flags V => ℂ)
  let W := cappedNumberUnitary V.oldReceipt.cap U
  let E := W.withLpProdCongr 2 (LinearIsometryEquiv.refl ℂ (Register (Flags V)).E)
  let φ : Flags V := ⟨a.val, Finset.mem_filter.mpr ⟨a.property, ha⟩⟩
  have hL : L (ket a) = ket (Sum.inr φ) := by
    rw [show L (ket a) = ket (joinNumberEquiv V a) from registerNumberRelabel_ket _ _]
    simp only [joinNumberEquiv, Equiv.coe_fn_mk, dite_eq_right (not_le_of_gt ha)]
    exact congrArg (fun flag : Flags V => ket (Sum.inr flag : CappedNumberString (Modes (Q := Q))
      V.oldReceipt.cap ⊕ Flags V)) (Subtype.ext rfl)
  rw [joinSpectralBasis, OrthonormalBasis.map_apply]
  change L.symm (D.symm (E (D (L (ket a))))) = ket a
  apply L.injective
  rw [L.apply_symm_apply]
  apply D.injective
  rw [D.apply_symm_apply, hL]
  have hd : (D (ket (Sum.inr φ))).ofLp.1 = 0 := by
    apply PiLp.ext
    intro j
    change (ket (Sum.inr φ)).ofLp (Sum.inl j) = 0
    simp [ket, EuclideanSpace.basisFun_apply]
  apply WithLp.ofLp_injective 2
  change (W (D (ket (Sum.inr φ))).ofLp.1, (D (ket (Sum.inr φ))).ofLp.2) =
    ((D (ket (Sum.inr φ))).ofLp.1, (D (ket (Sum.inr φ))).ofLp.2)
  rw [hd, map_zero]

private def overflowCost (V : Run Q r) (q : ℝ) (a : Labels V) : ℝ :=
  if V.oldReceipt.cap < cutNumber (joinOnlyPart Q) a.val then q else 0

private theorem joinGibbsPrice_split (V : Run Q r) {ι κ : Type} [Fintype ι]
    (axes : ι ⊕ κ ≃ Modes (Q := Q)) (price : ι → ℝ) (q : ℝ) (a : Labels V) :
    joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => q) a =
      joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => 0) a + overflowCost V q a := by
  by_cases ha : V.oldReceipt.cap < cutNumber (joinOnlyPart Q) a.val
  · rw [joinGibbsDigitChart_price_gt_cap V axes price _ a ha,
      joinGibbsDigitChart_price_gt_cap V axes price _ a ha, overflowCost, ite_eq_left ha, zero_add]
  · simp only [joinGibbsPrice, joinGibbsDigitChart, Function.Embedding.coeFn_mk,
      dite_eq_left (le_of_not_gt ha), Sum.elim_inl, overflowCost, ite_eq_right ha, add_zero]

private theorem joinGibbsMountedPrice_add (V : Run Q r)
    (basis : OrthonormalBasis (Labels V) ℂ (Register (Labels V)).E)
    (p q : Labels V → ℝ) :
    joinGibbsMountedPrice V basis (fun a => p a + q a) =
      joinGibbsMountedPrice V basis p + joinGibbsMountedPrice V basis q := by
  let I := occupiedIso V.occupiedRead.coords (centralFinalCutLabels V (joinOnlyPart Q))
  change sandwich I.toContinuousLinearMap.adjoint
      (∑ a, ((p a + q a : ℝ) : ℂ) • outer (basis a) (basis a)) = _
  simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib, map_add]
  rfl

private theorem mountedOverflowCost_read (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q)))) (q : ℝ) :
    V.read.d.read (joinOnlyPart Q)
        (joinGibbsMountedPrice V (joinSpectralBasis V U) (overflowCost V q)) =
      (q : ℂ) • occupiedEffect V.occupiedRead.coords (joinOnlyPart Q) (joinCountOverflowLabels V) := by
  let S := joinOnlyPart Q
  let L := centralFinalCutLabels V S
  let I := occupiedIso V.occupiedRead.coords L
  let b := EuclideanSpace.basisFun ↥L ℂ
  have hb : joinGibbsMountedPrice V (joinSpectralBasis V U) (overflowCost V q) =
      joinGibbsMountedPrice V b (overflowCost V q) := by
    apply congrArg (sandwich I.toContinuousLinearMap.adjoint)
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : V.oldReceipt.cap < cutNumber S a.val
    · rw [joinSpectralBasis_flag V U a ha]
      rfl
    · have ha' : ¬ V.oldReceipt.cap < cutNumber (joinOnlyPart Q) a.val := ha
      simp only [overflowCost, ite_eq_right ha', Complex.ofReal_zero, zero_smul]
  rw [hb, mountedJoinPrice_eq_singleton_reads]
  have hfilter : ∀ a : CutString S, a ∈ joinCountOverflowLabels V ↔
      a ∈ L ∧ V.oldReceipt.cap < cutNumber S a := fun a => Finset.mem_filter
  apply onTotal (ket_total Q.tape.String)
  intro s
  simp only [sum_apply, smul_apply]
  have hflag := cut_occupiedEffect_ket V.occupiedRead.coords S (joinCountOverflowLabels V) s
  have hsingle (a : ↥L) :
      occupiedEffect V.occupiedRead.coords S {a.val} (ket s) =
        if cut S s = a.val then ket s else 0 := by
    rw [cut_occupiedEffect_ket V.occupiedRead.coords S {a.val} s]
    simp only [Finset.mem_singleton]
  change (∑ a : ↥L, (overflowCost V q a : ℂ) •
    occupiedEffect V.occupiedRead.coords S {a.val} (ket s)) =
      (q : ℂ) • occupiedEffect V.occupiedRead.coords S (joinCountOverflowLabels V) (ket s)
  simp only [hsingle, hflag]
  by_cases hs : cut S s ∈ joinCountOverflowLabels V
  · let a : ↥L := ⟨cut S s, ((hfilter _).mp hs).1⟩
    rw [Finset.sum_eq_single a, ite_eq_left hs]
    · have hcount : V.oldReceipt.cap < cutNumber (joinOnlyPart Q) a.val := ((hfilter _).mp hs).2
      rw [ite_eq_left (show cut S s = a.val from rfl), overflowCost, ite_eq_left hcount]
    · intro j _ hj
      have hn : cut S s ≠ j.val := fun he => hj (Subtype.ext he.symm)
      rw [ite_eq_right hn, smul_zero]
    · simp
  · rw [ite_eq_right hs, smul_zero]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : cut S s = a.val
    · have hn : ¬ V.oldReceipt.cap < cutNumber S a.val :=
        fun he => hs ((hfilter _).mpr ⟨ha.symm ▸ a.property, ha.symm ▸ he⟩)
      have hn' : ¬ V.oldReceipt.cap < cutNumber (joinOnlyPart Q) a.val := hn
      rw [overflowCost, ite_eq_right hn', Complex.ofReal_zero, zero_smul]
    · rw [ite_eq_right ha, smul_zero]

private theorem chargedOverflow_read_le (V : Run Q r) (ν : State Q.tape.H) :
    (ν.read (occupiedEffect V.occupiedRead.coords (joinOnlyPart Q) (joinCountOverflowLabels V))).re ≤
      (ν.read (1 - occupiedEffect V.occupiedRead.coords (joinOnlyPart Q)
        (occupations (joinOnlyPart Q) V.oldReceipt.cap))).re := by
  let S := joinOnlyPart Q
  let X := occupiedEffect V.occupiedRead.coords S (joinCountOverflowLabels V)
  let Y := occupiedEffect V.occupiedRead.coords S (occupations S V.oldReceipt.cap)
  have hX : IsStarProjection X := by
    dsimp only [X]
    rw [occupiedEffect_eq]
    exact split_left_projection (V.read.d.split S) (projector_star _)
  have hY : IsStarProjection Y := by
    dsimp only [Y]
    rw [occupiedEffect_eq]
    exact split_left_projection (V.read.d.split S) (projector_star _)
  have hXY : (1 - Y) * X = X := by
    apply onTotal (ket_total Q.tape.String)
    intro s
    rw [mul_apply_eq_comp, show X (ket s) = _ from cut_occupiedEffect_ket _ _ _ _]
    by_cases hs : cut S s ∈ joinCountOverflowLabels V
    · have hcount := (Finset.mem_filter.mp hs).2
      rw [ite_eq_left hs, show (1 - Y) (ket s) = _ from join_countOverflow_effect_ket V s,
        ite_eq_left hcount]
    · rw [ite_eq_right hs, map_zero]
  have hgap := hX.sub_of_mul_eq_right hY.one_sub hXY
  have hp : 0 ≤ (ν.read ((1 - Y) - X)).re := by
    refine HasSum.nonneg (fun j => ?_) (Complex.hasSum_re (readSum ν ((1 - Y) - X)))
    change 0 ≤ (ev (ν.vec j) ((1 - Y) - X)).re
    rw [projectionEv hgap, Complex.ofReal_re]
    exact sq_nonneg _
  change 0 ≤ ((readFunctional ν) ((1 - Y) - X)).re at hp
  rw [map_sub, Complex.sub_re] at hp
  exact sub_nonneg.mp hp

private theorem mountedRotatedPrice_split (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    {ι κ : Type} [Fintype ι] (axes : ι ⊕ κ ≃ Modes (Q := Q)) (price : ι → ℝ) (q : ℝ) :
    V.read.d.read (joinOnlyPart Q) (joinGibbsMountedPrice V (joinSpectralBasis V U)
      (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => q))) =
    V.read.d.read (joinOnlyPart Q) (joinGibbsMountedPrice V (joinSpectralBasis V U)
      (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => 0))) +
      (q : ℂ) • occupiedEffect V.occupiedRead.coords (joinOnlyPart Q) (joinCountOverflowLabels V) := by
  rw [funext (joinGibbsPrice_split V axes price q),
    joinGibbsMountedPrice_add, map_add, mountedOverflowCost_read]

set_option maxHeartbeats 800000 in
/-- The full rotated Gibbs mean is paid by the physical ordinary form,
the charged comparison at the ordinary price norm, and the old count tail. -/
theorem installedJoin_rotatedGibbs_mean_le (V : Run Q r) (hc : V.charge ε)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    {q : ℝ} (hq : loadTime R + 2 ≤ q) (π : Path Q.timing)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    {ι κ : Type} [Fintype ι] (axes : ι ⊕ κ ≃ Modes (Q := Q)) (price : ι → ℝ)
    {m K tail : ℝ} (hK : 0 < K)
    (hnorm : ‖joinGibbsMountedPrice V (joinSpectralBasis V U)
      (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => 0))‖ ≤ K)
    (hmean : ∀ v, joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes price (fun _ => 0)) v ≤
      m * ‖v‖ ^ 2)
    (htail : (ρ.read (V.inverse.read 0 (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
      (occupations Q.radiation.old V.oldReceipt.cap)))).re ≤ tail) (n : ℕ) :
    let quote := joinCountOverflowQuote n
    let test := joinGibbsMountedPrice V (joinSpectralBasis V U)
      (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => quote))
    (ν.read (V.read.d.read (joinOnlyPart Q) test)).re ≤
      m + K * R ^ (-15/8 + ε) + quote * (tail + R ^ (-15/8 + ε)) := by
  intro quote test
  change (ν.read (V.read.d.read (joinOnlyPart Q) (joinGibbsMountedPrice V
    (joinSpectralBasis V U) (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => quote))))).re ≤ _
  rw [mountedRotatedPrice_split, readAdd, Complex.add_re, readScale, Complex.re_ofReal_mul]
  apply add_le_add
  · apply mountedJoinWeightedMean_le V hc hν _ hK hnorm
    let T := joinGibbsMountedPrice V (joinSpectralBasis V U)
      (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => 0))
    have hbound (v : Letters.E) :
        (⟪v, V.inverse.read 0 (V.read.d.read (joinOnlyPart Q) T) v⟫_ℂ).re ≤
          m * ‖v‖ ^ 2 :=
      (centeredJoin_rotatedGibbs_eq_oldMemory V hq U axes price (fun _ => 0) π v).le.trans (hmean v)
    exact hasSum_le (fun j => hbound (ρ.vec j))
      (Complex.hasSum_re (readSum ρ (V.inverse.read 0 (V.read.d.read (joinOnlyPart Q) T))))
      (by simpa only [mul_one] using ρ.trace_one.mul_left m)
  · have hquote : 0 ≤ quote := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left
      ((chargedOverflow_read_le V ν).trans (installed_join_countOverflow_le_of_old_tail V hc hν htail))
      hquote

end QG.Scalar.Records
