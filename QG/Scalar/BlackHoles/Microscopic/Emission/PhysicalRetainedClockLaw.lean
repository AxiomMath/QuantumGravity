import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalPeakCoverage
import QG.Scalar.BlackHoles.Microscopic.Clocks.AgeMultipliers
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockSpectral
import QG.Scalar.BlackHoles.Microscopic.Emission.InstalledOrbit

/-! The collection clock slices and their launch-label comparison on one key set. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalCutCenter

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart D} {N : Link D L}

local notation "key" => QG.ScalarModel.BH.IdleLaw.key
local notation "lateInput" => QG.ScalarModel.BH.IdleLaw.lateInput

/-- The clock event specific to a canonical live key leaves all ages. -/
def visitKeyEvent (a : Live B) : Set (IdleLaw.Setting × ℝ) :=
  {a.val} ×ˢ univ

theorem visitKeyEvent_measurable (a : Live B) : MeasurableSet (visitKeyEvent a) :=
  (measurableSet_singleton _).prod MeasurableSet.univ

/-- The selected live keys viewed in the original tag space. -/
def visitKeyTags (K : Finset (Live B)) : Set Tag :=
  key ⁻¹' (↑(K.image Subtype.val) : Set IdleLaw.Setting)

private theorem measurable_visitKey (s : IdleLaw.Setting) : MeasurableSet (key ⁻¹' {s}) := by
  have hm : Measurable (fun l : Tag => (l.1, total l, l.2.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd |>.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  exact hm (measurableSet_singleton _)

/-- The chart diagonal compares the squared norm of the original launch
slice to exactly the measured tag fiber with the same key. -/
theorem visit_launch_slice_eq (L : Chart D) {a : Live B} (ha : B.clock.s.floor ≤ a.val.1)
    (t : ℝ) (u : x.H.E) :
    ‖(D.sigma a.val.1).P (visitKeyEvent a) (L.initial a.val.1 (lateInput f u))‖ ^ 2 =
      (B.Y.μ t u).real (key ⁻¹' {a.val}) := by
  rw [← (D.sigma a.val.1).mass _ _ (visitKeyEvent_measurable a),
    L.diagonal _ ha t u _ (visitKeyEvent_measurable a)]
  congr 1
  ext l
  change (l.1 = a.val.1 ∧ (key l, t - shift l) ∈ (({a.val} : Set IdleLaw.Setting) ×ˢ (univ : Set ℝ))) ↔ key l ∈ ({a.val} : Set IdleLaw.Setting)
  simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_singleton_iff]
  exact ⟨And.right, fun he => ⟨congrArg Prod.fst he, he⟩⟩

/-- Summing the original launch slices gives the measured weight of the
same finite live keys. The floor is a condition on these slices. -/
theorem visit_launch_slice_sum_eq (L : Chart D) (K : Finset (Live B))
    (hfloor : ∀ a ∈ K, B.clock.s.floor ≤ a.val.1) (t : ℝ) (u : x.H.E) :
    (∑ a ∈ K, ‖(D.sigma a.val.1).P (visitKeyEvent a) (L.initial a.val.1 (lateInput f u))‖ ^ 2) =
      (B.Y.μ t u).real (visitKeyTags K) := by
  let : IsFiniteMeasure (B.Y.μ t u) := (B.Y.actualLaw t u).1
  calc
    _ = ∑ a ∈ K, (B.Y.μ t u).real (key ⁻¹' {a.val}) :=
      Finset.sum_congr rfl fun a ha => visit_launch_slice_eq L (hfloor a ha) t u
    _ = ∑ s ∈ K.image Subtype.val, (B.Y.μ t u).real (key ⁻¹' {s}) := by
      rw [Finset.sum_image]
      exact fun a _ b _ hab => Subtype.ext hab
    _ = _ := sum_measureReal_preimage_singleton _ fun s _ => measurable_visitKey s

/-- The opened column is a contraction of the same-key slice of the
positive late column. The clock phase and open multiplier stay on the
original spectral resolution. -/
theorem visit_opened_norm_le (a : Live B) (t : ℝ) (u : Letters.E) :
    ‖QG.Canonical.BH.IdleLaw.opened N Occ i h a t u‖ ≤
      ‖(D.sigma a.val.1).P (visitKeyEvent a)
        (L.positive a.val.1 (QG.Canonical.BH.IdleLaw.late D Occ i h a.val.1 t u))‖ := by
  let j := a.val.1
  let σ := D.sigma j
  let P := σ.P (visitKeyEvent a)
  let X := L.positive j
  let S := σ.bounded (fun q => (Real.sin (QG.Canonical.BH.IdleLaw.activated B T q.1 q.2) : ℂ))
  let w := QG.Canonical.BH.IdleLaw.late D Occ i h j t u
  have hP : IsStarProjection P := by
    refine ⟨?_, σ.symm _ (visitKeyEvent_measurable a)⟩
    change σ.P (visitKeyEvent a) * σ.P (visitKeyEvent a) = σ.P (visitKeyEvent a)
    rw [← σ.inter _ _ (visitKeyEvent_measurable a) (visitKeyEvent_measurable a), inter_self]
  have hXP := (L.halves j).1
  have hXS : Commute X S := clockProjection_boundedCommutes σ ⟨hXP.2, hXP.1⟩
    (L.summand j).2.2 (activated_sine_borel T)
  have hPS : Commute P S := clockProjection_boundedCommutes σ hP
    (fun U hU => by
      change Commute (σ.P (visitKeyEvent a)) (σ.P U)
      rw [Commute, SemiconjBy, ← σ.inter _ _ (visitKeyEvent_measurable a) hU,
        ← σ.inter _ _ hU (visitKeyEvent_measurable a), inter_comm])
    (activated_sine_borel T)
  have hQ : D.Q j w = w := DFunLike.congr_fun (D.late j).2 _
  have hS : ‖S‖ ≤ 1 :=
    boundedNorm σ (activated_sine_borel T) zero_le_one (fun q => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        Real.abs_sin_le_one (QG.Canonical.BH.IdleLaw.activated B T q.1 q.2))
  change ‖P (X (D.sine j w))‖ ≤ ‖P (X w)‖
  rw [(D.angle j).2, mul_apply_eq_comp, hQ]
  change ‖P (X (S w))‖ ≤ ‖P (X w)‖
  have hx : X (S w) = S (X w) := DFunLike.congr_fun hXS.eq w
  have hp : P (S (X w)) = S (P (X w)) := DFunLike.congr_fun hPS.eq (X w)
  rw [hx, hp]
  simpa only [one_mul] using S.le_of_opNorm_le hS (P (X w))

/-- A complement of a high-mass event on the original unit bare launch
pays the launch slices of all excluded same-key tags. Measurability
is required of the finite key event, and the good event can be used
through its given measure bound. -/
theorem visit_launch_excluded_le (L : Chart D) (K : Finset (Live B))
    (hfloor : ∀ a ∈ K, B.clock.s.floor ≤ a.val.1)
    (t : ℝ) {u : x.H.E} (hu : ‖u‖ ≤ 1) {G : Set Tag} {loss : ℝ}
    (hG : 1 - loss ≤ (B.Y.μ t u).real G) (hdis : Disjoint G (visitKeyTags K)) :
    (∑ a ∈ K, ‖(D.sigma a.val.1).P (visitKeyEvent a) (L.initial a.val.1 (lateInput f u))‖ ^ 2) ≤
      loss := by
  let μ := B.Y.μ t u
  let : IsFiniteMeasure μ := (B.Y.actualLaw t u).1
  have hmeas : MeasurableSet (visitKeyTags K) := by
    unfold visitKeyTags
    have he : key ⁻¹' (↑(K.image Subtype.val) : Set IdleLaw.Setting) =
        ⋃ a ∈ K.image Subtype.val, key ⁻¹' {a} := by ext l; simp
    rw [he]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => measurable_visitKey s)
  have hsubset : G ⊆ (visitKeyTags K)ᶜ := Set.disjoint_left.mp hdis
  have hsum := (measureReal_mono (μ := μ) hsubset).trans_eq (measureReal_compl hmeas)
  have huniv := (B.Y.actualLaw t u).2.1.trans
    (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg u) hu 2)
  rw [visit_launch_slice_sum_eq L K hfloor t u]
  linarith only [hG, hsum, huniv]

end QG.Scalar.Microscopic.PhysicalCutCenter
