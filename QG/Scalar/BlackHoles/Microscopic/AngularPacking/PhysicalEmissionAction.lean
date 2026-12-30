import QG.Canonical.BlackHoles.ClockChart
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Strong sum of the original positive polygon placements on their
actual key ranges. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalEmissionAction

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.BH.IdleLaw
open ContinuousLinearMap

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p} {T : Table B}
  (D : Placement M T) (L : Chart D)

section Uniqueness

open QG.ScalarModel.BH.IdleLaw (Shape41)

variable {s : ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
  {G : Feed p P} {K : PolygonRead P}

private theorem same_view_of_places {v y y' : x.H.E} (hy : places G K v y)
    (hy' : places G K v y') (z : ScalarModel.BH.IdleLaw.Slot) : K.view z y = K.view z y' := by
  obtain ⟨S, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense x.H.E
  let : Countable S := hCount.to_subtype
  have hnested : ∀ᵐ g ∂P.frame.μ, ∀ᵐ k : Space3 ∂volume,
      ∀ᵐ ζ : ℝ ∂volume, ∀ᵐ η : Shape41 ∂volume,
        K.view z y (g,k,ζ,η) = K.view z y' (g,k,ζ,η) := by
    filter_upwards [hy.2 z, hy'.2 z] with g hg hg'
    obtain ⟨u, hu, huv⟩ := hg
    obtain ⟨u', hu', huv'⟩ := hg'
    have hEq : u = u' := funext fun a => Lp.ext ((hu a).trans (hu' a).symm)
    subst u'
    have hTest (t : S) : ∀ᵐ k : Space3 ∂volume, ∀ᵐ ζ : ℝ ∂volume,
        ∀ᵐ η : Shape41 ∂volume, ⟪(t : x.H.E), K.view z y (g,k,ζ,η)⟫_ℂ =
          ⟪(t : x.H.E), K.view z y' (g,k,ζ,η)⟫_ℂ := by
      filter_upwards [huv t, huv' t] with k hk hk'
      filter_upwards [hk, hk'] with ζ hζ hζ'
      filter_upwards [hζ, hζ'] with η hη hη'
      exact hη.trans hη'.symm
    filter_upwards [ae_all_iff.mpr hTest] with k hk
    filter_upwards [ae_all_iff.mpr hk] with ζ hζ
    filter_upwards [ae_all_iff.mpr hζ] with η hη
    exact hDense.eq_of_inner_right ℂ (fun t ht => hη ⟨t, ht⟩)
  let : MeasurableSpace x.H.E := borel _
  let : BorelSpace x.H.E := ⟨rfl⟩
  let V := K.view z y
  let W := K.view z y'
  let R := {q : Mat3 × Space3 × ℝ × Shape41 | V q = W q}
  have hR : MeasurableSet R := measurableSet_eq_fun (Lp.stronglyMeasurable V).measurable
    (Lp.stronglyMeasurable W).measurable
  apply Lp.ext
  change ∀ᵐ q ∂polygonMeasure P.frame.μ, q ∈ R
  apply (Measure.ae_prod_mem_iff_ae_ae_mem hR).mpr
  filter_upwards [hnested] with g hg
  have hRg : MeasurableSet {q : Space3 × ℝ × Shape41 | (g,q) ∈ R} :=
    hR.preimage measurable_prodMk_left
  apply (Measure.ae_prod_mem_iff_ae_ae_mem hRg).mpr
  filter_upwards [hg] with k hk
  have hRgk : MeasurableSet {q : ℝ × Shape41 | (g,k,q) ∈ R} :=
    hRg.preimage measurable_prodMk_left
  exact (Measure.ae_prod_mem_iff_ae_ae_mem hRgk).mpr hk

/-- The original placement relation determines a unique physical vector.
The recoil witnesses are unique as L² classes and the focused polygon
norm separates the outputs. -/
theorem places_unique {v y y' : x.H.E} (hy : places G K v y) (hy' : places G K v y') :
    y = y' := by
  have hz (z : ScalarModel.BH.IdleLaw.Slot) : ‖K.view z (y - y')‖ ^ 2 = 0 := by
    rw [map_sub, same_view_of_places hy hy' z, sub_self, norm_zero, zero_pow (by decide)]
  have hs : HasSum (fun _ : ScalarModel.BH.IdleLaw.Slot => (0 : ℝ)) 0 := hasSum_zero
  have hn := (K.total (y - y')).unique (hs.congr_fun hz)
  rw [map_sub, hy.1, hy'.1] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp hn))

end Uniqueness

private abbrev Key := ScalarModel.BH.IdleLaw.Setting

def keyEvent (s : Live B) : Set (Key × ℝ) := {s.val} ×ˢ Set.univ

private theorem keyEvent_measurable (s : Live B) : MeasurableSet (keyEvent s) :=
  (measurableSet_singleton _).prod MeasurableSet.univ

private theorem keyEvents_disjoint : Pairwise (fun (s t : Live B) =>
    Disjoint (keyEvent s) (keyEvent t)) := by
  intro s t h
  apply Set.disjoint_left.mpr
  rintro a ⟨hs, _⟩ ⟨ht, _⟩
  exact h (Subtype.ext ((Set.mem_singleton_iff.mp hs).symm.trans (Set.mem_singleton_iff.mp ht)))

private theorem live_countable : Countable (Live B) := by
  have hm (s : Live B) : ∃ m : ℤ, s.val.2.1 = m * weight B.clock.s s.val.1 :=
    s.property.2.2.2.2.1
  have hn (s : Live B) : ∃ n : ℕ, s.val.2.2 = n * B.clock.s.ζ s.val.1 :=
    s.property.2.2.2.2.2
  choose m hm using hm
  choose n hn using hn
  apply Function.Injective.countable (f := fun s : Live B => (s.val.1, m s, n s))
  intro s t h
  obtain ⟨hj, hmn⟩ := Prod.mk.inj h
  obtain ⟨hmn, hnn⟩ := Prod.mk.inj hmn
  apply Subtype.ext
  exact Prod.ext hj (Prod.ext (by rw [hm s, hm t, hj, hmn]) (by rw [hn s, hn t, hj, hnn]))

private theorem spectral_empty {H : Hilbert} {X : Type} [MeasurableSpace X]
    (S : Spectral H X) : S.P ∅ = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have h := S.mass v ∅ MeasurableSet.empty
  rw [measureReal_empty, eq_comm, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), norm_eq_zero] at h
  simpa only [zero_apply] using h

private theorem spectral_projection {H : Hilbert} {X : Type} [MeasurableSpace X]
    (S : Spectral H X) {A : Set X} (hA : MeasurableSet A) : Body.project (S.P A) :=
  ⟨S.symm A hA, by rw [← S.inter A A hA hA, inter_self]⟩

private theorem spectral_hasSum {H : Hilbert} {X : Type} {ι : Type*} [MeasurableSpace X]
    [Countable ι] (S : Spectral H X) (G : ι → Set X)
    (hG : ∀ i, MeasurableSet (G i)) (hD : Pairwise (fun i j => Disjoint (G i) (G j)))
    (v : H.E) : HasSum (fun i => S.P (G i) v) (S.P (⋃ i, G i) v) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let R : ℕ → Set X := Function.extend e G (fun _ => ∅)
  have hR (n : ℕ) : MeasurableSet (R n) := by
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := hn
      rw [show R (e i) = G i from he.extend_apply _ _ _]
      exact hG i
    · rw [show R n = ∅ from Function.extend_apply' _ _ _ hn]
      exact MeasurableSet.empty
  have hRD : Pairwise (fun a b => Disjoint (R a) (R b)) := by
    intro a b hab
    by_cases ha : ∃ i, e i = a
    · obtain ⟨i, rfl⟩ := ha
      rw [show R (e i) = G i from he.extend_apply _ _ _]
      by_cases hb : ∃ j, e j = b
      · obtain ⟨j, rfl⟩ := hb
        rw [show R (e j) = G j from he.extend_apply _ _ _]
        exact hD (fun hij => hab (congrArg e hij))
      · rw [show R b = ∅ from Function.extend_apply' _ _ _ hb]
        exact disjoint_empty _
    · rw [show R a = ∅ from Function.extend_apply' _ _ _ ha]
      exact empty_disjoint _
  have hUnion : (⋃ n, R n) = ⋃ i, G i := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hz⟩
      by_cases hn : ∃ i, e i = n
      · obtain ⟨i, rfl⟩ := hn
        exact ⟨i, (he.extend_apply G (fun _ => ∅) i) ▸ hz⟩
      · rw [show R n = ∅ from Function.extend_apply' _ _ _ hn] at hz
        exact (Set.notMem_empty z hz).elim
    · rintro ⟨i, hz⟩
      refine ⟨e i, ?_⟩
      rwa [show R (e i) = G i from he.extend_apply _ _ _]
  apply (hasSum_extend_zero he).mp
  rw [← hUnion]
  apply (S.add R hR hRD v).congr_fun
  intro n
  by_cases hn : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := hn
    rw [show R (e i) = G i from he.extend_apply _ _ _, he.extend_apply]
  · rw [show R n = ∅ from Function.extend_apply' _ _ _ hn,
      Function.extend_apply' _ _ _ hn, spectral_empty, zero_apply, Pi.zero_apply]

/-- The original positive spectral slice at a live key. -/
def keyProjection (j : ℕ) (s : Live B) : Op x.H :=
  (D.sigma j).P (keyEvent s) * L.positive j

/-- The slice carries the subspace norm from the original physical Hilbert space. -/
abbrev KeyRange (j : ℕ) (s : Live B) := (keyProjection D L j s).range

private theorem keyProjection_project (j : ℕ) (s : Live B) :
    Body.project (keyProjection D L j s) := by
  let E := (D.sigma j).P (keyEvent s)
  have hE : Body.project E := spectral_projection (D.sigma j) (keyEvent_measurable s)
  have hP := (L.halves j).1
  have hc : Commute (L.positive j) E := (L.summand j).2.2 _ (keyEvent_measurable s)
  change Body.project (E * L.positive j)
  refine ⟨?_, ?_⟩
  · rw [isSelfAdjoint_iff',
      show (E * L.positive j).adjoint = (L.positive j).adjoint * E.adjoint from adjoint_comp _ _,
      isSelfAdjoint_iff'.mp hE.1, isSelfAdjoint_iff'.mp hP.1, hc.eq]
  · rw [mul_assoc E, ← mul_assoc (L.positive j), hc.eq, mul_assoc E, hP.2, ← mul_assoc, hE.2]

private theorem keyProjection_apart (j : ℕ) :
    Pairwise (fun (s t : Live B) => keyProjection D L j s * keyProjection D L j t = 0) := by
  intro s t h
  let E := (D.sigma j).P (keyEvent s)
  let F := (D.sigma j).P (keyEvent t)
  have hEF : E * F = 0 := by
    change (D.sigma j).P (keyEvent s) * (D.sigma j).P (keyEvent t) = _
    rw [← (D.sigma j).inter _ _ (keyEvent_measurable s) (keyEvent_measurable t),
      Set.disjoint_iff_inter_eq_empty.mp (keyEvents_disjoint h), spectral_empty]
  change (E * L.positive j) * (F * L.positive j) = 0
  calc
    _ = (E * F) * (L.positive j * L.positive j) := by
      rw [mul_assoc E, ← mul_assoc (L.positive j),
        ((L.summand j).2.2 _ (keyEvent_measurable t)).eq,
        mul_assoc F, ← mul_assoc E]
    _ = 0 := by rw [hEF, zero_mul]

theorem mem_keyRange_iff (j : ℕ) (s : Live B) (u : x.H.E) :
    u ∈ KeyRange D L j s ↔ L.positive j u = u ∧ (D.sigma j).P (keyEvent s) u = u := by
  constructor
  · rintro ⟨v, rfl⟩
    have hE := (spectral_projection (D.sigma j) (keyEvent_measurable s)).2
    have hP := (L.halves j).1.2
    have hc := ((L.summand j).2.2 _ (keyEvent_measurable s)).eq
    constructor
    · change (L.positive j * ((D.sigma j).P (keyEvent s) * L.positive j)) v = _
      rw [← mul_assoc, hc, mul_assoc, hP, keyProjection]
      rfl
    · change ((D.sigma j).P (keyEvent s) * ((D.sigma j).P (keyEvent s) * L.positive j)) v = _
      rw [← mul_assoc, hE, keyProjection]
      rfl
  · rintro ⟨hp, hE⟩
    exact ⟨u, by change (D.sigma j).P (keyEvent s) (L.positive j u) = u; rw [hp, hE]⟩

/-- Original spectral selection of all live keys in the positive chart. -/
def liveProjection (j : ℕ) : Op x.H :=
  (D.sigma j).P (⋃ s : Live B, keyEvent s) * L.positive j

theorem hasSum_keyProjection (j : ℕ) (v : x.H.E) :
    HasSum (fun s : Live B => keyProjection D L j s v) (liveProjection D L j v) := by
  let : Countable (Live B) := live_countable
  exact spectral_hasSum (D.sigma j) keyEvent keyEvent_measurable keyEvents_disjoint (L.positive j v)

theorem positive_liveProjection (j : ℕ) (v : x.H.E) :
    L.positive j (liveProjection D L j v) = liveProjection D L j v := by
  have h := hasSum_keyProjection D L j v
  refine (h.mapL (L.positive j)).unique (h.congr_fun fun s => ?_)
  exact ((mem_keyRange_iff D L j s _).mp ⟨v, rfl⟩).1

private theorem project_on_other {H : Hilbert} {ι : Type*} (P : ι → Op H)
    (hD : Pairwise (fun i j => P i * P j = 0))
    (y : ι → H.E) (hy : ∀ i, P i (y i) = y i) (i j : ι) :
    P i (y j) = if i = j then y j else 0 := by
  by_cases h : i = j
  · subst j
    simpa using hy i
  · rw [ite_eq_right h]
    calc
      P i (y j) = (P i * P j) (y j) := by rw [mul_apply_eq_comp, hy]
      _ = 0 := by rw [hD h, zero_apply]

private theorem project_sum_recover {H : Hilbert} {ι : Type*} (P : ι → Op H)
    (hD : Pairwise (fun i j => P i * P j = 0))
    {y : ι → H.E} {v : H.E} (hy : ∀ i, P i (y i) = y i) (hs : HasSum y v) (i : ι) :
    P i v = y i := by
  have h := (hs.mapL (P i)).congr_fun (fun j => (project_on_other P hD y hy i j).symm)
  apply h.unique
  apply (hasSum_ite_eq i (y i)).congr_fun
  intro j
  by_cases hj : i = j
  · subst j
    simp
  · simp [hj, Ne.symm hj]

theorem keyProjection_liveProjection (j : ℕ) (s : Live B) (v : x.H.E) :
    keyProjection D L j s (liveProjection D L j v) = keyProjection D L j s v :=
  project_sum_recover (keyProjection D L j)
    (keyProjection_apart D L j)
    (fun t => DFunLike.congr_fun (keyProjection_project D L j t).2 v)
    (hasSum_keyProjection D L j v) s

private theorem orthogonalFixedRanges {H : Hilbert} {ι : Type*} (P : ι → Op H)
    (hP : ∀ i, Body.project (P i)) (hD : Pairwise (fun i j => P i * P j = 0)) :
    OrthogonalFamily ℂ (fun i => (P i).range) (fun i => (P i).range.subtypeₗᵢ) := by
  intro i j hij u v
  obtain ⟨a, ha⟩ := u.property
  obtain ⟨b, hb⟩ := v.property
  change ⟪(u : H.E), (v : H.E)⟫_ℂ = 0
  rw [← ha, ← hb]
  change ⟪P i a, P j b⟫_ℂ = 0
  rw [← (P i).adjoint_inner_right, isSelfAdjoint_iff'.mp (hP i).1]
  change ⟪a, (P i * P j) b⟫_ℂ = 0
  rw [hD hij, zero_apply, inner_zero_right]

private theorem key_norm_sq_hasSum (j : ℕ) (v : x.H.E) :
    HasSum (fun s : Live B => ‖keyProjection D L j s v‖ ^ 2) (‖liveProjection D L j v‖ ^ 2) := by
  let u (s : Live B) : KeyRange D L j s := ⟨keyProjection D L j s v, ⟨v, rfl⟩⟩
  have hF := orthogonalFixedRanges (keyProjection D L j) (keyProjection_project D L j)
    (keyProjection_apart D L j)
  have h := hasSum_keyProjection D L j v
  have hs := (hF.summable_iff_norm_sq_summable u).mp h.summable
  change HasSum (fun s => ‖u s‖ ^ 2) _
  rw [tendsto_nhds_unique_of_forall (h.norm.pow 2) hs.hasSum (fun I => hF.norm_sum u I)]
  exact hs.hasSum

private theorem projection_norm_le {H : Hilbert} (E : Op H) (hE : Body.project E) (v : H.E) :
    ‖E v‖ ≤ ‖v‖ := by
  have hp : IsStarProjection E := ⟨hE.2, hE.1⟩
  have hb := mul_le_mul_of_nonneg_right hp.norm_le (norm_nonneg v)
  rw [one_mul] at hb
  exact (E.le_opNorm v).trans hb

private theorem liveProjection_norm_le (j : ℕ) (v : x.H.E) :
    ‖liveProjection D L j v‖ ≤ ‖v‖ := by
  let : Countable (Live B) := live_countable
  exact (projection_norm_le ((D.sigma j).P _) (spectral_projection _ (MeasurableSet.iUnion
    keyEvent_measurable)) (L.positive j v)).trans (projection_norm_le _ (L.halves j).1 v)

variable (source : ∀ s : Live B, Feed p (T.atKey s))
  (image : ∀ s : Live B, PolygonRead (T.atKey s))

/-- A placement on a true key range with the original travelling read and
a contraction bound in the physical norm. -/
structure SlicePlacements where
  put : ∀ j s, KeyRange D L j s →L[ℂ] x.H.E
  contract : ∀ j s, ‖put j s‖ ≤ 1
  read : ∀ j s (u : KeyRange D L j s), places (source s) (image s) u (put j s u)

variable {D L source image}

/-- The placement applied to the original selected positive input. -/
def SlicePlacements.output (K : SlicePlacements D L source image)
    (j : ℕ) (s : Live B) (v : x.H.E) : x.H.E :=
  K.put j s (((keyProjection D L j s).codRestrict (KeyRange D L j s) (fun a => ⟨a, rfl⟩)) v)

theorem SlicePlacements.output_focus (K : SlicePlacements D L source image)
    (j : ℕ) (s : Live B) (v : x.H.E) :
    (image s).focus (K.output j s v) = K.output j s v :=
  (K.read j s _).1

private theorem SlicePlacements.output_norm_le_key (K : SlicePlacements D L source image)
    (j : ℕ) (s : Live B) (v : x.H.E) :
    ‖K.output j s v‖ ≤ ‖keyProjection D L j s v‖ := by
  have h := (K.put j s).le_of_opNorm_le (K.contract j s)
    (⟨keyProjection D L j s v, ⟨v, rfl⟩⟩ : KeyRange D L j s)
  rw [one_mul] at h
  exact h

variable (K : SlicePlacements D L source image)
  (hApart : Pairwise (fun (s t : Live B) => (image s).focus * (image t).focus = 0))

include hApart in
/-- Strong convergence and the squared norm of the original output sum. -/
theorem output_hasSum (j : ℕ) (v : x.H.E) :
    HasSum (fun s => K.output j s v) (∑' s, K.output j s v) ∧
      ‖∑' s, K.output j s v‖ ^ 2 = ∑' s, ‖K.output j s v‖ ^ 2 := by
  let y (s : Live B) : (image s).focus.range :=
    ⟨K.output j s v, ⟨K.output j s v, K.output_focus j s v⟩⟩
  have hF := orthogonalFixedRanges (fun s => (image s).focus)
    (fun s => (image s).projection) hApart
  have hs : Summable (fun s => ‖K.output j s v‖ ^ 2) :=
    (key_norm_sq_hasSum D L j v).summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun s => pow_le_pow_left₀ (norm_nonneg _) (K.output_norm_le_key j s v) 2)
  have hU : Summable (fun s => K.output j s v) :=
    (hF.summable_iff_norm_sq_summable y).mpr hs
  exact ⟨hU.hasSum, tendsto_nhds_unique_of_forall (hU.hasSum.norm.pow 2) hs.hasSum
    (fun I => hF.norm_sum y I)⟩

include hApart in
theorem focus_output_sum (j : ℕ) (v : x.H.E) (s : Live B) :
    (image s).focus (∑' t, K.output j t v) = K.output j s v :=
  project_sum_recover (fun t => (image t).focus) hApart
    (fun t => K.output_focus j t v) (output_hasSum K hApart j v).1 s

include hApart in
theorem output_sum_norm_le_live (j : ℕ) (v : x.H.E) :
    ‖∑' s, K.output j s v‖ ≤ ‖liveProjection D L j v‖ := by
  have hs := output_hasSum K hApart j v
  have hi := key_norm_sq_hasSum D L j v
  have hterm (s : Live B) : ‖K.output j s v‖ ^ 2 ≤ ‖keyProjection D L j s v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (K.output_norm_le_key j s v) 2
  have ho := hi.summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hs.2, ← hi.tsum_eq]
  exact ho.tsum_le_tsum hterm hi.summable

/-- The strong positive emission operator on the original physical Hilbert
space, including the zero extension from the selected positive subspace. -/
def strongAction (j : ℕ) : Op x.H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∑' s, K.output j s v
      map_add' := fun v w => by
        have hv := (output_hasSum K hApart j v).1
        have hw := (output_hasSum K hApart j w).1
        refine ((output_hasSum K hApart j (v + w)).1).unique ((hv.add hw).congr_fun ?_)
        intro s
        simp only [SlicePlacements.output, map_add]
      map_smul' := fun a v => by
        have hv := (output_hasSum K hApart j v).1
        refine ((output_hasSum K hApart j (a • v)).1).unique ((hv.const_smul a).congr_fun ?_)
        intro s
        simp only [SlicePlacements.output, map_smul] }
    1 (fun v => by
      rw [one_mul]
      exact (output_sum_norm_le_live K hApart j v).trans (liveProjection_norm_le D L j v))

theorem strongAction_hasSum (j : ℕ) (v : x.H.E) :
    HasSum (fun s => K.output j s v) (strongAction K hApart j v) :=
  (output_hasSum K hApart j v).1

theorem strongAction_norm_le_one (j : ℕ) : ‖strongAction K hApart j‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact (output_sum_norm_le_live K hApart j v).trans (liveProjection_norm_le D L j v)

/-- Equality with the installed comparison on the true positive ranges
identifies the assembled action on their whole closed sum. -/
theorem strongAction_eq_on_live (j : ℕ) (v : x.H.E)
    (hMatch : ∀ s (u : KeyRange D L j s), K.put j s u = D.A j u) :
    strongAction K hApart j v = D.A j (liveProjection D L j v) := by
  apply (strongAction_hasSum K hApart j v).unique
  apply ((hasSum_keyProjection D L j v).mapL (D.A j)).congr_fun
  intro s
  exact hMatch s _

/-- The exact comparison error is the contribution of the input outside
the live key projections. -/
theorem strongAction_difference (j : ℕ) (v : x.H.E)
    (hMatch : ∀ s (u : KeyRange D L j s), K.put j s u = D.A j u) :
    D.A j v - strongAction K hApart j v = D.A j (v - liveProjection D L j v) := by
  rw [strongAction_eq_on_live K hApart j v hMatch, map_sub]

theorem strongAction_difference_norm_le (j : ℕ) (v : x.H.E)
    (hMatch : ∀ s (u : KeyRange D L j s), K.put j s u = D.A j u) :
    ‖D.A j v - strongAction K hApart j v‖ ≤ ‖v - liveProjection D L j v‖ := by
  rw [strongAction_difference K hApart j v hMatch]
  have h := (D.A j).le_of_opNorm_le (D.place j).2.1 (v - liveProjection D L j v)
  rwa [one_mul] at h

private theorem output_places_of_positive (j : ℕ) (v : x.H.E) (hv : L.positive j v = v)
    (s : Live B) :
    places (source s) (image s) ((D.sigma j).P (keyEvent s) v) (K.output j s v) := by
  have hRead := K.read j s (((keyProjection D L j s).codRestrict (KeyRange D L j s)
    (fun a => ⟨a, rfl⟩)) v)
  change places (source s) (image s) ((D.sigma j).P (keyEvent s) (L.positive j v))
    (K.output j s v) at hRead
  rwa [hv] at hRead

include hApart in
/-- The exact canonical action from the slice comparison and vanishing of
the installed map on the unselected positive complement. -/
theorem linkAction_of_slice_comparison
    (hMatch : ∀ j s (u : KeyRange D L j s), K.put j s u = D.A j u)
    (hComplement : ∀ j u, L.positive j u = u →
      (∀ s : Live B, keyProjection D L j s u = 0) → D.A j u = 0)
    (j : ℕ) (v : x.H.E) (hv : L.positive j v = v) :
    ∃ y : Live B → x.H.E, HasSum y (D.A j v) ∧ ∀ s,
      places (source s) (image s) ((D.sigma j).P ({s.val} ×ˢ Set.univ) v) (y s) := by
  have hzero := hComplement j (v - liveProjection D L j v)
    (by rw [map_sub, hv, positive_liveProjection]) fun s => by
      rw [map_sub, keyProjection_liveProjection, sub_self]
  have hEq := sub_eq_zero.mp ((strongAction_difference K hApart j v (hMatch j)).trans hzero)
  refine ⟨fun s => K.output j s v, ?_, ?_⟩
  · rw [hEq]
    exact strongAction_hasSum K hApart j v
  exact fun s => output_places_of_positive K j v hv s

/-- The exact canonical field with the same sources and polygon reads. -/
def ActionLaw (D : Placement M T) (L : Chart D)
    (source : ∀ s : Live B, Feed p (T.atKey s))
    (image : ∀ s : Live B, PolygonRead (T.atKey s)) : Prop :=
  ∀ j v, L.positive j v = v →
    ∃ y : Live B → x.H.E, HasSum y (D.A j v) ∧ ∀ s,
      places (source s) (image s) ((D.sigma j).P (keyEvent s) v) (y s)

private theorem strongAction_eq_zero (j : ℕ) (u : x.H.E)
    (hu : ∀ s : Live B, keyProjection D L j s u = 0) :
    strongAction K hApart j u = 0 := by
  have h : HasSum (fun _ : Live B => (0 : x.H.E)) 0 := hasSum_zero
  apply (strongAction_hasSum K hApart j u).unique
  refine h.congr_fun fun s => norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  simpa only [hu s, norm_zero] using K.output_norm_le_key j s u

/-- On its own positive slice the strong sum agrees with the individual
polygon placement. -/
theorem strongAction_on_key (j : ℕ) (s : Live B) (u : KeyRange D L j s) :
    strongAction K hApart j u = K.put j s u := by
  obtain ⟨v, hv⟩ := u.property
  change keyProjection D L j s v = (u : x.H.E) at hv
  have hself : keyProjection D L j s u = (u : x.H.E) := by
    rw [← hv]
    exact DFunLike.congr_fun (keyProjection_project D L j s).2 v
  apply (strongAction_hasSum K hApart j u).unique
  apply (hasSum_ite_eq s (K.put j s u)).congr_fun
  intro t
  by_cases ht : t = s
  · subst t
    simp only [ite_true, SlicePlacements.output]
    exact congrArg (K.put j s) (Subtype.ext hself)
  · have hzero : keyProjection D L j t u = 0 := by
      rw [← hv]
      change (keyProjection D L j t * keyProjection D L j s) v = 0
      rw [keyProjection_apart D L j ht, zero_apply]
    simp only [ht, ite_false]
    have hb := K.output_norm_le_key j t u
    rw [hzero, norm_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))

/-- The canonical action is equivalent to comparison on the true positive
key ranges and vanishing on their positive complement. -/
theorem actionLaw_iff (K : SlicePlacements D L source image)
    (hApart : Pairwise (fun (s t : Live B) => (image s).focus * (image t).focus = 0)) :
    ActionLaw D L source image ↔
      (∀ j s (u : KeyRange D L j s), K.put j s u = D.A j u) ∧
      (∀ j u, L.positive j u = u →
        (∀ s : Live B, keyProjection D L j s u = 0) → D.A j u = 0) := by
  constructor
  · intro h
    have hEq (j : ℕ) (v : x.H.E) (hv : L.positive j v = v) :
        D.A j v = strongAction K hApart j v := by
      obtain ⟨y, hy, hp⟩ := h j v hv
      apply hy.unique
      apply (strongAction_hasSum K hApart j v).congr_fun
      intro s
      exact places_unique (hp s) (output_places_of_positive K j v hv s)
    constructor
    · intro j s u
      have hu := ((mem_keyRange_iff D L j s _).mp u.property).1
      rw [hEq j u hu, strongAction_on_key]
    · intro j u hpos hzero
      rw [hEq j u hpos]
      exact strongAction_eq_zero K hApart j u hzero
  · rintro ⟨hMatch, hComplement⟩
    exact linkAction_of_slice_comparison K hApart hMatch hComplement

/-- The canonical action is equivalent to the literal travelling read
of the installed operator on the true positive key ranges and its
vanishing on their positive complement. -/
theorem actionLaw_iff_slice_places
    (hApart : Pairwise (fun (s t : Live B) => (image s).focus * (image t).focus = 0)) :
    ActionLaw D L source image ↔
      (∀ j s (u : KeyRange D L j s), places (source s) (image s) u (D.A j u)) ∧
      (∀ j u, L.positive j u = u →
        (∀ s : Live B, keyProjection D L j s u = 0) → D.A j u = 0) := by
  constructor
  · intro h
    let K : SlicePlacements D L source image :=
      { put := fun j s => ((image s).focus * D.A j).comp (KeyRange D L j s).subtypeL
        contract := fun j s => by
          apply opNorm_le_bound _ zero_le_one
          intro u
          rw [one_mul]
          change ‖(image s).focus (D.A j u)‖ ≤ ‖(u : x.H.E)‖
          have hb := (D.A j).le_of_opNorm_le (D.place j).2.1 (u : x.H.E)
          rw [one_mul] at hb
          exact (projection_norm_le _ (image s).projection _).trans hb
        read := fun j s u => by
          obtain ⟨hpos, hsel⟩ := (mem_keyRange_iff D L j s _).mp u.property
          obtain ⟨y, hs, hy⟩ := h j u hpos
          have hf := project_sum_recover (fun t => (image t).focus) hApart
            (fun t => (hy t).1) hs s
          change places (source s) (image s) u ((image s).focus (D.A j u))
          have hr := hy s
          rwa [hsel, ← hf] at hr }
    obtain ⟨hm, hc⟩ := (actionLaw_iff K hApart).mp h
    exact ⟨fun j s u => hm j s u ▸ K.read j s u, hc⟩
  · rintro ⟨hs, hc⟩
    let K : SlicePlacements D L source image :=
      { put := fun j s => (D.A j).comp (KeyRange D L j s).subtypeL
        contract := fun j s => by
          apply opNorm_le_bound _ zero_le_one
          intro u
          exact (D.A j).le_of_opNorm_le (D.place j).2.1 (u : x.H.E)
        read := hs }
    exact linkAction_of_slice_comparison K hApart (fun _ _ _ => rfl) hc

end QG.Scalar.Microscopic.PhysicalEmissionAction
