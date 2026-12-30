import QG.Scalar.Laboratory.Dials.LabCircleOpenDateProfile
import QG.Scalar.Laboratory.Dials.LabCircleWeight

/-! The compact family of physical circle profiles for one fixed clock. -/

noncomputable section

open AddCircle Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing QG.Scalar.Laboratory
open ScalarModel.Lab (Ordinary Means Step)

set_option autoImplicit false

local instance circleProfilesPeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {dates : List (ℝ × ℝ)} {C : Circle D 1 ε y g dates}

abbrev CircleDate := Icc (-(1 : ℝ)) (4 * 1)

instance : CompactSpace CircleDate := isCompact_iff_compactSpace.mp isCompact_Icc

def circleOpenedSeed (P : Trajectory C) (t : ℝ) (R : Op x.H) (v : x.H.E) (θ : ℝ) : x.H.E :=
  (P.U θ t).symm (R (P.U θ t v))

theorem circleOpenedSeed_continuous (P : Trajectory C) (t : ℝ) (R : Op x.H) (v : x.H.E) :
    Continuous (circleOpenedSeed P t R v) := by
  exact labCircle_reachedBranch_continuous P t R (v := fun _ => v) continuous_const

abbrev circlePreProfile (P : Trajectory C) (v : x.H.E) (a : CircleDate) :
    C(AddCircle (16 : ℝ), x.H.E) :=
  labCircleProfileMap P one_pos (v := fun _ => v) continuous_const a

abbrev circlePostProfile (P : Trajectory C) (v : x.H.E) (R : Op x.H) (t a : CircleDate) :
    C(AddCircle (16 : ℝ), x.H.E) :=
  labCircleProfileMap P one_pos (circleOpenedSeed_continuous P t R v) a

abbrev CircleProfileIndex (x : Realized c) (I : Finset ℕ) (V : Set (Op x.H)) :=
  ({i // i ∈ I} × CircleDate) ⊕ ((({i // i ∈ I} × V) × CircleDate) × CircleDate)

theorem circleProfileIndex_compact (I : Finset ℕ) {V : Set (Op x.H)} (hV : IsCompact V) :
    CompactSpace (CircleProfileIndex x I V) := by
  let _ : CompactSpace V := isCompact_iff_compactSpace.mp hV
  infer_instance

/-- The finite head, opening row, opening date and reached date all remain
visible in the compact parameter for the exact continuous Haar profile. -/
def circleHeadProfiles (P : Trajectory C) (I : Finset ℕ) (V : Set (Op x.H)) (v : ℕ → x.H.E) :
    CircleProfileIndex x I V → C(AddCircle (16 : ℝ), x.H.E)
  | .inl z => circlePreProfile P (v z.1) z.2
  | .inr z => circlePostProfile P (v z.1.1.1) z.1.1.2 z.1.2 z.2

theorem circleHeadProfiles_continuous (P : Trajectory C) (I : Finset ℕ)
    (V : Set (Op x.H)) (v : ℕ → x.H.E) :
    Continuous (circleHeadProfiles P I V v) := by
  apply continuous_sum_dom.mpr
  constructor
  · have hv : Continuous (Function.uncurry
        (fun (i : {i // i ∈ I}) (_ : ℝ) => v i)) :=
      (continuous_of_discreteTopology : Continuous (fun i : {i // i ∈ I} => v i)).comp continuous_fst
    exact labCircleProfileMap_continuous_family P one_pos hv
  · let Z := ({i // i ∈ I} × V) × CircleDate
    have hdate : Continuous (fun z : Z => (z.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hrow : Continuous (fun z : Z => (z.1.2 : Op x.H)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    let F (i : {i // i ∈ I}) (q : Z × ℝ) :=
      labCircleOpenedSeed P (fun z : Z => (z.2 : ℝ)) (fun z : Z => (z.1.2 : Op x.H))
        (fun _ => v i) q.1 q.2
    have hF (i : {i // i ∈ I}) : Continuous (F i) :=
      labCircleOpenedSeed_continuous P hdate hrow continuous_const
    have hAll : Continuous (Function.uncurry (fun (z : Z) (θ : ℝ) =>
        circleOpenedSeed P z.2 z.1.2 (v z.1.1) θ)) := by
      rw [continuous_iff_continuousAt]
      intro q
      have hd : Continuous (fun q : Z × ℝ => q.1.1.1) :=
        continuous_fst.comp (continuous_fst.comp continuous_fst)
      have hEq : ∀ᶠ p in 𝓝 q, p.1.1.1 = q.1.1.1 :=
        hd.continuousAt.eventually
          (show ∀ᶠ i in 𝓝 q.1.1.1, i = q.1.1.1 from mem_nhds_discrete.mpr rfl)
      apply (hF q.1.1.1).continuousAt.congr
      filter_upwards [hEq] with p hp
      change F q.1.1.1 p = F p.1.1.1 p
      rw [hp]
    exact labCircleProfileMap_continuous_family P one_pos hAll

theorem circleHeadProfiles_fourier_eventually (P : Trajectory C) (I : Finset ℕ)
    (V : Set (Op x.H)) (hV : IsCompact V) (v : ℕ → x.H.E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ z,
      let f := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (circleHeadProfiles P I V v z)
      ‖labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) f - f‖ ≤ δ := by
  let _ := circleProfileIndex_compact I hV
  let F (z : CircleProfileIndex x I V) :=
    ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (circleHeadProfiles P I V v z)
  have hF : Continuous F :=
    (ContinuousMap.toLp 2 haarAddCircle ℂ).continuous.comp (circleHeadProfiles_continuous P I V v)
  filter_upwards [labVectorFourierCut_eventually_compact (isCompact_range hF) hδ] with r hr z
  exact (hr (F z) (mem_range_self z)).le

end QG.Scalar.Measurements.Laboratory
