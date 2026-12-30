import QG.Scalar.Laboratory.Dials.LabCircleFourierProfile

/-! Compactness of the reached physical clock profiles in Haar L². -/

noncomputable section
open AddCircle Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

open private labCircleProfile_zero labCircleProfile_support from QG.Scalar.Laboratory.Dials.LabCircleFourierProfile

local instance labCompactPositivePeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

def labCircleProfileMap {C : Circle D S ε y g t} (P : Trajectory C) (hS : 0 < S)
    {v : ℝ → x.H.E} (hv : Continuous v) (a : Icc (-S) (4*S)) : C(AddCircle (16 : ℝ), x.H.E) :=
  ⟨liftIoc (16 : ℝ) (-8) (labCircleProfile P v a), by
    have he := labCircleProfile_support P hS a.property
    have h₀ : labCircleProfile P v a (-8) = 0 :=
      labCircleProfile_zero P v fun h => (lt_asymm he.1 h.1)
    have h₁ : labCircleProfile P v a (-8+16) = 0 :=
      labCircleProfile_zero P v fun h => (by linarith [h.2, he.2])
    refine liftIoc_continuous (h₀.trans h₁.symm) ?_
    exact ((labCircleProfile_continuous P hv).comp
      (continuous_const.prodMk continuous_id)).continuousOn⟩

/-- The seam lift is continuous in the date in the uniform norm. -/
theorem labCircleProfileMap_continuous {C : Circle D S ε y g t} (P : Trajectory C)
    (hS : 0 < S) {v : ℝ → x.H.E} (hv : Continuous v) :
    Continuous (labCircleProfileMap P hS hv) := by
  let F (a : Icc (-S) (4*S)) : C(Icc (-8 : ℝ) (-8+16), x.H.E) :=
    ⟨fun z => labCircleProfile P v a z, (labCircleProfile_continuous P hv).comp
      (continuous_const.prodMk continuous_subtype_val)⟩
  have hF : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry F
      ((labCircleProfile_continuous P hv).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))
  rw [continuous_iff_continuousAt]
  intro a
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [Metric.tendsto_nhds.mp (hF.continuousAt (x := a)) δ hδ] with b hb
  refine lt_of_le_of_lt ((ContinuousMap.dist_le dist_nonneg).mpr fun z => ?_) hb
  let j := equivIoc (16 : ℝ) (-8) z
  exact ContinuousMap.dist_apply_le_dist (f := F b) (g := F a)
    ⟨j, Ioc_subset_Icc_self j.property⟩

def labCircleProfileLp {C : Circle D S ε y g t} (P : Trajectory C) (hS : 0 < S)
    {v : ℝ → x.H.E} (hv : Continuous v) (a : Icc (-S) (4*S)) :
    Lp x.H.E 2 (@haarAddCircle (16 : ℝ) _) :=
  ContinuousMap.toLp 2 haarAddCircle ℂ (labCircleProfileMap P hS hv a)

theorem labCircleProfileLp_compact {C : Circle D S ε y g t} (P : Trajectory C)
    (hS : 0 < S) {v : ℝ → x.H.E} (hv : Continuous v) :
    IsCompact (range (labCircleProfileLp P hS hv)) := by
  let : CompactSpace (Icc (-S) (4*S)) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range ((ContinuousMap.toLp 2 haarAddCircle ℂ).continuous.comp
    (labCircleProfileMap_continuous P hS hv))

/-- The actual translated columns have a common Fourier cutoff on the
entire closed date interval for each fixed continuous reached branch. -/
theorem labCircleProfile_fourier_eventually {C : Circle D S ε y g t} (P : Trajectory C)
    (hS : 0 < S) {v : ℝ → x.H.E} (hv : Continuous v) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ a : Icc (-S) (4*S),
      ‖labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) (labCircleProfileLp P hS hv a) -
        labCircleProfileLp P hS hv a‖ < δ := by
  filter_upwards [labVectorFourierCut_eventually_compact (labCircleProfileLp_compact P hS hv) hδ]
    with r hr a
  exact hr _ (mem_range_self a)

end QG.Scalar.Laboratory
