import QG.Scalar.Laboratory.Dials.LabCircleReachedBranch
import QG.Recognition.Uniform

/-! Uniform Haar profiles for the actual pulled-back opening at a varying date. -/

noncomputable section

open AddCircle Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.Timing Recognition
open ScalarModel.Lab (Ordinary Means Step)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

/-- The physical opening row at date `d`, transported back along the
same offset trajectory that produced its input. -/
def labCircleOpenedSeed {C : Circle D S ε y g t} (P : Trajectory C)
    {K : Type*} (d : K → ℝ) (R : K → Op x.H) (v : ℝ → x.H.E)
    (k : K) (θ : ℝ) : x.H.E :=
  (P.U θ (d k)).symm (R k (P.U θ (d k) (v θ)))

theorem labCircleOpenedSeed_continuous {C : Circle D S ε y g t} (P : Trajectory C)
    {K : Type*} [TopologicalSpace K] {d : K → ℝ} {R : K → Op x.H}
    {v : ℝ → x.H.E} (hd : Continuous d) (hR : Continuous R) (hv : Continuous v) :
    Continuous (Function.uncurry (labCircleOpenedSeed P d R v)) := by
  let z (p : K × ℝ) := (p.2, d p.1)
  have hz : Continuous z := continuous_snd.prodMk (hd.comp continuous_fst)
  have hU (u : x.H.E) : Continuous (fun p => P.U (z p).1 (z p).2 u) :=
    (P.continuous u).comp hz
  have hInv (u : x.H.E) : Continuous (fun p => (P.U (z p).1 (z p).2).symm u) :=
    continuous_iff_continuousAt.mpr fun p =>
      tendsto_unitary_symm_apply (fun u => (hU u).continuousAt (x := p)) u
  exact continuousAction (fun p => (P.U (z p).1 (z p).2).symm) hInv
    ((hR.comp continuous_fst).clm_apply
      (continuousAction (fun p => P.U (z p).1 (z p).2) hU (hv.comp continuous_snd)))

local instance labOpenDateProfilePeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

/-- Closing the translated pulse at the same circle seam is continuous
in both the family parameter and the subsequent propagation date. -/
theorem labCircleProfileMap_continuous_family
    {C : Circle D S ε y g t} (P : Trajectory C) (hS : 0 < S)
    {K : Type*} [TopologicalSpace K] {v : K → ℝ → x.H.E}
    (hv : Continuous (Function.uncurry v)) :
    Continuous (fun p : K × Icc (-S) (4*S) =>
      labCircleProfileMap P hS (hv.comp (continuous_const.prodMk continuous_id)) p.2
        (v := v p.1)) := by
  let Z := K × Icc (-S) (4*S)
  let F (p : Z) : C(AddCircle (16 : ℝ), x.H.E) :=
    labCircleProfileMap P hS (hv.comp (continuous_const.prodMk continuous_id)) p.2
      (v := v p.1)
  let θ (q : Z × ℝ) := q.2 - (q.1.2 : ℝ) / S
  have hDate : Continuous (fun q : Z × ℝ => (q.1.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hθ : Continuous θ := continuous_snd.sub (hDate.div_const S)
  have hU (z : x.H.E) :
      Continuous (fun q : Z × ℝ => P.U (θ q) q.1.2 z) :=
    (P.continuous z).comp (hθ.prodMk hDate)
  have hProfile : Continuous (fun q : Z × ℝ => labCircleProfile P (v q.1.1) q.1.2 q.2) :=
    ((C.pulse.1 0).continuous.comp (continuous_const.add hθ)).smul
      (continuousAction (fun q => P.U (θ q) q.1.2) hU
        (hv.comp ((continuous_fst.comp continuous_fst).prodMk hθ)))
  let I := Icc (-8 : ℝ) (-8+16)
  let G (p : Z) : C(I, x.H.E) :=
    ⟨fun z => labCircleProfile P (v p.1) p.2 z,
      hProfile.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hG : Continuous G :=
    ContinuousMap.continuous_of_continuous_uncurry G
      (hProfile.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  change Continuous F
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro α hα
  filter_upwards [Metric.tendsto_nhds.mp (hG.continuousAt (x := p)) α hα] with q hq
  refine lt_of_le_of_lt ((ContinuousMap.dist_le dist_nonneg).mpr fun z => ?_) hq
  let r := equivIoc (16 : ℝ) (-8) z
  exact ContinuousMap.dist_apply_le_dist (f := G q) (g := G p)
    ⟨r, Ioc_subset_Icc_self r.property⟩

/-- A single frequency cutoff controls every member of a compact
family, simultaneously at every closed propagation date. -/
theorem labCircleProfile_fourier_eventually_family
    {C : Circle D S ε y g t} (P : Trajectory C) (hS : 0 < S)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {v : K → ℝ → x.H.E}
    (hv : Continuous (Function.uncurry v)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∀ k : K, ∀ a : Icc (-S) (4*S),
      let G := labCircleProfileLp P hS
        (hv.comp (continuous_const.prodMk continuous_id)) a (v := v k)
      ‖labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) G - G‖ < η := by
  let : CompactSpace (Icc (-S) (4*S)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F (q : K × Icc (-S) (4*S)) :=
    labCircleProfileLp P hS
      (hv.comp (continuous_const.prodMk continuous_id)) q.2 (v := v q.1)
  have hF : Continuous F :=
    (ContinuousMap.toLp 2 haarAddCircle ℂ).continuous.comp
      (labCircleProfileMap_continuous_family P hS hv)
  filter_upwards [labVectorFourierCut_eventually_compact (isCompact_range hF) hη] with r hr k a
  exact hr _ (mem_range_self (k, a))


end QG.Scalar.Laboratory
