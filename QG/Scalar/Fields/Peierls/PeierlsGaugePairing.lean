import QG.Scalar.Fields.Peierls.WaitCanonicalBoundary
import QG.Scalar.Geometry.Dirichlet.ConstraintTangency
import QG.Scalar.Geometry.Dirichlet.AuxSobolev
import QG.Scalar.Geometry.Dirichlet.ResidualRegularity

/-! Compact gauge Hamilton directions in the full canonical pairing. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Classical Topology ContDiff

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity
open QG.Geometry (MatSmooth dot3_add_left)
open QG.Scalar.Geometry (HamiltonianFamily integral_joint_derivative)
open QG.Scalar.Geometry (sobolevCutoff sobolevRadius sobolevRadius_tendsto)
open private canonicalPairing_skew from QG.Scalar.Fields.Peierls.WaitCanonicalBoundary
open private generator_pair_split from QG.Scalar.Geometry.Dirichlet.ConstraintTangency

/-- Compact gauge directions annihilate the differential of the constraints
tested against the same lapse and shift. -/
theorem fullCanonicalForm_compactGauge_of_weakConstraints
    {c : Constants} {z : ℝ → QG.Geometry.Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p)
    (hR : ∀ᶠ s in 𝓝 (0 : ℝ), RegularState c (z s) (p s))
    (hh : MatSmooth 3 ((z 0).metric c (p 0)))
    (hP : MatSmooth 2 ((z 0).momentum c (p 0)))
    (hφ : ContDiff ℝ 3 (z 0).phi) (hπ : ContDiff ℝ 2 (z 0).pi)
    {m : Function3} {Y : Vector3}
    (hm : ContDiff ℝ 3 m) (hmK : HasCompactSupport m)
    (hY : ∀ i, ContDiff ℝ 2 (Y i)) (hYK : ∀ i, HasCompactSupport (Y i))
    (hC : HasDerivAt (fun s => ∫ x, m x *
      (scalarResidual c (z s) (p s) x - scalarResidual c (z 0) (p 0) x)) 0 0)
    (hM : HasDerivAt (fun s => ∫ x, shiftDensity c (z s) (p s) Y x -
      shiftDensity c (z 0) (p 0) Y x) 0 0) :
    Integrable (fun x => pairing (generator c (z 0) (p 0) m Y x) (direction c z p x)) ∧
    fullCanonicalForm (generator c (z 0) (p 0) m Y) (direction c z p) = 0 := by
  have H := hR.self_of_nhds
  obtain ⟨hni, hnd⟩ := compact_lapse_first_variation_data F H hR hh hP hφ hm hmK
  obtain ⟨hYi, hYd⟩ := compact_shift_residual_first_variation_data F H hR hP hπ hY hYK
  have he (x : Space3) :
      pairing (generator c (z 0) (p 0) m Y x) (direction c z p x) =
        pairing (generator c (z 0) (p 0) m 0 x) (direction c z p x) +
        pairing (generator c (z 0) (p 0) 0 Y x) (direction c z p x) := by
    rw [canonicalPairing_skew (generator c (z 0) (p 0) m Y x),
      generator_pair_split H (hm.of_le (by decide))
        (fun i => (hY i).of_le (by decide)),
      canonicalPairing_skew (direction c z p x) (generator c (z 0) (p 0) m 0 x),
      canonicalPairing_skew (direction c z p x) (generator c (z 0) (p 0) 0 Y x)]
    ring
  refine ⟨(hni.add hYi).congr (.of_forall fun x => (he x).symm), ?_⟩
  rw [fullCanonicalForm, integral_congr_ae (.of_forall he), integral_add hni hYi,
    hnd.unique hC, hYd.unique hM, add_zero]

/-- On a differentiable ADM family, vanishing pointwise linearized
constraints imply orthogonality to every compact smooth Hamiltonian gauge
direction. The family need only be constrained to first order. -/
theorem fullCanonicalForm_compactGauge_of_linearizedConstraints
    {c : Constants} {z : ℝ → QG.Geometry.Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p)
    (hR : ∀ᶠ s in 𝓝 (0 : ℝ), RegularState c (z s) (p s))
    (hh : ∀ i j, ContDiff ℝ 3 (fun q : ℝ × Space3 => (z q.1).metric c (p q.1) q.2 i j))
    (hP : ∀ i j, ContDiff ℝ 2 (fun q : ℝ × Space3 => (z q.1).momentum c (p q.1) q.2 i j))
    (hφ : ContDiff ℝ 3 (z 0).phi) (hπ : ContDiff ℝ 2 (z 0).pi)
    (hC : ∀ x, HasDerivAt (fun s => scalarResidual c (z s) (p s) x) 0 0)
    (hM : ∀ i x, HasDerivAt (fun s => momentumResidual c (z s) (p s) x i) 0 0)
    {m : Function3} {Y : Vector3}
    (hm : ContDiff ℝ 3 m) (hmK : HasCompactSupport m)
    (hY : ∀ i, ContDiff ℝ 2 (Y i)) (hYK : ∀ i, HasCompactSupport (Y i)) :
    Integrable (fun x => pairing (generator c (z 0) (p 0) m Y x) (direction c z p x)) ∧
    fullCanonicalForm (generator c (z 0) (p 0) m Y) (direction c z p) = 0 := by
  have hh₀ : MatSmooth 3 ((z 0).metric c (p 0)) := fun i j =>
    (hh i j).comp (contDiff_const.prodMk contDiff_id)
  have hP₀ : MatSmooth 2 ((z 0).momentum c (p 0)) := fun i j =>
    (hP i j).comp (contDiff_const.prodMk contDiff_id)
  refine fullCanonicalForm_compactGauge_of_weakConstraints F hR hh₀ hP₀ hφ hπ
    hm hmK hY hYK ?_ ?_
  · have hSmooth : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ContDiffAt ℝ 1
        (fun q : ℝ × Space3 => scalarResidual c (z q.1) (p q.1) q.2) (s, x) :=
      hR.mono fun s hs x => QG.Scalar.Geometry.scalarResidual_family_smooth F
        (u := (s, x)) (fun i j => (hh i j).contDiffAt) (hs.metric.pos x)
    suffices hd : HasDerivAt (fun s => ∫ x, m x *
        (scalarResidual c (z s) (p s) x - scalarResidual c (z 0) (p 0) x))
        (∫ _ : Space3, (0 : ℝ)) 0 by simpa only [integral_zero] using hd
    refine integral_joint_derivative (F := fun q => m q.2 *
      (scalarResidual c (z q.1) (p q.1) q.2 - scalarResidual c (z 0) (p 0) q.2))
      hmK ?_ ?_ (f := fun _ => 0) ?_
    · filter_upwards [hSmooth] with s hs x
      have hbase := (hSmooth.self_of_nhds x).comp (s, x) (contDiffAt_const.prodMk contDiffAt_snd)
      exact ((hm.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt.comp (s, x)
        contDiffAt_snd).mul ((hs x).sub hbase)
    · intro s x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
    · intro x
      simpa only [mul_zero] using ((hC x).sub_const _).const_mul (m x)
  · have hSmooth : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x i, ContDiffAt ℝ 1
        (fun q : ℝ × Space3 => momentumResidual c (z q.1) (p q.1) q.2 i) (s, x) :=
      hR.mono fun s hs x i => QG.Scalar.Geometry.momentumResidual_family_smooth F
        (u := (s, x)) (fun j k => (hP j k).contDiffAt) (hs.metric.pos x) i
    let K := ⋃ i, tsupport (Y i)
    have hK : IsCompact K := isCompact_iUnion hYK
    have hD : HasDerivAt (fun s => ∫ x, ∑ i, Y i x *
        (momentumResidual c (z s) (p s) x i - momentumResidual c (z 0) (p 0) x i)) 0 0 := by
      suffices hd : HasDerivAt (fun s => ∫ x, ∑ i, Y i x *
          (momentumResidual c (z s) (p s) x i - momentumResidual c (z 0) (p 0) x i))
          (∫ _ : Space3, (0 : ℝ)) 0 by simpa only [integral_zero] using hd
      refine integral_joint_derivative (F := fun q => ∑ i, Y i q.2 *
        (momentumResidual c (z q.1) (p q.1) q.2 i -
          momentumResidual c (z 0) (p 0) q.2 i))
        hK ?_ ?_ (f := fun _ => 0) ?_
      · filter_upwards [hSmooth] with s hs x
        apply ContDiffAt.sum
        intro i _
        have hbase := (hSmooth.self_of_nhds x i).comp (s, x)
          (contDiffAt_const.prodMk contDiffAt_snd)
        exact (((hY i).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt.comp (s, x)
          contDiffAt_snd).mul ((hs x i).sub hbase)
      · intro s x hx
        have hz (i : Axis) : Y i x = 0 := image_eq_zero_of_notMem_tsupport
          (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩))
        simp [hz]
      · intro x
        have hr := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          ((hM i x).sub_const (momentumResidual c (z 0) (p 0) x i)).const_mul (Y i x)
        simpa only [mul_zero, Finset.sum_const_zero] using hr
    simpa only [shiftDensity, mul_sub, Finset.sum_sub_distrib] using hD

/-- Componentwise sum of canonical variations. -/
def addCanonicalDirection (A B : Direction) : Direction :=
  ⟨A.metric + B.metric, A.momentum + B.momentum, A.phi + B.phi, A.pi + B.pi⟩

private theorem addCanonical_pairing (A B C : Direction) :
    pairing (addCanonicalDirection A B) C = pairing A C + pairing B C := by
  simp only [pairing, addCanonicalDirection, dot3_add_left]
  ring

/-- Adding a compact gauge correction to a varied slot does not change the
full spatial canonical pairing against the same linearized constraint tangent. -/
theorem fullCanonicalForm_add_compactGauge
    {U G V : Space3 → Direction}
    (hUV : Integrable (fun x => pairing (U x) (V x)))
    (hGV : Integrable (fun x => pairing (G x) (V x)) ∧ fullCanonicalForm G V = 0) :
    Integrable (fun x => pairing (addCanonicalDirection (U x) (G x)) (V x)) ∧
    fullCanonicalForm (fun x => addCanonicalDirection (U x) (G x)) V = fullCanonicalForm U V := by
  refine ⟨(hUV.add hGV.1).congr (.of_forall fun x => (addCanonical_pairing _ _ _).symm), ?_⟩
  simp only [fullCanonicalForm, addCanonical_pairing, integral_add hUV hGV.1]
  rw [show (∫ x, pairing (G x) (V x)) = 0 from hGV.2, add_zero]

/-- Cut off the lapse and shift together before forming the Hamiltonian
gauge direction. -/
def compactGaugeDirection (c : Constants) (z : QG.Geometry.Fields) (p : Potentials)
    (m : Function3) (Y : Vector3) (n : ℕ) : Space3 → Direction :=
  generator c z p (fun x => sobolevCutoff n x * m x)
    (fun i x => sobolevCutoff n x * Y i x)

private theorem compactGaugeDirection_eq_of_ball {c : Constants} {z : QG.Geometry.Fields}
    {p : Potentials} {m : Function3} {Y : Vector3} {n : ℕ} {x : Space3}
    (hx : x ∈ Metric.ball 0 (sobolevRadius n)) :
    compactGaugeDirection c z p m Y n x = generator c z p m Y x := by
  have h := (sobolevCutoff n).eventuallyEq_one_of_mem_ball hx
  apply generator_congr_germ
  · exact h.mono fun x hx => by simp [hx]
  · intro i
    exact h.mono fun x hx => by simp [hx]

/-- On the support of a compact test tangent the cutoff gauge direction
eventually agrees with the uncut direction, including the differentiated
lapse and shift that occur in the generator. -/
theorem fullCanonicalForm_compactGauge_stabilizes
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    {m : Function3} {Y : Vector3} {U : Space3 → Direction} {K : Set Space3}
    (hK : IsCompact K) (hU : ∀ x ∉ K, U x = ⟨0, 0, 0, 0⟩) :
    ∀ᶠ n in atTop, fullCanonicalForm (compactGaugeDirection c z p m Y n) U =
      fullCanonicalForm (generator c z p m Y) U := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Space3)).mp hK.isBounded
  filter_upwards [sobolevRadius_tendsto.eventually_ge_atTop r] with n hn
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ K
  · change pairing (compactGaugeDirection c z p m Y n x) (U x) = _
    rw [compactGaugeDirection_eq_of_ball (Metric.ball_subset_ball hn (hr hx))]
  · simp [hU x hx, pairing, dot3]

/-- Spatial cutoff criterion for an uncut gauge direction. The needed
signed error is the difference between cutting the gauge smearing before
the generator and cutting its canonical density after the generator. -/
theorem fullCanonicalForm_gauge_of_cutoff_error
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    {m : Function3} {Y : Vector3} {U : Space3 → Direction}
    (hI : Integrable (fun x => pairing (generator c z p m Y x) (U x)))
    (hCut : ∀ n, Integrable (fun x => pairing (compactGaugeDirection c z p m Y n x) (U x)) ∧
      fullCanonicalForm (compactGaugeDirection c z p m Y n) U = 0)
    (hError : Tendsto (fun n => ∫ x, pairing (compactGaugeDirection c z p m Y n x) (U x) -
      sobolevCutoff n x * pairing (generator c z p m Y x) (U x)) atTop (𝓝 0)) :
    fullCanonicalForm (generator c z p m Y) U = 0 := by
  let f : Function3 := fun x => pairing (generator c z p m Y x) (U x)
  have hb (n : ℕ) : ∀ x, ‖sobolevCutoff n x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (sobolevCutoff n).nonneg]
    exact (sobolevCutoff n).le_one
  have hInt (n : ℕ) : Integrable (fun x => sobolevCutoff n x * f x) :=
    hI.bdd_mul (sobolevCutoff n).continuous.aestronglyMeasurable (.of_forall (hb n))
  have hχ (x : Space3) : Tendsto (fun n => sobolevCutoff n x) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [QG.Scalar.Geometry.eventually_in_sobolevBall x] with n hn
    exact ((sobolevCutoff n).one_of_mem_closedBall (Metric.ball_subset_closedBall hn)).symm
  have hMain := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (hInt n).aestronglyMeasurable) hI.norm
    (fun n => .of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n x))
    (.of_forall fun x => by simpa only [one_mul] using (hχ x).mul_const (f x))
  have hEq (n : ℕ) : (∫ x, pairing (compactGaugeDirection c z p m Y n x) (U x) -
      sobolevCutoff n x * f x) = -(∫ x, sobolevCutoff n x * f x) := by
    rw [integral_sub (hCut n).1 (hInt n),
      show (∫ x, pairing (compactGaugeDirection c z p m Y n x) (U x)) = 0 from
        (hCut n).2, zero_sub]
  have hz := hError.congr hEq
  exact neg_eq_zero.mp (tendsto_nhds_unique hMain.neg hz)

end QG.Scalar.Fields
