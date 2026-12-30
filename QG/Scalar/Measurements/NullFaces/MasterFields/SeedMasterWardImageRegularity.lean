import QG.Scalar.Fields.Peierls.WaitAffineRegularity
import QG.Scalar.Fields.Peierls.WaitEulerVariation
import QG.Scalar.Fields.Slices.ReducedWaveBackgroundGerm
import QG.Scalar.Fields.Slices.SliceCovariantAuxiliary

/-! Local smoothness and support of the original affine Euler variation. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields
open QG.Scalar.Geometry.ADM (traceAdjust)
open private parameterCoordinate parameterCoordinate_smooth d4_eq_parameterCoordinate
  parameter_det_smooth parameter_inv_smooth parameter_connection_smooth
  from QG.Scalar.Fields.Peierls.WaitAffineRegularity
open private fieldEq_traceAdjust from QG.Scalar.Fields.Peierls.WaitEulerVariation
open private reducedGerm_ricci reducedGerm_d4 from QG.Scalar.Fields.Slices.ReducedWaveBackgroundGerm

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem parameter_box_smooth {U : Set (ℝ × Four)} (hU : IsOpen U)
    {G : ℝ × Four → Tensor} {Φ : ℝ × Four → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hD : ∀ z ∈ U, (G z).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Four => box (fun q => G (z.1,q))
      (fun q => Φ (z.1,q)) z.2) U := by
  have hjet (j : Index) := parameterCoordinate_smooth hU hΦ j
  have hsecond (i j : Index) := parameterCoordinate_smooth hU (hjet j) i
  have hconn (k i j : Index) := parameter_connection_smooth hU hG hD k i j
  have h := ContDiffOn.sum fun i (_ : i ∈ Finset.univ) =>
    ContDiffOn.sum fun j (_ : j ∈ Finset.univ) =>
      (parameter_inv_smooth hG hD i j).mul ((hsecond i j).sub
        (ContDiffOn.sum fun k (_ : k ∈ Finset.univ) => (hconn k i j).mul (hjet k)))
  refine h.congr fun z hz => ?_
  have hslice : ∀ᶠ q : Four in 𝓝 z.2, (z.1,q) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hz)
  have hD4 (j : Index) : (fun q => d4 (fun r => Φ (z.1,r)) j q) =ᶠ[𝓝 z.2]
      fun q => parameterCoordinate Φ j (z.1,q) :=
    hslice.mono fun _ hq => d4_eq_parameterCoordinate hU hΦ hq j
  have hD44 (i j : Index) : d4 (d4 (fun r => Φ (z.1,r)) j) i z.2 =
      parameterCoordinate (parameterCoordinate Φ j) i z := by
    exact (congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i))
      (hD4 j).fderiv_eq).trans (d4_eq_parameterCoordinate hU (hjet j) hz i)
  simp only [box, hD44, d4_eq_parameterCoordinate hU hΦ hz]

private theorem affineFieldEq_joint_smooth {c : Constants} {g m : Metric4} {φ ψ : Function4}
    {S : Set Four} (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) S)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ ψ S)
    {p : Four} (hp : p ∈ S) (hu : IsUnit (g p).det) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Four => fieldEq c (g + z.1 • m) (φ + z.1 • ψ) z.2)
      (0,p) := by
  let V : Set (ℝ × Four) := Prod.snd ⁻¹' S
  let G (z : ℝ × Four) := affineMetric g m z.1 z.2
  let Φ (z : ℝ × Four) := affineScalar φ ψ z.1 z.2
  have hV : IsOpen V := hS.preimage continuous_snd
  have hmaps : MapsTo Prod.snd V S := fun _ hz => hz
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun z => G z i j) V := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × Four => g z.2 i j + z.1 * m z.2 i j) V
    exact ((hg i j).comp contDiff_snd.contDiffOn hmaps).add
        (contDiff_fst.contDiffOn.mul ((hm i j).comp contDiff_snd.contDiffOn hmaps))
  have hΦ : ContDiffOn ℝ ∞ Φ V :=
    (hφ.comp contDiff_snd.contDiffOn hmaps).add
      (contDiff_fst.contDiffOn.mul (hψ.comp contDiff_snd.contDiffOn hmaps))
  let U := V ∩ (fun z => (G z).det) ⁻¹' {r : ℝ | r ≠ 0}
  have hU : IsOpen U := (parameter_det_smooth hG).continuousOn.isOpen_inter_preimage hV isOpen_ne
  have hUp : ((0 : ℝ), p) ∈ U := by
    refine ⟨hp, ?_⟩
    change (G (0,p)).det ≠ 0
    simpa only [G, affineMetric_zero] using hu.ne_zero
  have hGU (i j : Index) := (hG i j).mono (show U ⊆ V from inter_subset_left)
  have hΦU := hΦ.mono (show U ⊆ V from inter_subset_left)
  have hD (z : ℝ × Four) (hz : z ∈ U) : (G z).det ≠ 0 := hz.2
  have hI := parameter_inv_smooth hGU hD
  let F (z : ℝ × Four) := ricciScalarDefect c.gamma (affineMetric g m z.1) (affineScalar φ ψ z.1) z.2
  have hF (i j : Index) : ContDiffOn ℝ ∞ (fun z => F z i j) U :=
    parameter_ricciScalarDefect_smooth hU hGU hΦU hD c.gamma i j
  have hTr : ContDiffOn ℝ ∞ (fun z => contract (G z)⁻¹ (F z) / 2) U := by
    unfold contract
    exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hI i j).mul (hF i j)).div_const 2
  have hγ : c.gamma ≠ 0 := (show 0 < c.gamma from
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos) c.gravity).ne'
  have hT (i j : Index) : ContDiffOn ℝ ∞
      (fun z => ((-c.gamma⁻¹) • traceAdjust (G z) (F z)) i j) U := by
    simp only [traceAdjust, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    exact contDiffOn_const.mul ((hF i j).sub (hTr.mul (hGU i j)))
  have hR (i j : Index) : ContDiffOn ℝ ∞
      (fun z : ℝ × Four => (fieldEq c (g + z.1 • m) (φ + z.1 • ψ) z.2).1 i j) U := by
    have he (z : ℝ × Four) : (fieldEq c (g + z.1 • m) (φ + z.1 • ψ) z.2).1 =
        raise (G z) ((-c.gamma⁻¹) • traceAdjust (G z) (F z)) :=
      fieldEq_traceAdjust c _ _ _ hγ
    simp only [he, raise, Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ =>
      (ContDiffOn.sum fun l _ => (hI i l).mul (hT l k)).mul (hI k j)
  let el : (Index → Index → ℝ) ≃L[ℝ] Tensor :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hM : ContDiffAt ℝ ∞
      (fun z : ℝ × Four => (fieldEq c (g + z.1 • m) (φ + z.1 • ψ) z.2).1) (0,p) :=
    el.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (hR i j).contDiffAt (hU.mem_nhds hUp))
  exact hM.prodMk ((parameter_box_smooth hU hGU hΦU hD).contDiffAt (hU.mem_nhds hUp))

private theorem deriv_slice_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : ℝ × Four → A} {p : Four} (hF : ContDiffAt ℝ ∞ F (0,p)) :
    ContDiffAt ℝ ∞ (fun q => deriv (fun t => F (t,q)) 0) p := by
  let T : ℝ × Four := (1,0)
  have hX : ContDiffAt ℝ ∞ (fun q : Four => ((0 : ℝ),q)) p :=
    contDiffAt_const.prodMk contDiffAt_id
  have hSmooth : ContDiffAt ℝ ∞ (fun z => fderiv ℝ F z T) (0,p) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  refine (hSmooth.comp p hX).congr_of_eventuallyEq ?_
  have hF₁ : ContDiffAt ℝ 1 F (0,p) := hF.of_le (by simp)
  have hnear := hX.continuousAt.eventually (hF₁.eventually (by simp))
  filter_upwards [hnear] with q hq
  exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q))).deriv

/-- Both components of the full raised Euler variation are smooth on a regular open slab. -/
theorem seedMaster_eulerVariation_smoothAt {c : Constants} {g : Metric4} {φ : Function4}
    {v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ v.2 S)
    {p : Four} (hp : p ∈ S) (hu : IsUnit (g p).det) :
    ContDiffAt ℝ ∞ (covariantEulerVariation c g φ v).1 p ∧
      ContDiffAt ℝ ∞ (covariantEulerVariation c g φ v).2 p := by
  have h := deriv_slice_smooth (affineFieldEq_joint_smooth (c := c) hS hg hm hφ hψ hp hu)
  exact ⟨h.fst, h.snd⟩

private theorem fieldEq_germ {c : Constants} {g g' : Metric4} {φ φ' : Function4}
    {p : Four} (hg : g =ᶠ[𝓝 p] g') (hφ : φ =ᶠ[𝓝 p] φ') :
    fieldEq c g φ p = fieldEq c g' φ' p := by
  have hR : ricci g p = ricci g' p := Matrix.ext (reducedGerm_ricci hg)
  simp only [ScalarModel.fieldEq, ein, hR, hg.eq_of_nhds, stress, reducedGerm_d4 hφ,
    reducedGerm_box hg hφ]

/-- No derivative components lie outside the topological locus of the input variation. -/
theorem seedMaster_eulerVariation_locus {c : Constants} (g : Metric4) (φ : Function4)
    (v : Source) : locus (covariantEulerVariation c g φ v) ⊆ locus v := by
  let J := covariantEulerVariation c g φ v
  have hz (p : Four) (hp : p ∉ locus v) : (J.1 p, J.2 p) = 0 := by
    have hg : v.1 =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hp (Or.inl h))
    have hφ : v.2 =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hp (Or.inr h))
    have he (t : ℝ) : fieldEq c (g + t • v.1) (φ + t • v.2) p = fieldEq c g φ p :=
      fieldEq_germ (hg.mono fun q hq => by simp [hq])
        (hφ.mono fun q hq => by simp [hq])
    change deriv (fun t => fieldEq c (g + t • v.1) (φ + t • v.2) p) 0 = 0
    simp only [he]
    exact (hasDerivAt_const (0 : ℝ) (fieldEq c g φ p)).deriv
  have hc : IsClosed (locus v) := isClosed_closure.union isClosed_closure
  apply union_subset
  · refine closure_minimal (fun p hp => ?_) hc
    by_contra h
    exact hp (congrArg Prod.fst (hz p h))
  · refine closure_minimal (fun p hp => ?_) hc
    by_contra h
    exact hp (congrArg Prod.snd (hz p h))

end QG.Scalar.Measurements.Stations
