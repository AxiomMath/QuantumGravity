import QG.Scalar.Geometry.MassVariation.MassRayActualValueJets
import QG.Scalar.Geometry.MassVariation.MassRayCentreValues
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Uniform jets of the actual ADM coefficient inputs and the resulting
continuation mass Hessian under joint auxiliary regularity. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration QG.Geometry

set_option maxHeartbeats 1200000

private abbrev AuxValues := AuxiliarySlot → ℝ

private def auxValueMap : AuxValues →L[ℝ] ValueCoordinates :=
  (ContinuousLinearMap.pi fun i : Axis => ContinuousLinearMap.pi fun j : Axis =>
    kr i j • (ContinuousLinearMap.proj (R := ℝ) (false, none) : AuxValues →L[ℝ] ℝ)).prod
      ((ContinuousLinearMap.proj (R := ℝ) (true, none) : AuxValues →L[ℝ] ℝ).prod
        (ContinuousLinearMap.pi fun i : Axis => ContinuousLinearMap.proj (R := ℝ) (true, some i)))

private def freeMetricValues (y : Amp) (x : Space3) : ValueCoordinates :=
  (fun i j => units.kappa * position y (tt i j) x, 0, 0)

private def flatMetricValues : ValueCoordinates := (fun i j => kr i j, 0, 0)

private theorem freeMetricValues_bounded {v : Amp} (hv : SmoothEnergy v) :
    ∃ M ≥ (0 : ℝ), ∀ x, ‖freeMetricValues v x‖ ≤ M := by
  obtain ⟨K, hK, h⟩ := pointwiseFields_xNorm_two
  have hS : 0 ≤ xNorm 2 v := Real.sqrt_nonneg _
  let M := ‖units.kappa‖ * (K * xNorm 2 v)
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (mul_nonneg hK.le hS)
  refine ⟨M, hM, fun x => ?_⟩
  simp only [freeMetricValues, Prod.norm_def, norm_zero, max_self, max_le_iff, hM, and_true]
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro j
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h v hv (tt i j) x)) (norm_nonneg _)
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _) |>.trans'
    (le_add_of_nonneg_right (norm_nonneg _))

private theorem values_affine {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    (solve : Amp → Aux) (t : ℝ) (x : Space3) :
    let p := y + t • v
    (baseDensityValues units p (solve p) x).coords =
      (flatMetricValues + freeMetricValues y x) + t • freeMetricValues v x +
        auxValueMap (fun q => auxiliarySlot (solve p) q x) := by
  intro p
  have hp (i j : Axis) : position p (tt i j) x =
      position y (tt i j) x + t * position v (tt i j) x := by
    have h := (massRay_freeField_affine (hy 2) (hv 2) t).1 (tt i j)
    simpa only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun h x
  refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext ?_ (funext fun i => ?_))
  · change (1 + (solve p).1.1 x) * kr i j + units.kappa * position p (tt i j) x =
      kr i j + units.kappa * position y (tt i j) x +
        t * (units.kappa * position v (tt i j) x) + kr i j * (solve p).1.1 x
    rw [hp]
    ring
  · change (solve p).2.1 x = 0 + 0 + t * 0 + (solve p).2.1 x
    ring
  · change (solve p).2.2 i x = 0 + 0 + t * 0 + (solve p).2.2 i x
    ring

/-- The actual ADM values have uniformly bounded first and second time
derivatives when the selected stationary chart is jointly C⁴. The free
metric is affine in the energy direction and the remaining value map
is a fixed continuous linear map on the auxiliary coordinates. -/
theorem onBranch_ADMValue_timeJets_bounded {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {I : Set ℝ} (hI : IsOpen I) (hnear : ∀ t ∈ I, xNorm 6 (y + t • v - y) < d)
    (hjoint : ∀ q : AuxiliarySlot, ContDiffOn ℝ 4 (fun p : ℝ × Space3 =>
      auxiliarySlot (solve (y + p.1 • v)) q p.2) (I ×ˢ (univ : Set Space3))) :
    let V (t : ℝ) (x : Space3) :=
      (baseDensityValues units (y + t • v) (solve (y + t • v)) x).coords
    ∃ M ≥ (0 : ℝ), ∀ t ∈ I, ∀ x,
      ContDiffAt ℝ 2 (V · x) t ∧ ‖deriv (V · x) t‖ ≤ M ∧
        ‖deriv (deriv (V · x)) t‖ ≤ M := by
  intro V
  classical
  let F (t : ℝ) (x : Space3) (q : AuxiliarySlot) := auxiliarySlot (solve (y+t • v)) q x
  have hbound (q : AuxiliarySlot) : ∃ L ≥ (0 : ℝ), ∀ t ∈ I, ∀ x,
      ‖deriv (fun s => F s x q) t‖ ≤ L ∧ ‖deriv (deriv (fun s => F s x q)) t‖ ≤ L := by
    obtain ⟨i, rfl⟩ := coordinateSlot_surjective q
    exact onBranch_auxValue_timeJets_bounded h hy hv hn hI hnear i (hjoint _)
  choose L hL hbound using hbound
  let Ltot := ∑ q : AuxiliarySlot, L q
  have hLtot : 0 ≤ Ltot := Finset.sum_nonneg fun q _ => hL q
  obtain ⟨M₀, hM₀, hfree⟩ := freeMetricValues_bounded hv
  let M := M₀ + ‖auxValueMap‖ * Ltot
  have hM : 0 ≤ M := add_nonneg hM₀ (mul_nonneg (norm_nonneg _) hLtot)
  refine ⟨M, hM, fun t ht x => ?_⟩
  let G (τ : ℝ) (q : AuxiliarySlot) := deriv (fun s => F s x q) τ
  let J (τ : ℝ) (q : AuxiliarySlot) := deriv (deriv (fun s => F s x q)) τ
  have hslot (q : AuxiliarySlot) (τ : ℝ) (hτ : τ ∈ I) :
      ContDiffAt ℝ 2 (fun s => F s x q) τ := by
    let E (s : ℝ) : ℝ × Space3 := (s,x)
    have hE : ContDiffAt ℝ 2 E τ := (contDiff_id.prodMk contDiff_const).contDiffAt
    have hU : IsOpen (I ×ˢ (univ : Set Space3)) := hI.prod isOpen_univ
    have hAt := ((hjoint q).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt
      (hU.mem_nhds (x := (τ,x)) ⟨hτ, mem_univ x⟩)
    simpa only [Function.comp_def, E, F] using hAt.comp τ hE
  have hF (τ : ℝ) (hτ : τ ∈ I) : HasDerivAt (F · x) (G τ) τ :=
    hasDerivAt_pi.mpr fun q => ((hslot q τ hτ).differentiableAt (by norm_num)).hasDerivAt
  have hG (τ : ℝ) (hτ : τ ∈ I) : HasDerivAt G (J τ) τ :=
    hasDerivAt_pi.mpr fun q =>
      ((hslot q τ hτ).derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hcont : ContDiffAt ℝ 2 (F · x) t := contDiffAt_pi.mpr fun q => hslot q t ht
  have hvEq (s : ℝ) : V s x = (flatMetricValues + freeMetricValues y x) +
      s • freeMetricValues v x + auxValueMap (F s x) := values_affine hy hv solve s x
  have hV : ContDiffAt ℝ 2 (V · x) t := by
    simp_rw [hvEq]
    have haux : ContDiffAt ℝ 2 (fun s => auxValueMap (F s x)) t := by
      simpa only [Function.comp_def] using
        (auxValueMap.contDiff.contDiffAt (x := F t x)).comp t hcont
    exact (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add haux
  have hder (τ : ℝ) (hτ : τ ∈ I) : deriv (V · x) τ = freeMetricValues v x + auxValueMap (G τ) := by
    simp_rw [hvEq]
    have ha := ((hasDerivAt_id' τ).smul_const (freeMetricValues v x)).const_add
      (flatMetricValues + freeMetricValues y x)
    have hb := auxValueMap.hasFDerivAt.comp_hasDerivAt τ (hF τ hτ)
    have hab := (ha.add hb).deriv
    change deriv (fun s => (flatMetricValues + freeMetricValues y x) +
      s • freeMetricValues v x + auxValueMap (F s x)) τ =
      (1 : ℝ) • freeMetricValues v x + auxValueMap (G τ) at hab
    simpa only [one_smul] using hab
  have hder₂ : deriv (deriv (V · x)) t = auxValueMap (J t) := by
    have hnearD : deriv (V · x) =ᶠ[𝓝 t] fun s => freeMetricValues v x + auxValueMap (G s) :=
      mem_of_superset (hI.mem_nhds ht) fun s hs => hder s hs
    have ha := (auxValueMap.hasFDerivAt.comp_hasDerivAt t (hG t ht)).const_add (freeMetricValues v x)
    exact hnearD.deriv_eq.trans ha.deriv
  have hGnorm : ‖G t‖ ≤ Ltot := (pi_norm_le_iff_of_nonneg hLtot).2
    fun q => ((hbound q t ht x).1).trans (Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ q))
  have hJnorm : ‖J t‖ ≤ Ltot := (pi_norm_le_iff_of_nonneg hLtot).2
    fun q => ((hbound q t ht x).2).trans (Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ q))
  refine ⟨hV, ?_, ?_⟩
  · rw [hder t ht]
    exact (norm_add_le _ _).trans (add_le_add (hfree x)
      ((auxValueMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hGnorm (norm_nonneg _))))
  · rw [hder₂]
    exact (auxValueMap.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hJnorm (norm_nonneg _)).trans
      (le_add_of_nonneg_left hM₀))


/-- On compact continuation date sets, the true action Hessians for all
directions of the actual finite covariance decompositions follow from
joint C⁴ of the selected auxiliary lift on their normalized signed rays.
The previous separate value-jet assumptions are supplied by the chart. -/
theorem continuation_finite_covariance_hessians_of_joint_lift
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hjoint : ∀ a ∈ K, ∀ n, ∀ i : Fin (D a n).size,
      let v := normalizedCovariance ((D a n).dir i)
      let y := A.y a
      let solve := A.solve a
      ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
        ContDiffOn ℝ 4 (fun p : ℝ × Space3 => auxiliarySlot (solve (packet y v p.1)) q p.2)
          (Metric.ball 0 ρ ×ˢ (univ : Set Space3))) :
    ∃ d > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∀ n, ∀ i : Fin (D a n).size,
        let v := (D a n).dir i
        let F := fun t => Energy.action units (packet (A.y a) v t) 0
          (A.solve a (packet (A.y a) v t))
        ContDiffAt ℝ 2 F 0 ∧
        iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨B, hB⟩, _⟩ := A.moves K hK
  apply continuation_finite_covariance_hessians_of_valueJets A hK D
  intro a ha n i
  let v := normalizedCovariance ((D a n).dir i)
  let w := toEnergy units v
  have hv : SmoothEnergy (toEnergy units ((D a n).dir i)) := ((D a n).regular i).2
  have hw : SmoothEnergy w := normalizedCovariance_smooth hv
  have hn : xNorm 6 w ≤ 1 := normalizedCovariance_xNorm hv
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  obtain ⟨ρ, hρ, hJ⟩ := hjoint a ha n i
  let r := min d ρ
  have hr : 0 < r := lt_min hd hρ
  have hsub : Metric.ball (0 : ℝ) r ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball (min_le_right _ _)
  have hnear (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) r) : xNorm 6 (A.y a + t • w - A.y a) < d := by
    rw [add_comm (A.y a), add_sub_cancel_right, xNorm_smul t (hw 6)]
    have ht' : |t| < r := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    calc
      |t| * xNorm 6 w ≤ |t| * 1 := mul_le_mul_of_nonneg_left hn (abs_nonneg t)
      _ = |t| := mul_one _
      _ < r := ht'
      _ ≤ d := min_le_left _ _
  have hJ' (q : AuxiliarySlot) : ContDiffOn ℝ 4 (fun p : ℝ × Space3 =>
      auxiliarySlot (A.solve a (packet (A.y a) v p.1)) q p.2)
      (Metric.ball (0 : ℝ) r ×ˢ (univ : Set Space3)) :=
    (hJ q).mono (prod_mono hsub (fun _ hx => hx))
  obtain ⟨M, hM, hvjets⟩ := onBranch_ADMValue_timeJets_bounded (hB a (hKI ha)) hy hw hn
    Metric.isOpen_ball hnear hJ'
  exact ⟨r, hr, M, hM, hJ', hvjets⟩


end QG.Scalar.Geometry.Dirichlet
