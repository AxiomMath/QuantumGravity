import QG.Scalar.Geometry.MassVariation.MassRayRepresentativeCalculus
import QG.Scalar.Geometry.Dirichlet.ScalarApprox

/-! Recover native order-six representatives of the selected time jets
from their spatial Dirichlet regularity and the actual branch norm. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Approximation QG.Canonical QG.Canonical.BH.Calibration

open private exists_cutoff_of_memLp from QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff
open private piLp_norm_le_sum from QG.Scalar.Geometry.Dirichlet.AuxInputRecovery

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 550000

private theorem scalarJets_coordinate_any (s : ℕ) (g : Test) (a : Orders s) (i j : Axis) :
    scalarJets s g a (i, j) =
      if j = 0 then (testDerivatives (i :: List.ofFn a.2) g).toLp 2 volume else 0 := by
  rw [scalarJets_apply]
  change scalarL2 ((if j = 0 then testD i else 0) (testDerivatives (List.ofFn a.2) g)) = _
  by_cases h : j = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · simp [h]

/-- Smooth Dirichlet representatives with L² derivatives through order
`s+3` belong to the order-`s+2` gradient completion. -/
theorem exists_dirichletValue_of_spatial_jets (s : ℕ) (f : Function3)
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (h6 : MemLp f 6 volume) {C : ℝ} (hC : 0 ≤ C)
    (h2 : ∀ l : List Axis, 0 < l.length → l.length ≤ s+3 →
      MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ C) :
    ∃ u : ScalarCompletion (s+2), ‖u‖ ≤ (Fintype.card (Orders (s+2)) : ℝ) *
      (Fintype.card (Axis × Axis) : ℝ) * C ∧ ∀ x, dirichletValue s u x = f x := by
  classical
  obtain ⟨g, hlim, hloc⟩ := exists_cutoff_of_memLp (s+3) f hf (Or.inr h6)
    (fun l hl hls => (h2 l hl hls).1)
  let L (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ s+3) : RealL2 :=
    (h2 l h₀ hl).1.toLp (spatialDerivative f l)
  have hL (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ s+3) :
      Tendsto (fun n => (testDerivatives l (g n)).toLp 2 volume) atTop (𝓝 (L l h₀ hl)) :=
    tendsto_cutoffDerivative (h2 l h₀ hl).1 (hlim l (Or.inl h₀) hl)
  let J : Jets (s+2) := WithLp.toLp 2 fun a : Orders (s+2) => WithLp.toLp 2 fun ij : Axis × Axis =>
    if ij.2 = 0 then L (ij.1 :: List.ofFn a.2) (by simp) (by
      simp only [List.length_cons, List.length_ofFn]
      have := a.1.isLt
      omega) else 0
  have hJ : Tendsto (fun n => scalarJets (s+2) (g n)) atTop (𝓝 J) := by
    apply (PiLp.homeomorph 2 (fun _ : Orders (s+2) => TensorL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro a
    apply (PiLp.homeomorph 2 (fun _ : Axis × Axis => RealL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    rintro ⟨i,j⟩
    have h₀ : 0 < (i :: List.ofFn a.2).length := by simp
    have hl : (i :: List.ofFn a.2).length ≤ s+3 := by
      simp only [List.length_cons, List.length_ofFn]
      have := a.1.isLt
      omega
    change Tendsto (fun n => scalarJets (s+2) (g n) a (i,j)) atTop
      (𝓝 (if j = 0 then L (i :: List.ofFn a.2) h₀ hl else 0))
    simp only [scalarJets_coordinate_any]
    by_cases h : j = 0
    · simpa only [ite_eq_left h] using hL (i :: List.ofFn a.2) h₀ hl
    · simpa only [ite_eq_right h] using tendsto_const_nhds (x := (0 : RealL2))
  have hmem : J ∈ scalarSpace (s+2) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hJ
      (.of_forall fun n => Submodule.le_topologicalClosure _ ⟨g n, rfl⟩)
  let u : ScalarCompletion (s+2) := ⟨J, hmem⟩
  have hu : Tendsto (fun n => includeScalar (s+2) (g n)) atTop (𝓝 u) :=
    Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr hJ
  refine ⟨u, ?_, fun x => ?_⟩
  · change ‖J‖ ≤ _
    have hb (a : Orders (s+2)) (ij : Axis × Axis) : ‖J a ij‖ ≤ C := by
      have h₀ : 0 < (ij.1 :: List.ofFn a.2).length := by simp
      have hl : (ij.1 :: List.ofFn a.2).length ≤ s+3 := by
        simp only [List.length_cons, List.length_ofFn]
        have := a.1.isLt
        omega
      change ‖(if ij.2 = 0 then L (ij.1 :: List.ofFn a.2) h₀ hl else 0)‖ ≤ C
      split
      · dsimp only [L]
        rw [Lp.norm_toLp]
        exact (h2 (ij.1 :: List.ofFn a.2) h₀ hl).2
      · simpa only [norm_zero] using hC
    calc
      ‖J‖ ≤ ∑ a : Orders (s+2), ‖J a‖ := piLp_norm_le_sum J
      _ ≤ ∑ a : Orders (s+2), ∑ _ : Axis × Axis, C := by
        apply Finset.sum_le_sum
        intro a _
        exact (piLp_norm_le_sum (J a)).trans (Finset.sum_le_sum fun i _ => hb a i)
      _ = _ := by simp [mul_assoc]
  · have cx : Continuous (fun u : ScalarCompletion (s+2) => dirichletValue s u x) :=
      (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp (dirichletValue s).continuous
    apply tendsto_nhds_unique (cx.continuousAt.tendsto.comp hu)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hloc x] with n hn
    exact hn.eq_of_nhds.symm.trans ((congrFun (dirichletValue_test s (g n)) x).symm)

private theorem ordered_spatialDerivative_le_constraintsNorm {a : Aux} {f : Function3}
    (hf : f ∈ auxFields a) (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ 7) :
    eLpNorm (spatialDerivative f l) 2 volume ≤ constraintsNorm 6 a := by
  induction l using List.reverseRecOn with
  | nil => simp at h₀
  | append_singleton l i _ =>
    let w : Fin l.length → Axis := l.get
    let term (n : ℕ) (b : Fin n → Axis) (j : Axis) : ℝ≥0∞ :=
      ((auxFields a).map (fun u => eLpNorm
        (spatialDerivative (partialD u j) (List.ofFn b)) 2 volume)).sum
    have he : spatialDerivative f (l ++ [i]) =
        spatialDerivative (partialD f i) (List.ofFn w) := by
      rw [List.ofFn_get]
      simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
    have hlen : l.length ∈ Finset.range 7 := by
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at hl
      exact Finset.mem_range.mpr (by omega)
    rw [he]
    calc
      _ ≤ term l.length w i := List.le_sum_of_mem (List.mem_map.mpr ⟨f, hf, rfl⟩)
      _ ≤ ∑ j, term l.length w j := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
      _ ≤ ∑ b : Fin l.length → Axis, ∑ j, term l.length b j :=
        Finset.single_le_sum (f := fun b : Fin l.length → Axis => ∑ j, term l.length b j)
          (fun _ _ => zero_le) (Finset.mem_univ w)
      _ ≤ constraintsNorm 6 a :=
        Finset.single_le_sum (f := fun n => ∑ b : Fin n → Axis, ∑ j, term n b j)
          (fun _ _ => zero_le) hlen

private theorem onBranch_full_spatial_jet_bound {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {t : ℝ} (hnear : xNorm 6 (y + t • v - y) < d) (k : ℕ) (q : AuxiliarySlot)
    {l : List Axis} (h₀ : 0 < l.length) (hl : l.length ≤ 7) :
    let J := auxiliarySlot (parameterJetAux (fun s => solve (y + s • v)) k t) q
    MemLp (spatialDerivative J l) 2 volume ∧ lpNorm (spatialDerivative J l) 2 volume ≤ max (B k) 0 := by
  intro J
  let u := y + t • v
  have hu : SmoothEnergy u := fun m => x_add (hy m) (x_smul t (hv m))
  have hb := (hbranch.2 u hu hnear).2.2 v hv hn k
  have hJ : parameterJetAux (fun s => solve (y + s • v)) k t =
      jetAux (fun s => solve (u + s • v)) k := by
    unfold parameterJetAux
    simp only [u, add_smul, add_assoc]
  have hcoord := ordered_spatialDerivative_le_constraintsNorm
    (auxiliarySlot_mem (parameterJetAux (fun s => solve (y + s • v)) k t) q) l h₀ hl
  dsimp only [J]
  rw [hJ] at hcoord ⊢
  have he := hcoord.trans hb.2
  have hm : MemLp (spatialDerivative (auxiliarySlot (jetAux (fun s => solve (u + s • v)) k) q) l) 2 volume :=
    he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm, ?_⟩
  simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal'] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top he

/-- Spatial smoothness and Dirichlet L⁶ membership of the first five
pointwise time jets suffice for joint C⁴ on the normalized selected ray.
The order-six chart supplies every required L² norm. -/
theorem onBranch_joint_auxiliary_ray_of_spatial_jet_regularity
    {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {I : Set ℝ} (hoI : IsOpen I) (hcI : Convex ℝ I)
    (hnear : ∀ t ∈ I, xNorm 6 (y + t • v - y) < d) (q : AuxiliarySlot)
    (hreg : ∀ k, 1 ≤ k → k ≤ 5 → ∀ t ∈ I,
      let J := auxiliarySlot (parameterJetAux (fun s => solve (y + s • v)) k t) q
      (∀ m : ℕ, ContDiff ℝ m J) ∧ MemLp J 6 volume) :
    ContDiffOn ℝ 4 (fun p : ℝ × Space3 => auxiliarySlot (solve (y + p.1 • v)) q p.2)
      (I ×ˢ (univ : Set Space3)) := by
  apply onBranch_joint_auxiliary_ray_of_bounded_representatives hbranch hy hv hoI hcI hnear q
  intro k hk
  let C := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * max (B k) 0
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_max_right _ _)
  refine ⟨C, hC, fun t ht => ?_⟩
  let J := auxiliarySlot (parameterJetAux (fun s => solve (y + s • v)) k t) q
  have hJ : (∀ m : ℕ, ContDiff ℝ m J) ∧ MemLp J 6 volume := by
    by_cases h : k = 0
    · have hu : SmoothEnergy (y + t • v) := fun m => x_add (hy m) (x_smul t (hv m))
      have hstat := (hbranch.2 _ hu (hnear t ht)).1
      have hm := auxiliarySlot_mem (solve (y + t • v)) q
      have he : J = auxiliarySlot (solve (y + t • v)) q :=
        funext fun x => by simp only [J, h, parameterJetAux_apply, iteratedDeriv_zero]
      rw [he]
      exact ⟨(hstat.regular _ hm).1, hstat.dirichlet _ hm⟩
    · exact hreg k (by omega) hk t ht
  obtain ⟨u, hu, he⟩ := exists_dirichletValue_of_spatial_jets 4 J hJ.1 hJ.2
    (le_max_right _ _) (fun l hl hl' =>
      onBranch_full_spatial_jet_bound hbranch hy hv hn (hnear t ht) k q hl hl')
  exact ⟨u, hu, he⟩


/-- On each normalized selected ray, spatial smoothness and Dirichlet
L⁶ membership of the first five time jets supply the true action Hessian
in the original covariance direction. -/
theorem continuation_finite_covariance_hessians_of_spatial_jet_regularity
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hreg : ∀ a ∈ K, ∀ n, ∀ i : Fin (D a n).size,
      let v := normalizedCovariance ((D a n).dir i)
      ∃ ρ > (0 : ℝ), ∀ k, 1 ≤ k → k ≤ 5 → ∀ t ∈ Metric.ball 0 ρ,
        ∀ q : AuxiliarySlot,
          let Z := auxiliarySlot (parameterJetAux (fun s => A.solve a (packet (A.y a) v s)) k t) q
          (∀ m : ℕ, ContDiff ℝ m Z) ∧ MemLp Z 6 volume) :
    ∃ d > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∀ n, ∀ i : Fin (D a n).size,
        let v := (D a n).dir i
        let F := fun t => Energy.action units (packet (A.y a) v t) 0
          (A.solve a (packet (A.y a) v t))
        ContDiffAt ℝ 2 F 0 ∧
        iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨B, hB⟩, _⟩ := A.moves K hK
  apply continuation_finite_covariance_hessians_of_joint_lift A hK D
  intro a ha n i
  let v := normalizedCovariance ((D a n).dir i)
  let w := toEnergy units v
  have hv : SmoothEnergy (toEnergy units ((D a n).dir i)) := ((D a n).regular i).2
  have hw : SmoothEnergy w := normalizedCovariance_smooth hv
  have hn : xNorm 6 w ≤ 1 := normalizedCovariance_xNorm hv
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  obtain ⟨ρ, hρ, hJ⟩ := hreg a ha n i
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
  refine ⟨r, hr, fun q => ?_⟩
  exact onBranch_joint_auxiliary_ray_of_spatial_jet_regularity (hB a (hKI ha)) hy hw hn
    Metric.isOpen_ball (convex_ball _ _) hnear q (fun k h₁ h₅ t ht => hJ k h₁ h₅ t (hsub ht) q)


end QG.Scalar.Geometry.Dirichlet
