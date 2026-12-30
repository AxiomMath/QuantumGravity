import QG.Scalar.Geometry.Radial.Evolution.RadialCompletedGenerator
import QG.Scalar.Geometry.MassVariation.MassRayMixed

/-! Each affine configuration rate is the gradient of one actual native time jet. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Geometry.Hamiltonian QG.Scalar.Fields
open private realInverseAngular from QG.Scalar.Geometry.Dirichlet.Plancherel
open private screen_mul_weight inverseAngular_weakDerivative_of_ae
  from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumWords

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem radial_selected_auxiliary_joint (hK : IsCompact K)
    (r : SelectedScalarDirection A K C) :
    ∃ ρ > (0 : ℝ), (∀ s ∈ ball 0 ρ, Energy.Stationary units (r.free s) 0 (r.aux s)) ∧
      ∀ q : AuxiliarySlot, ContDiffOn ℝ ∞
        (fun p : ℝ × Space3 => auxiliarySlot (r.aux p.1) q p.2) (ball 0 ρ ×ˢ univ) := by
  obtain ⟨_, _, _, _, _, _, hgraph⟩ := continuation_selected_stationary_first_variation A hK
  obtain ⟨_, Z, _, _, _, hZ₀, _, _, _, _, hgraph'⟩ := hgraph ⟨r.t,r.ht⟩
  obtain ⟨he, hZ, _, _⟩ := hgraph' r.w r.hw
  obtain ⟨_, _, B, hB⟩ := A.stationary K hK 6
  let G (s : ℝ) := Z (s • Canonical.BH.RegularFlow.coordinates 6 r.w)
  let a (s : ℝ) := strongRayAuxiliary (A.a r.t) (s,G s)
  have hG₀ : G 0 = 0 := by simp [G, hZ₀]
  have ha : ∀ᶠ s : ℝ in 𝓝 0, a s = r.aux s := he
  have hstat := (r.stationary hK).2
  have hweak : ∀ᶠ s : ℝ in 𝓝 0, ∀ d, ScalarModel.variation d →
      weakVariation units (r.free s) (a s) d = 0 := by
    filter_upwards [ha,hstat] with s hs h d hd
    rw [hs]
    obtain ⟨p,rfl⟩ := exists_testAux hd
    exact stationary_compact_weak_zero h (r.free_smooth s) p hd
  have hG : ContinuousAt G 0 := hZ.continuousAt
  obtain ⟨R,hR,hJ⟩ := continuation_stationary_germ_smooth_auxiliary A r.t
    (hB r.t r.ht).2.2.1 r.w r.hw G hG₀ hG hweak
  have hNear : ∀ᶠ s : ℝ in 𝓝 0, s ∈ ball 0 R ∧ a s = r.aux s ∧
      Energy.Stationary units (r.free s) 0 (r.aux s) :=
    (show ∀ᶠ s : ℝ in 𝓝 0, s ∈ ball 0 R from ball_mem_nhds 0 hR).and (ha.and hstat)
  obtain ⟨ρ,hρ,hSmall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨ρ,hρ,fun s hs => (hSmall s hs).2.2, fun q => ?_⟩
  refine ((hJ q).mono ?_).congr ?_
  · exact prod_mono (fun s hs => (hSmall s hs).1) (Subset.refl _)
  · intro p hp
    exact congrArg (fun a => auxiliarySlot a q p.2) (hSmall p.1 hp.1).2.1.symm

private theorem radial_selected_joint_configuration (hK : IsCompact K)
    (r : SelectedScalarDirection A K C) :
    ∃ ρ > (0 : ℝ), ∀ c : Component,
      ContDiffOn ℝ 3 (fun p : ℝ × Space3 =>
        match c with
        | .inl (i,j) => units.kappa⁻¹ * (r.gen p.1 p.2).metric i j
        | .inr _ => (r.gen p.1 p.2).phi) (ball 0 ρ ×ˢ univ) := by
  obtain ⟨ρ,hρ,hSta,hAux⟩ := radial_selected_auxiliary_joint hK r
  let I : Set ℝ := ball 0 ρ
  let U : Set (ℝ × Space3) := I ×ˢ univ
  have hI : IsOpen I := isOpen_ball
  have hFree (b : Bool) (c : Component) (n : ℕ) : ContDiffOn ℝ n
      (fun p : ℝ × Space3 => if b then position (r.free p.1) c p.2
        else velocity (r.free p.1) c p.2) U := by
    have hy := (A.lift r.t).2.1
    have hAffine (s : ℝ) := massRay_freeField_affine (hy 2) (r.hw 2) s
    cases b with
    | false =>
      have he : (fun p : ℝ × Space3 => velocity (r.free p.1) c p.2) =
          fun p => velocity (A.y r.t) c p.2 + p.1 * velocity r.w c p.2 := by
        funext p
        exact congrFun ((hAffine p.1).2 c) p.2
      change ContDiffOn ℝ n (fun p : ℝ × Space3 => velocity (r.free p.1) c p.2) U
      rw [he]
      exact (((velocity_smooth_order hy c n).comp contDiff_snd).add
        (contDiff_fst.mul ((velocity_smooth_order r.hw c n).comp contDiff_snd))).contDiffOn
    | true =>
      have he : (fun p : ℝ × Space3 => position (r.free p.1) c p.2) =
          fun p => position (A.y r.t) c p.2 + p.1 * position r.w c p.2 := by
        funext p
        exact congrFun ((hAffine p.1).1 c) p.2
      change ContDiffOn ℝ n (fun p : ℝ × Space3 => position (r.free p.1) c p.2) U
      rw [he]
      exact (((position_smooth_order hy c n).comp contDiff_snd).add
        (contDiff_fst.mul ((position_smooth_order r.hw c n).comp contDiff_snd))).contDiffOn
  have hPos (c : Component) (n : ℕ) : ContDiffOn ℝ n
      (fun p : ℝ × Space3 => position (r.free p.1) c p.2) U := hFree true c n
  have hVel (c : Component) (n : ℕ) : ContDiffOn ℝ n
      (fun p : ℝ × Space3 => velocity (r.free p.1) c p.2) U := hFree false c n
  have hAux' (q : AuxiliarySlot) (n : ℕ) : ContDiffOn ℝ n
      (fun p : ℝ × Space3 => auxiliarySlot (r.aux p.1) q p.2) U :=
    (hAux q).of_le (by simp)
  have hM (i j : Axis) (n : ℕ) : ContDiffOn ℝ n
      (fun p : ℝ × Space3 => r.metric p.1 p.2 i j) U := by
    change ContDiffOn ℝ n (fun p : ℝ × Space3 =>
      (1 + auxiliarySlot (r.aux p.1) (false,none) p.2) * kr i j +
        units.kappa * position (r.free p.1) (tt i j) p.2) U
    exact ((contDiffOn_const.add (hAux' _ n)).mul contDiffOn_const).add
      (contDiffOn_const.mul (hPos _ n))
  have hM' (i j : Axis) (k : Axis) : ContDiffOn ℝ 3
      (fun p : ℝ × Space3 => entryD (r.metric p.1) k i j p.2) U :=
    contDiffOn_partialD_of_joint hI (hM i j 4) k
  have hA (q : AuxiliarySlot) (k : Axis) : ContDiffOn ℝ 3
      (fun p : ℝ × Space3 => partialD (auxiliarySlot (r.aux p.1) q) k p.2) U :=
    contDiffOn_partialD_of_joint hI (hAux' q 4) k
  have hP (i j : Axis) : ContDiffOn ℝ 3 (fun p : ℝ × Space3 => r.momentum p.1 p.2 i j) U := by
    change ContDiffOn ℝ 3 (fun p : ℝ × Space3 => velocity (r.free p.1) (tt i j) p.2 / units.kappa +
      partialD (auxiliarySlot (r.aux p.1) (false,some j)) i p.2 +
      partialD (auxiliarySlot (r.aux p.1) (false,some i)) j p.2 -
      (2 / 3 * kr i j) * ∑ k, partialD (auxiliarySlot (r.aux p.1) (false,some k)) k p.2) U
    exact ((((hVel (tt i j) 3).div_const units.kappa).add (hA (false,some j) i)).add
      (hA (false,some i) j)).sub (contDiffOn_const.mul (ContDiffOn.sum fun k _ => hA (false,some k) k))
  have hDet : ContDiffOn ℝ 3 (fun p : ℝ × Space3 => (r.metric p.1 p.2).det) U := by
    simp only [Matrix.det_apply]
    exact ContDiffOn.sum fun σ _ => (contDiffOn_prod fun i _ => hM (σ i) i 3).const_smul (Equiv.Perm.sign σ)
  have hPosDet (p : ℝ × Space3) (hp : p ∈ U) : 0 < (r.metric p.1 p.2).det :=
    ((Energy.regularPoint_of_stationary (hSta p.1 hp.1) (r.free_smooth p.1)).positive p.2).det_pos
  have hRoot : ContDiffOn ℝ 3 (fun p : ℝ × Space3 => Real.sqrt (r.metric p.1 p.2).det) U :=
    hDet.sqrt (fun p hp => (hPosDet p hp).ne')
  have hRoot₀ (p : ℝ × Space3) (hp : p ∈ U) : Real.sqrt (r.metric p.1 p.2).det ≠ 0 :=
    (Real.sqrt_pos.mpr (hPosDet p hp)).ne'
  have hN : ContDiffOn ℝ 3 (fun p : ℝ × Space3 => r.lapse p.1 p.2) U :=
    contDiffOn_const.add (hAux' (true,none) 3)
  have hV (i : Axis) : ContDiffOn ℝ 3 (fun p : ℝ × Space3 => r.shift p.1 i p.2) U := hAux' _ 3
  refine ⟨ρ,hρ,fun c => ?_⟩
  rcases c with ⟨i,j⟩ | ⟨⟩
  · simp only [generator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Hamiltonian.speed, Matrix.sub_apply,
      Matrix.mul_apply, dot3, metricLie, lieMetric, Matrix.of_apply]
    exact contDiffOn_const.mul ((hN.mul ((contDiffOn_const.div hRoot hRoot₀).mul
      ((ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ => (hM i l 3).mul (hP l k)).mul
        (hM k j 3)).sub (((ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
          (hM k l 3).mul (hP k l)).div_const _).mul (hM i j 3))))).add
      (ContDiffOn.sum fun k _ => (((hV k).mul (hM' i j k)).add
        ((hM k j 3).mul (hA (true,some k) i))).add ((hM i k 3).mul (hA (true,some k) j))))
  · simp only [generator, Energy.data]
    exact (hN.mul ((hVel sc 3).div hRoot hRoot₀)).add (ContDiffOn.sum fun i _ =>
      (hV i).mul (contDiffOn_partialD_of_joint hI (hPos sc 4) i))

/-- The scalar and tensor configuration columns of the selected affine
ADM derivative are gradients of smooth physical functions. -/
theorem radial_selected_configuration_potential (hK : IsCompact K)
    (r : SelectedScalarDirection A K C) (c : Component) :
    ∃ V : Function3, ContDiff ℝ 2 V ∧ ∀ a x,
      HasDerivAt (fun s => partialD (fun z => match c with
        | .inl (i,j) => units.kappa⁻¹ * (r.gen s z).metric i j
        | .inr _ => (r.gen s z).phi) a x) (partialD V a x) 0 := by
  obtain ⟨ρ,hρ,hJ⟩ := radial_selected_joint_configuration hK r
  let F (p : ℝ × Space3) := match c with
    | .inl (i,j) => units.kappa⁻¹ * (r.gen p.1 p.2).metric i j
    | .inr _ => (r.gen p.1 p.2).phi
  let V (x : Space3) := deriv (fun s => F (s,x)) 0
  have hD : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => deriv (fun s => F (s,p.2)) p.1)
      (ball (0 : ℝ) ρ ×ˢ (univ : Set Space3)) := by
    simpa only [F, iteratedDeriv_one, Nat.cast_ofNat] using
      contDiffOn_iterated_timeDeriv_of_joint isOpen_ball (n := 2) (k := 1) (hJ c)
  refine ⟨V, ?_, fun a x => ?_⟩
  · apply contDiffOn_univ.mp
    exact hD.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x _ => ⟨mem_ball_self hρ,mem_univ x⟩)
  · rcases c with ⟨i,j⟩ | ⟨⟩
    · exact hasDerivAt_partialD_of_joint_contDiff isOpen_ball ((hJ (.inl (i,j))).of_le (by norm_num))
        (mem_ball_self hρ) x a
    · exact hasDerivAt_partialD_of_joint_contDiff isOpen_ball ((hJ sc).of_le (by norm_num))
        (mem_ball_self hρ) x a

/-- Before screening, one spatial derivative of each actual tensor
configuration-gradient row is in Lebesgue L². After screening the
existing full-price theorem supplies the ordered words through six. -/
theorem radial_selected_tensor_gradient_native (hK : IsCompact K) (hC : 0 ≤ C)
    (r : SelectedScalarDirection A K C) (a : Axis) :
    ∃ N : Metric3, (∀ i j, SpatialLpJets 2 1 (fun x => N x i j)) ∧
      ∀ i j x, HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x)
        (N x i j) 0 := by
  obtain ⟨_,_,X,hX,hDX,_⟩ := radial_tensor_metric_gradient_screened_price (A := A) hK hC a
  obtain ⟨_,_,hShift⟩ := SelectedScalarDirection.tangent_shift_spectrum_priced (A := A) hK hC
  obtain ⟨_,_,hStrain,_⟩ := hShift r
  obtain ⟨B,_,hBase⟩ := SelectedScalarDirection.centre_word_price (A := A) hK
  have hCoeff := (hBase r.t r.ht (false,none) [] (by simp)).1
  have hTop : SpatialLpJets ∞ 2 (auxiliarySlot (A.a r.t) (false,none)) :=
    ⟨hCoeff.smooth, fun l hl => memLp_top_of_bound
      (spatial_smooth hCoeff.smooth l 0).continuous.aestronglyMeasurable B (.of_forall (hCoeff.bound l (hl.trans (by decide))))⟩
  have hConf : SpatialLpJets ∞ 2 r.frozenConformal :=
    (SpatialLpJets.constant 2 1).add hTop
  let N : Metric3 := fun x => Matrix.of fun i j =>
    X r (i,j) x + units.kappa⁻¹ * partialD (r.frozenConformal * r.tangentShiftStrain i j) a x
  refine ⟨N, fun i j => ?_, hDX r⟩
  obtain ⟨H,_,_⟩ := hStrain i j
  exact ((hX r (i,j)).lower (by decide)).add
    (((hConf.mulLeft (H.lower (by decide : 2 ≤ 6))).diff a).scale units.kappa⁻¹)

private theorem radial_projected_gradient_curl {N : Axis → Metric3}
    (hN : ∀ a i j, SpatialLpJets 2 1 (fun x => N a x i j))
    (hCurl : ∀ a b i j,
      partialD (fun x => N b x i j) a = partialD (fun x => N a x i j) b) :
    ∀ a b i j (q : Test),
      ⟪scalarL2 (testD a q), spatialTT.starProjection
        (spatialTensorL2 (N b) (fun i j => (hN b i j).value)) (i,j)⟫_ℝ =
      ⟪scalarL2 (testD b q), spatialTT.starProjection
        (spatialTensorL2 (N a) (fun i j => (hN a i j).value)) (i,j)⟫_ℝ := by
  let U (a : Axis) := spatialTensorL2 (N a) (fun i j => (hN a i j).value)
  let D (a b : Axis) := spatialTensorL2
    (fun x => Matrix.of fun i j => partialD (fun y => N b y i j) a x)
    (fun i j => ((hN b i j).diff a).value)
  let Fourier (T : TensorL2) : Amp := fun k =>
    Sum.elim (fun ij : Axis × Axis => angularFourierL2 (T ij) k) (fun _ => 0)
  have hDE (a b : Axis) : D a b = D b a := by
    ext ⟨i,j⟩ : 1
    change D a b (i,j) = D b a (i,j)
    apply Lp.ext
    filter_upwards [spatialTensorL2_ae (fun i j => ((hN b i j).diff a).value) i j,
      spatialTensorL2_ae (fun i j => ((hN a i j).diff b).value) i j] with x hx hy
    exact hx.trans ((congrFun (hCurl a b i j) x).trans hy.symm)
  have hFreq (a b : Axis) : ∀ᵐ k ∂volume, Fourier (D a b) k = fun c =>
      derivWeight a (fun k => Fourier (U b) k c) k := by
    have hEntry (i j : Axis) : (fun k => Fourier (D a b) k (tt i j)) =ᵐ[volume]
        derivWeight a (fun k => Fourier (U b) k (tt i j)) := by
      filter_upwards [angularFourierL2_partialD (hN b i j) a] with k hk
      change angularFourierL2 (((hN b i j).diff a).value.toLp _) k =
        ((k a : ℂ) * Complex.I) * angularFourierL2 ((hN b i j).value.toLp _) k
      exact hk.trans (by rw [mul_comm Complex.I])
    filter_upwards [eventually_all.mpr (fun i : Axis => eventually_all.mpr (hEntry i))] with k hk
    funext c
    rcases c with ⟨i,j⟩ | ⟨⟩
    · exact hk i j
    · simp [Fourier, derivWeight]
  have hWeak (a b i j : Axis) (q : Test) :
      ⟪scalarL2 q, spatialTT.starProjection (D a b) (i,j)⟫_ℝ =
        -⟪scalarL2 (testD a q), spatialTT.starProjection (U b) (i,j)⟫_ℝ := by
    obtain ⟨hD,hDP⟩ := radial_physical_tt_projection (D a b) (v := Fourier (D a b))
      (fun _ _ => .of_forall fun _ => rfl) (.of_forall fun _ => rfl)
    obtain ⟨hU,hUP⟩ := radial_physical_tt_projection (U b) (v := Fourier (U b))
      (fun _ _ => .of_forall fun _ => rfl) (.of_forall fun _ => rfl)
    rw [hDP i j, hUP i j]
    apply inverseAngular_weakDerivative_of_ae a _ q
    filter_upwards [(hD i j).coeFn_toLp, (hU i j).coeFn_toLp, hFreq a b] with k hd hu he
    rw [hd, he, screen_mul_weight]
    simp only [derivWeight, hu]
  intro a b i j q
  exact neg_injective ((hWeak a b i j q).symm.trans (by rw [hDE a b]; exact hWeak b a i j q))

/-- The selected tensor configuration columns stay curl-free after
applying the physical TT projection at each Cartesian gradient axis. -/
theorem radial_selected_projected_configuration_curl (hK : IsCompact K) (hC : 0 ≤ C)
    (r : SelectedScalarDirection A K C) :
    ∃ N : Axis → Metric3, ∃ hN : ∀ a i j, MemLp (fun x => N a x i j) 2 volume,
      (∀ a i j x, HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x)
        (N a x i j) 0) ∧
      ∀ a b i j (q : Test),
        ⟪scalarL2 (testD a q), spatialTT.starProjection (spatialTensorL2 (N b) (hN b)) (i,j)⟫_ℝ =
        ⟪scalarL2 (testD b q), spatialTT.starProjection (spatialTensorL2 (N a) (hN a)) (i,j)⟫_ℝ := by
  choose N hN hRate using fun a => radial_selected_tensor_gradient_native hK hC r a
  refine ⟨N, fun a i j => (hN a i j).value, hRate, radial_projected_gradient_curl hN ?_⟩
  intro a b i j
  obtain ⟨V,hV,hGrad⟩ := radial_selected_configuration_potential hK r (tt i j)
  have hEq (a : Axis) : (fun x => N a x i j) = partialD V a :=
    funext fun x => (hRate a i j x).unique (hGrad a x)
  rw [hEq b, hEq a]
  exact (partialD_comm hV a b).symm

end QG.Scalar.Geometry.Dirichlet
