import QG.Scalar.Geometry.Dirichlet.SpatialWordRegularity
import QG.Scalar.Geometry.Dirichlet.TensorRay
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
import QG.Scalar.Geometry.Dirichlet.FieldFinite
import QG.Scalar.Geometry.Dirichlet.FieldMargins
import QG.Scalar.Geometry.Dirichlet.ReducedSlope
import QG.Scalar.Geometry.Dirichlet.ConfigurationPair

/-! A compact transverse-traceless configuration test of the actual
stationary action, with the ADM flux eliminated before differentiation. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2600000

/-- A compact tensor configuration label tests minus the local ADM momentum
rate at fixed conformal, longitudinal, lapse and shift fields. -/
theorem tensor_configuration_deriv (c : Constants) :
    ∃ r > 0, ∀ {y : Amp} {p : Auxiliary 2}, SmoothEnergy y →
      Energy.Stationary c y 0 (realizeAux p) → xNorm 2 y + ‖p‖ < r →
      ∀ q : TT, (∀ i j, HasCompactSupport ⇑(q.val i j)) →
      let a := realizeAux p
      let X := generator c (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2
      let Q := fun x => (labelDirection c ((q,0),(0,0)) x).metric
      HasDerivAt (fun t : ℝ => Energy.action c (y + t • energyData c ((q,0),(0,0))) 0 a)
        (-(∫ x, dot3 (X x).momentum (Q x))) 0 := by
  obtain ⟨f, hf, Hf⟩ := realizeAux_finite c
  obtain ⟨b, hb, Hb⟩ := realizeAux_regularPoint c
  let r := min f b
  refine ⟨r, lt_min hf hb, ?_⟩
  intro y p hy ha hsmall q hq a X Q
  let label : Label := ((q,0),(0,0))
  let v := energyData c label
  let yₜ := fun t : ℝ => y + t • v
  let z := Energy.data ∘ yₜ
  let P := Energy.potentials a
  let M := Energy.multipliers a
  let N := 1 + a.2.1
  let V := a.2.2
  let K := ⋃ ij : Axis × Axis, tsupport ⇑(q.val ij.1 ij.2)
  let F := fun w : ℝ × Space3 => difference c (z w.1) (z 0) P P N V w.2
  let J := fun t => firstBoundary c (z t) P M - firstBoundary c (z 0) P M +
    boundary c (z t) (z 0) P P N V
  have hK : IsCompact K := isCompact_iUnion fun ij => hq ij.1 ij.2
  have hzero : yₜ 0 = y := by simp [yₜ]
  have hz₀ : z 0 = Energy.data y := congrArg Energy.data hzero
  have hdata (t : ℝ) : z t =
      { Energy.data y with q := fun i j => (Energy.data y).q i j + t • (q.val i j : Function3) } := by
    change Energy.data (y + t • energyData c label) = _
    rw [freeData_affine (hy 2)]
    simp [label, fields]
  have hφ (t : ℝ) : (z t).phi = (z 0).phi := by rw [hdata, hz₀]
  have hπ (t : ℝ) : (z t).pi = (z 0).pi := by rw [hdata, hz₀]
  have hP (t : ℝ) : (z t).momentum c P = (z 0).momentum c P := by rw [hdata, hz₀]; rfl
  have hh (t : ℝ) (x : Space3) (i j : Axis) :
      (z t).metric c P x i j = (z 0).metric c P x i j + t * Q x i j := by
    rw [hdata, hz₀]
    simp only [Fields.metric, Matrix.of_apply, Q, labelDirection, freeDirection, fields,
      Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    ring
  have hsmooth (f : Function3) (hf : f ∈ auxFields a) := (ha.regular f hf).1
  have hn (n : ℕ) : ContDiff ℝ n a.2.1 := hsmooth _ (auxiliarySlot_mem a (true,none)) n
  have hv (i : Axis) (n : ℕ) : ContDiff ℝ n (V i) := hsmooth _ (auxiliarySlot_mem a (true,some i)) n
  have hN₂ : ContDiff ℝ 2 N := contDiff_const.add (hn 2)
  have hN₃ : ContDiff ℝ 3 N := contDiff_const.add (hn 3)
  have hreg (t : ℝ) (hR : Energy.RegularPoint c (yₜ t) a) : RegularState c (z t) P :=
    ⟨regularMetric_of_posDef hR.metric hR.positive, hR.symmetric, hR.momentum,
      by rw [hφ, hz₀]; exact Energy.position_smooth hy sc,
      by rw [hπ, hz₀]; exact Energy.velocity_smooth hy sc⟩
  have hg : RegularState c (z 0) P := hreg 0 (hzero ▸ Energy.regularPoint_of_stationary ha hy)
  obtain ⟨hg₃, _⟩ := component_smooth hy ha 3
  have hm₃ : MatSmooth 3 ((z 0).metric c P) := hz₀ ▸ hg₃
  have hP₂ : MatSmooth 2 ((z 0).momentum c P) := hz₀ ▸ (component_smooth hy ha 2).2
  have hfamily : HamiltonianFamily c z (fun _ => P) := by
    constructor
    · intro i j
      rw [show (fun u : ℝ × Space3 => (z u.1).metric c P u.2 i j) =
        (fun u => (z 0).metric c P u.2 i j + u.1 * Q u.2 i j) from
        funext fun u => hh u.1 u.2 i j]
      exact ((hg.metric.smooth i j).comp contDiff_snd).add
        (contDiff_fst.mul ((contDiff_const.mul ((q.val i j).smooth 2)).comp contDiff_snd))
    · intro i j
      rw [show (fun u : ℝ × Space3 => (z u.1).momentum c P u.2 i j) =
        (fun u => (z 0).momentum c P u.2 i j) from
        funext fun u => congrArg (fun T : Metric3 => T u.2 i j) (hP u.1)]
      exact (hg.momentum i j).comp contDiff_snd
    · rw [show (fun u : ℝ × Space3 => (z u.1).phi u.2) = (fun u => (z 0).phi u.2)
        from funext fun u => congrFun (hφ u.1) u.2]
      exact hg.scalar.comp contDiff_snd
    · rw [show (fun u : ℝ × Space3 => (z u.1).pi u.2) = (fun u => (z 0).pi u.2)
        from funext fun u => congrFun (hπ u.1) u.2]
      exact hg.pi.comp contDiff_snd
  have hvE := CarrierLabels.smoothLabels c label
  have hE (t : ℝ) : SmoothEnergy (yₜ t) := fun m => x_add (hy m) (x_smul t (hvE m))
  have hball : inBall (r - ‖p‖) y := ⟨hy 2, lt_sub_iff_add_lt.mpr hsmall⟩
  have hsmallₜ : ∀ᶠ t : ℝ in 𝓝 0, xNorm 2 (yₜ t) + ‖p‖ < r :=
    (energy_ray_ball hball (hvE 2)).mono fun t ht => lt_sub_iff_add_lt.mp ht.2
  have hR : ∀ᶠ t : ℝ in 𝓝 0, Energy.RegularPoint c (yₜ t) a ∧ Energy.finite c (yₜ t) 0 a :=
    hsmallₜ.mono fun t ht =>
      ⟨Hb _ _ (hE t) (ht.trans_le (min_le_right _ _)) hsmooth,
        Hf _ _ (hE t) (ht.trans_le (min_le_left _ _))⟩
  have hlocal (t : ℝ) (x : Space3) (hx : x ∉ K) :
      (z t).metric c P =ᶠ[𝓝 x] (z 0).metric c P := by
    refine mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx) ?_
    intro u hu
    ext i j
    have hqu : q.val i j u = 0 := Function.notMem_support.mp
      fun he => hu (mem_iUnion.mpr ⟨(i,j), subset_closure he⟩)
    rw [hh]
    simp [Q, labelDirection, freeDirection, fields, hqu]
  have hmake (t : ℝ) (x : Space3) (hx : x ∉ K) (i : Axis) :
      F (t,x) = 0 ∧ J t i x = 0 := by
    have hm := hlocal t x hx
    obtain ⟨hF, hB⟩ := difference_eq_zero_of_fixedMatter (hφ t) (hπ t) hm
      (congrFun (hP t) x) (hg.metric.pos x) i
    refine ⟨hF, ?_⟩
    change firstBoundary c (z t) P M i x - firstBoundary c (z 0) P M i x +
      boundary c (z t) (z 0) P P N V i x = 0
    rw [firstBoundary_eq_of_local hm (congrFun (hP t) x), hB, sub_self, add_zero]
  have hSmooth : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, ContDiffAt ℝ 1 F (t,x) :=
    hR.mono fun t ht x => hfamily.fixedMatter_difference_smooth hφ hπ hm₃ hP₂ hg hN₃
      (fun i => hv i 2) ((hreg t ht.1).metric.pos x)
  have hdirection (x : Space3) :
      direction c z (fun _ => P) x = ⟨Q x, 0, 0, 0⟩ := by
    unfold direction
    congr 1
    · ext i j
      change deriv (fun t => (z t).metric c P x i j) 0 = Q x i j
      rw [show (fun t : ℝ => (z t).metric c P x i j) = _ from funext fun t => hh t x i j]
      exact (by simpa only [one_mul] using
        (((hasDerivAt_id' (0 : ℝ)).mul_const (Q x i j)).const_add ((z 0).metric c P x i j)).deriv)
    · ext i j
      change deriv (fun t => (z t).momentum c P x i j) 0 = 0
      rw [show (fun t : ℝ => (z t).momentum c P x i j) = (fun _ => (z 0).momentum c P x i j)
        from funext fun t => congrArg (fun T : Metric3 => T x i j) (hP t)]
      exact deriv_const _ _
    · rw [show (fun t : ℝ => (z t).phi x) = (fun _ => (z 0).phi x)
        from funext fun t => congrFun (hφ t) x]
      exact deriv_const _ _
    · rw [show (fun t : ℝ => (z t).pi x) = (fun _ => (z 0).pi x)
        from funext fun t => congrFun (hπ t) x]
      exact deriv_const _ _
  have hD (x : Space3) : HasDerivAt (fun t => F (t,x))
      (-dot3 (X x).momentum (Q x)) 0 := by
    have hd := difference_deriv (hfamily.curve_at (fun i => hv i 2) (hg.metric.pos x)) N hg
    rw [hdirection, hz₀] at hd
    simpa [F, X, N, V, P, hz₀, Hamiltonian.pairing, dot3] using hd
  have hinteg := integral_joint_derivative hK hSmooth (fun t x hx => (hmake t x hx 0).1) hD
  have hAction : ∀ᶠ t : ℝ in 𝓝 0,
      Energy.action c (yₜ t) 0 a - Energy.action c y 0 a = ∫ x, F (t,x) := by
    have hf₀ := Hf y p hy (hsmall.trans_le (min_le_left _ _))
    have hr₀ := Energy.regularPoint_of_stationary ha hy
    filter_upwards [hR, hSmooth] with t ht hSt
    have hgt := hreg t ht.1
    have hj₁ := firstBoundary_current (m := M) hgt (hn 1) (fun i => hv i 1)
    have hj₀ := firstBoundary_current (m := M) hg (hn 1) (fun i => hv i 1)
    have hjb := boundary_smooth hgt hg hN₂ (fun i => hv i 1)
    have hJ : Current (J t) := (hj₁.sub hj₀).add hjb
    have hJ₀ := compact_current_integral hJ fun i =>
      HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
        by_contra h
        exact hx (hmake t x h i).2
    have hDiff (x : Space3) : Energy.density c (yₜ t) 0 a x - Energy.density c y 0 a x =
        F (t,x) + divergence (J t) x := by
      rw [Energy.density_eq_first ht.1, Energy.density_eq_first hr₀,
        Energy.source_off c _ _ _ _ rfl, Energy.source_off c _ _ _ _ rfl, add_zero, add_zero]
      change firstDensity c (z t) P M x - firstDensity c (Energy.data y) P M x = _
      rw [← hz₀, firstDensity_eq (m := M) hgt (hn 1) (fun i => hv i 1),
        firstDensity_eq (m := M) hg (hn 1) (fun i => hv i 1)]
      have hd := density_sub hgt hg hN₂ (fun i => hv i 1) x
      change density c (z t) P (1 + M.u) M.Y x - density c (z 0) P (1 + M.u) M.Y x = _ at hd
      rw [density_eq, density_eq] at hd
      dsimp only [J]
      rw [(hj₁.sub hj₀).div_add hjb, hj₁.div_sub hj₀]
      change _ = F (t,x) + _ at hd
      linear_combination hd
    have hCont : Continuous (fun x => F (t,x)) := continuous_iff_continuousAt.mpr fun x =>
      (hSt x).continuousAt.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl
    have hInt : Integrable (fun x => F (t,x)) :=
      hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
        (fun x hx => by by_contra h; exact hx (hmake t x h 0).1))
    rw [← (Energy.integral_density ht.2).2, ← (Energy.integral_density hf₀).2,
      ← integral_sub (Energy.integral_density ht.2).1 (Energy.integral_density hf₀).1]
    change (∫ x, Energy.density c (yₜ t) 0 a x - Energy.density c y 0 a x) = _
    simp_rw [hDiff]
    rw [integral_add hInt hJ₀.1, hJ₀.2, add_zero]
  rw [integral_neg] at hinteg
  simpa only [sub_add_cancel] using
    (hinteg.congr_of_eventuallyEq hAction).add_const (Energy.action c y 0 a)

/-- The actual free momentum force gives the local ADM force when tested
on compact transverse-traceless configuration labels. -/
theorem PhaseGradient.tensor_momentum_test {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) :
    ∃ r > 0, ∀ {y : Amp}, inBall G.radius y → SmoothEnergy y →
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r →
      ∀ q : TT, (∀ i j, HasCompactSupport ⇑(q.val i j)) →
      let a := B.lift y
      let X := generator c (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2
      c.kappa * (∫ x, dot3 (X x).momentum (Matrix.of fun i j => q.val i j x)) =
        ∑ i : Axis, ∑ j : Axis,
          ∫ x, velocity (vectorField (G.grad y)) (tt i j) x * q.val i j x := by
  obtain ⟨r, hr, H⟩ := tensor_configuration_deriv c
  refine ⟨r, hr, ?_⟩
  intro y hy hs hsmall q hq a X
  have hb : inBall B.radius y := ⟨hy.1, hy.2.trans_le G.subset⟩
  have ha := (B.constrained y hb hs).1
  let z : Label := ((q,0),(0,0))
  have hz := CarrierLabels.smoothLabels c z
  have hD := B.free_deriv hb hs hz
  rw [G.slope_eq hy (hz 2), show z = ((q,0),0) from rfl,
    configuration_pair c (G.grad_smoothEnergy hy hs) (q,0)] at hD
  have hp := neg_injective ((H hs ha hsmall q hq).unique hD)
  have hm (x : Space3) :
      (labelDirection c z x).metric = c.kappa • (Matrix.of fun i j => q.val i j x) := rfl
  change (∫ x, dot3 (X x).momentum ((labelDirection c z x).metric)) = _ at hp
  simp_rw [hm, dot3_comm (X _).momentum, dot3_scale, dot3_comm (Matrix.of _)] at hp
  rw [integral_const_mul, Fintype.sum_sum_type, Fintype.sum_prod_type] at hp
  unfold tt
  simpa [QG.Boson.Labels.sliceComponent] using hp

end QG.Scalar.Geometry.Dirichlet
