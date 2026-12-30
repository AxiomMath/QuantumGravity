import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! The actual compact potential first variation before stationarity. -/

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology ContDiff

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Canonical QG.Geometry.Hamiltonian

open private potentialVariation_valid potentialVariation_smooth multipliers_potentialVariation from
  QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
open private regularPoint_of_smooth_fields from QG.Canonical.RegularPoint

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1100000

private theorem compactComponent_smooth {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f) (n : ℕ) :
    MatSmooth n ((Energy.data y).metric c (Energy.potentials a)) ∧
      MatSmooth n ((Energy.data y).momentum c (Energy.potentials a)) := by
  have hu := ha a.1.1 (auxiliarySlot_mem a (false,none)) n
  have hY (i j : Axis) := partialD_smooth (m := n)
    (ha (a.1.2 i) (auxiliarySlot_mem a (false,some i)) (n+1)) j
  constructor
  · intro i j
    exact (((contDiff_const.add hu).mul contDiff_const).add
      (contDiff_const.mul (position_smooth_order hs (tt i j) n)))
  · intro i j
    exact ((((velocity_smooth_order hs (tt i j) n).div_const c.kappa).add
      (hY j i)).add (hY i j)).sub
      (contDiff_const.mul (ContDiff.sum fun k _ => hY k k))

private theorem compactPotentialFamily {c : Constants} {y : Amp} {a : Aux} {v : Potentials}
    (hs : SmoothEnergy y) (hr : Energy.RegularPoint c y a)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hu : ∀ n : ℕ, ContDiff ℝ n v.u) (hv : ∀ i : Axis, ∀ n : ℕ, ContDiff ℝ n (v.Y i)) :
    HamiltonianFamily c (fun _ => Energy.data y) (fun t => Energy.potentials (a+t • potentialVariation v)) := by
  let b := potentialVariation v
  let z := Energy.data y
  have hb := potentialVariation_smooth hu hv
  have hmetric (t : ℝ) (x : Space3) := congrArg DensityValues.metric
    (densityValues_affine c z a b t x)
  have hmomentum (t : ℝ) (x : Space3) := congrArg DensityRates.momentum
    (densityRates_affine c z a b t x
      (fun f hf => (ha f hf 1).differentiable one_ne_zero x)
      (fun f hf => (hb f hf 1).differentiable one_ne_zero x)
      (fun i j => (hr.metric i j).differentiable (by norm_num) x))
  constructor
  · intro i j
    have he (u : ℝ × Space3) : z.metric c (Energy.potentials (a+u.1 • b)) u.2 i j =
        z.metric c (Energy.potentials a) u.2 i j + u.1 * (v.u u.2 * kr i j) :=
      congrArg (fun M : Mat3 => M i j) (hmetric u.1 u.2)
    rw [show (fun u : ℝ × Space3 => z.metric c (Energy.potentials (a+u.1 • b)) u.2 i j) =
      _ from funext he]
    exact ((hr.metric i j).comp contDiff_snd).add
      (contDiff_fst.mul (((hu 2).comp contDiff_snd).mul contDiff_const))
  · intro i j
    have he (u : ℝ × Space3) : z.momentum c (Energy.potentials (a+u.1 • b)) u.2 i j =
        z.momentum c (Energy.potentials a) u.2 i j + u.1 * longitudinal v.Y i j u.2 :=
      congrArg (fun M : Mat3 => M i j) (hmomentum u.1 u.2)
    rw [show (fun u : ℝ × Space3 => z.momentum c (Energy.potentials (a+u.1 • b)) u.2 i j) =
      _ from funext he]
    have hY (k l : Axis) := partialD_smooth (m := 1) (hv k 2) l
    have hL : ContDiff ℝ 1 (fun x => longitudinal v.Y i j x) :=
      ((hY j i).add (hY i j)).sub (contDiff_const.mul (ContDiff.sum fun k _ => hY k k))
    exact ((hr.momentum i j).comp contDiff_snd).add (contDiff_fst.mul (hL.comp contDiff_snd))
  · exact (Energy.position_smooth hs sc).comp contDiff_snd
  · exact (Energy.velocity_smooth hs sc).comp contDiff_snd

/-- The compact potential derivative of the actual action is the local
canonical generator pairing on a smooth regular slice. -/
theorem compactPotential_firstVariation {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (hr : Energy.RegularPoint c y a)
    (hsmooth : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hfinite : Energy.finite c y 0 a) {v : Potentials}
    (hv : CompactPotential v) :
    let z := Energy.data y
    let p := fun t : ℝ => Energy.potentials (a + t • potentialVariation v)
    let X := generator c z (Energy.potentials a) (1+a.2.1) a.2.2
    HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • potentialVariation v))
      (∫ x, pairing (X x) (direction c (fun _ => z) p x)) 0 := by
  intro z p X
  let b := potentialVariation v
  let K := auxiliarySupport b ∪ auxiliarySupport 0
  let F := fun w : ℝ × Space3 => difference c z z (p w.1) (p 0) (1 + a.2.1) a.2.2 w.2
  let J := fun t => firstBoundary c z (p t) (Energy.multipliers a) -
      firstBoundary c z (p 0) (Energy.multipliers a) +
        boundary c z z (p t) (p 0) (1 + a.2.1) a.2.2
  have hp0 : p 0 = Energy.potentials a := by simp [p]
  have hb := potentialVariation_valid hv
  have hK : IsCompact K := (auxiliarySupport_compact hb).union (auxiliarySupport_compact compactVariation_zero)
  have hHs : HamiltonianFamily c (fun _ => z) p := compactPotentialFamily hs hr hsmooth hv.1.2
    (fun i => (hv.2 i).2)
  have hn (n : ℕ) : ContDiff ℝ n a.2.1 := hsmooth _ (auxiliarySlot_mem a (true,none)) n
  have hV (k : Axis) (n : ℕ) : ContDiff ℝ n (a.2.2 k) :=
    hsmooth _ (auxiliarySlot_mem a (true,some k)) n
  have hN₂ : ContDiff ℝ 2 (1 + a.2.1) := contDiff_const.add (hn 2)
  have hN₃ : ContDiff ℝ 3 (1 + a.2.1) := contDiff_const.add (hn 3)
  have hm (t : ℝ) (ht : Energy.RegularPoint c y (a+t • b)) : RegularState c z (p t) :=
    ⟨regularMetric_of_posDef ht.metric ht.positive, ht.symmetric, ht.momentum,
      Energy.position_smooth hs sc, Energy.velocity_smooth hs sc⟩
  have hg : RegularState c z (p 0) := hm 0 (by simpa only [zero_smul, add_zero] using hr)
  have hline : Tendsto (fun t : ℝ => (t,(0 : ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hReg : ∀ᶠ t : ℝ in 𝓝 0, RegularState c z (p t) := by
    filter_upwards [hline.eventually (Energy.plane_margins hr hb compactVariation_zero)] with t ht
    apply hm
    apply regularPoint_of_smooth_fields hs
    · intro f hf n
      obtain ⟨j,rfl⟩ := mem_auxFields_iff.mp hf
      have he : auxiliarySlot (a + t • b) j = auxiliarySlot a j + t • auxiliarySlot b j := by
        rcases j with ⟨(_ | _), (_ | _)⟩ <;> rfl
      rw [he]
      exact (hsmooth _ (auxiliarySlot_mem _ j) n).add
        (((hb _ (auxiliarySlot_mem _ j)).2 n).const_smul t)
    · simpa only [zero_smul, add_zero] using ht
  have hLocal (t : ℝ) (x : Space3) (hx : x ∉ K) :
      z.metric c (p t) =ᶠ[𝓝 x] z.metric c (p 0) ∧ z.momentum c (p t) x = z.momentum c (p 0) x := by
    rw [hp0]
    have hu : v.u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun he =>
      hx (Or.inl (mem_iUnion.mpr ⟨(false,none), he⟩))
    have hM : z.metric c (p t) =ᶠ[𝓝 x] z.metric c (Energy.potentials a) := by
      filter_upwards [hu] with r hr
      simp only [p, potentialVariation, Fields.metric, Energy.potentials, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
      simp only [hr, mul_zero, add_zero]
    have hp := (baseDensityCoords_eq_outside
      (c := c) (y := y) (a := a) (v := b) (w := 0) hx t 0).2
    refine ⟨hM, ?_⟩
    simpa only [zero_smul, add_zero, baseDensityRates, densityRates, p, b, z] using
      congrArg DensityRates.momentum hp
  have hF (t : ℝ) (x : Space3) (hx : x ∉ K) : F (t,x) = 0 := by
    obtain ⟨h₁,h₂⟩ := hLocal t x hx
    exact (difference_eq_zero_of_fixedMatter rfl rfl h₁ h₂ (hg.metric.pos x) 0).1
  have hJ (t : ℝ) (i : Axis) : HasCompactSupport (J t i) := by
    refine HasCompactSupport.of_support_subset_isCompact hK (fun x hx => ?_)
    by_contra h
    obtain ⟨h₁,h₂⟩ := hLocal t x h
    apply hx
    change firstBoundary c z (p t) (Energy.multipliers a) i x -
      firstBoundary c z (p 0) (Energy.multipliers a) i x +
        boundary c z z (p t) (p 0) (1 + a.2.1) a.2.2 i x = 0
    rw [firstBoundary_eq_of_local h₁ h₂, (difference_eq_zero_of_fixedMatter rfl rfl h₁ h₂ (hg.metric.pos x) i).2, sub_self, add_zero]
  have hSmooth : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, ContDiffAt ℝ 1 F (t,x) := by
    filter_upwards [hReg] with t ht x
    refine HamiltonianFamily.potential_difference_smooth hHs ?_ ?_ hg hN₃ (fun i => hV i 2) (ht.metric.pos x)
    · rw [hp0]
      exact (compactComponent_smooth hs hsmooth 3).1
    · rw [hp0]
      exact (compactComponent_smooth hs hsmooth 2).2
  have hD (x : Space3) :
      HasDerivAt (fun t => F (t,x)) (pairing (X x) (direction c (fun _ => z) p x)) 0 := by
    have he := difference_deriv (hHs.curve_at (fun i => hV i 2) (hg.metric.pos x))
      (1+a.2.1) hg
    change HasDerivAt (fun t => F (t,x)) (pairing (X x) (direction c (fun _ => z) p x)) 0
    have hX : generator c z (p 0) (1 + a.2.1) a.2.2 x = X x := by
      rw [hp0]
    rwa [hX] at he
  have hI := integral_joint_derivative hK hSmooth hF hD
  have hE : ∀ᶠ t : ℝ in 𝓝 0,
      Energy.action c y 0 (a + t • b) - Energy.action c y 0 a = ∫ x, F (t,x) := by
    filter_upwards [hReg, hSmooth, hline.eventually
      (compact_zeroSource_plane_difference hr hs hsmooth hfinite hb compactVariation_zero)]
      with t hRt hSt ht
    have hL : Current (J t) :=
      (((firstBoundary_current (m := Energy.multipliers a) hRt (hn 1) (fun i => hV i 1)).sub
        (firstBoundary_current (m := Energy.multipliers a) hg (hn 1) (fun i => hV i 1))).add
        (boundary_smooth hRt hg hN₂ (fun i => hV i 1)))
    have hJ0 := compact_current_integral hL (hJ t)
    have hDe (x : Space3) :
        firstAuxDensity c y (a+t • b) x - firstAuxDensity c y a x =
          F (t,x) + divergence (J t) x := by
      rw [firstAuxDensity, firstAuxDensity, multipliers_potentialVariation]
      rw [← hp0]
      change firstDensity c z (p t) (Energy.multipliers a) x -
        firstDensity c z (p 0) (Energy.multipliers a) x = _
      rw [firstDensity_eq (m := Energy.multipliers a) hRt (hn 1) (fun i => hV i 1),
        firstDensity_eq (m := Energy.multipliers a) hg (hn 1) (fun i => hV i 1)]
      have hSub := density_sub hRt hg hN₂ (fun i => hV i 1) x
      have hden (s : ℝ) : density c z (p s) (1 + a.2.1) a.2.2 x =
          z.hamiltonianDensity c (p s) (Energy.multipliers a) x :=
        density_eq c z (p s) (Energy.multipliers a) x
      rw [hden, hden] at hSub
      change _ = F (t,x) + _ at hSub
      dsimp only [J]
      rw [Current.div_add ((firstBoundary_current (m := Energy.multipliers a) hRt (hn 1) (fun i => hV i 1)).sub
        (firstBoundary_current (m := Energy.multipliers a) hg (hn 1) (fun i => hV i 1))) (boundary_smooth hRt hg hN₂ (fun i => hV i 1)),
        Current.div_sub (firstBoundary_current (m := Energy.multipliers a) hRt (hn 1) (fun i => hV i 1))
          (firstBoundary_current (m := Energy.multipliers a) hg (hn 1) (fun i => hV i 1))]
      change _ = F (t,x) + _
      linear_combination hSub
    have hCont : Continuous (fun x => F (t,x)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hSt x).continuousAt.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl
    have hInt : Integrable (fun x => F (t,x)) :=
      hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
        (fun x hx => by contrapose! hx; exact Function.notMem_support.mpr (hF t x hx)))
    rw [show Energy.action c y 0 (a + t • b) - Energy.action c y 0 a =
      ∫ x in K, firstAuxDensity c y (a+t • b) x - firstAuxDensity c y a x from
        by simpa only [zero_smul, add_zero] using ht]
    simp_rw [hDe]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hF0 := hF t x hx
      have he (i : Axis) : J t i =ᶠ[𝓝 x] 0 := by
        refine mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx) fun r hr => ?_
        obtain ⟨h₁,h₂⟩ := hLocal t r hr
        change firstBoundary c z (p t) (Energy.multipliers a) i r -
          firstBoundary c z (p 0) (Energy.multipliers a) i r +
            boundary c z z (p t) (p 0) (1+a.2.1) a.2.2 i r = 0
        rw [firstBoundary_eq_of_local h₁ h₂, (difference_eq_zero_of_fixedMatter rfl rfl h₁ h₂ (hg.metric.pos r) i).2, sub_self, add_zero]
      have hd (i : Axis) : partialD (J t i) i x = 0 := by simp [partialD, (he i).fderiv_eq (𝕜 := ℝ)]
      simp only [hF0, divergence, hd, Finset.sum_const_zero, add_zero])]
    rw [integral_add hInt hJ0.1, hJ0.2, add_zero]
  exact ((hI.congr_of_eventuallyEq hE).add_const (Energy.action c y 0 a)).congr_of_eventuallyEq
    (.of_forall fun _ => by ring)

end QG.Scalar.Geometry
