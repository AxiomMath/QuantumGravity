import QG.Scalar.Geometry.Spacetime.ShiftFamily
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! The mixed bracket is obtained from covariance of the scalar
constraint density and the compact Hamiltonian first variation. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology ContDiff
namespace QG.Geometry.Hamiltonian
open ScalarModel SpatialSimilarity SpatialPullback QG.Scalar.Geometry

set_option maxHeartbeats 850000

private theorem scalarResidual_kinetic {c : Constants} {z : Fields} {p : Potentials} (x : Space3) :
    scalarResidual c z p x = z.kinetic c p x - curvatureVolume (z.metric c p) x / c.gamma := by
  simp only [scalarResidual, Fields.kinetic, curvatureVolume]
  ring

private theorem kinetic_kineticTerm {c : Constants} {z : Fields} {p : Potentials} (x : Space3) :
    z.kinetic c p x = kineticTerm c.gamma (z.metric c p x) (z.momentum c p x)
      (z.pi x) (fun i => partialD z.phi i x) := by
  simp only [Fields.kinetic, kineticTerm, square, gradPair]

private theorem scalarResidual_pullFields {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {u : Space3 → Space3} (hu : ContDiff ℝ 3 u)
    (hj : ∀ x, 0 < (jacobian3 u x).det) (x : Space3) :
    scalarResidual c (pullFields c z p u) p x =
      (jacobian3 u x).det * scalarResidual c z p (u x) := by
  rw [scalarResidual_kinetic, scalarResidual_kinetic, kinetic_kineticTerm, kinetic_kineticTerm,
    pullFields_metric, pullFields_momentum]
  change kineticTerm c.gamma (pullMetric3 u (z.metric c p) x)
      (pullMomentum3 u (z.momentum c p) x) (pullScalarMomentum3 u z.pi x)
      (fun i => partialD (z.phi ∘ u) i x) - curvatureVolume (pullMetric3 u (z.metric c p)) x / c.gamma = _
  rw [kineticTerm_pull c.gamma (hu.differentiable (by decide) x)
    (H.scalar.differentiable (by decide) (u x)) (hj x) (H.metric.pos (u x)),
    pullMetric3_curvatureVolume hu H.metric.smooth H.metric.symm hj H.metric.pos]
  ring

private def freezeMatter (z w : Fields) : Fields :=
  { z with phi := w.phi, pi := w.pi }

@[simp] private theorem freeze_metric (z w : Fields) (c : Constants) (p : Potentials) :
    (freezeMatter z w).metric c p = z.metric c p := rfl

@[simp] private theorem freeze_momentum (z w : Fields) (c : Constants) (p : Potentials) :
    (freezeMatter z w).momentum c p = z.momentum c p := rfl

@[simp] private theorem freeze_scalarTerm (z w : Fields) (V U : Vector3) (x : Space3) :
    scalarTerm V U (freezeMatter z w) x = scalarTerm V U w x := rfl

private theorem lapseDifference_matter {c : Constants} {z w : Fields} {p q : Potentials}
    (m : Function3) (x : Space3) :
    difference c z w p q m 0 x =
      difference c (freezeMatter z w) w p q m 0 x +
        m x * (z.kinetic c p x - (freezeMatter z w).kinetic c p x) +
        (scalarTerm 0 (scalarFlow (w.metric c q) w m 0) z x -
          scalarTerm 0 (scalarFlow (w.metric c q) w m 0) w x) := by
  simp only [difference, freeze_metric, freeze_momentum, freeze_scalarTerm, sub_self, add_zero]
  ring

private theorem pullFields_local {c : Constants} {z : Fields} {p : Potentials}
    {X : Vector3} {x : Space3} (hx : ∀ i, X i =ᶠ[𝓝 x] 0) (t : ℝ) :
    ((pullFields c z p (shiftMap X t)).metric c p =ᶠ[𝓝 x] z.metric c p) ∧
      ((pullFields c z p (shiftMap X t)).momentum c p =ᶠ[𝓝 x] z.momentum c p) ∧
      ((pullFields c z p (shiftMap X t)).phi =ᶠ[𝓝 x] z.phi) ∧
      ((pullFields c z p (shiftMap X t)).pi =ᶠ[𝓝 x] z.pi) := by
  have hU (s : ℝ) : shiftMap X s =ᶠ[𝓝 x] id := by
    filter_upwards [eventually_all.mpr hx] with y hy
    have hX : shiftVector X y = 0 := by ext i; exact hy i
    simp [shiftMap, hX]
  have hJ : jacobian3 (shiftMap X t) =ᶠ[𝓝 x] fun _ => (1 : Mat3) := by
    filter_upwards [(hU t).eventuallyEq_nhds, (hU 0).eventuallyEq_nhds] with y ht h0
    have hCall := (ht.trans h0.symm).fderiv_eq (𝕜 := ℝ)
    have hzero : jacobian3 (shiftMap X 0) y = 1 := by
      ext i j
      simp only [show shiftMap X 0 = id from funext (shiftMap_zero X), jacobian3,
        fderiv_id, ContinuousLinearMap.id_apply, Matrix.of_apply]
      simp [axis, PiLp.single_apply, Matrix.one_apply]
    rw [← hzero]
    simp only [jacobian3, hCall]
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hU t, hJ] with y h₁ h₂
    simp [pullFields_metric, pullMetric3, h₁, h₂]
  · filter_upwards [hU t, hJ] with y h₁ h₂
    simp [pullFields_momentum, pullMomentum3, h₁, h₂]
  · exact (hU t).mono fun y h => congrArg z.phi h
  · filter_upwards [hU t, hJ] with y h₁ h₂
    simp [pullFields, pullScalarMomentum3, h₁, h₂]

private theorem lapseDifference_zero_of_local {c : Constants} {z w : Fields} {p q : Potentials}
    (H : RegularState c w q) {x : Space3}
    (hh : z.metric c p =ᶠ[𝓝 x] w.metric c q)
    (hp : z.momentum c p x = w.momentum c q x)
    (hf : z.phi =ᶠ[𝓝 x] w.phi) (hw : z.pi x = w.pi x) (m : Function3) (i : Axis) :
    difference c z w p q m 0 x = 0 ∧ boundary c z w p q m 0 i x = 0 := by
  have he := difference_eq_zero_of_fixedMatter (z := freezeMatter z w) (w := w)
    (p := p) (q := q) (N := m) (V := 0) rfl rfl hh hp (H.metric.pos x) i
  have hD (j : Axis) : partialD z.phi j x = partialD w.phi j x := by
    simp only [partialD, hf.fderiv_eq (𝕜 := ℝ)]
  refine ⟨?_, ?_⟩
  · rw [lapseDifference_matter, he.1]
    have hK : z.kinetic c p x = (freezeMatter z w).kinetic c p x := by
      simp only [Fields.kinetic, freeze_metric, freeze_momentum, hD, hw]
      rfl
    rw [hK]
    simp [scalarTerm, advection, hD, hw, hf.eq_of_nhds]
  · have hb : boundary c z w p q m 0 i x = boundary c (freezeMatter z w) w p q m 0 i x := by
      simp only [boundary, freeze_metric, freeze_momentum, transport, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, show (freezeMatter z w).phi x = w.phi x from rfl, hf.eq_of_nhds]
    exact hb.trans he.2

private theorem admVector_local {h g : Metric3} {x : Space3} (hh : h =ᶠ[𝓝 x] g)
    (i : Axis) : admVector h i x = admVector g i x := by
  have hD (F : Mat3 → ℝ) (k : Axis) :
      partialD (fun y => F (h y)) k x = partialD (fun y => F (g y)) k x := by
    have hF : (fun y => F (h y)) =ᶠ[𝓝 x] fun y => F (g y) := hh.mono fun _ h => congrArg F h
    simp only [partialD, hF.fderiv_eq (𝕜 := ℝ)]
  simp only [admVector, fun j k l => hD (fun A => A j k) l, hD (fun A => ∑ j, A j j)]

private theorem lapseScalarFlow_smooth2 {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) (hφ : ContDiff ℝ 3 z.phi) {m : Function3}
    (hm : ContDiff ℝ 3 m) (i : Axis) :
    ContDiff ℝ 2 (scalarFlow (z.metric c p) z m 0 i) := by
  let h := z.metric c p
  have hdet : ContDiff ℝ 2 (fun x => (h x).det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul
      (contDiff_prod fun j _ => H.metric.smooth (σ j) j)
  have hinv (j : Axis) : ContDiff ℝ 2 (fun x => (h x)⁻¹ i j) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
    refine (hdet.inv fun x => (H.metric.pos x).ne').mul ?_
    simp only [Matrix.det_apply']
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun k _ => ?_)
    by_cases hk : σ k = j
    · simp only [hk, Matrix.updateRow_self]
      exact contDiff_const
    · simp only [Matrix.updateRow_ne hk]
      exact H.metric.smooth (σ k) k
  have hvol := hdet.sqrt (fun x => (H.metric.pos x).ne')
  change ContDiff ℝ 2 (fun x => scalarFlow (z.metric c p) z m 0 i x)
  simp only [scalarFlow, Pi.zero_apply, zero_mul, add_zero, densInv, Matrix.smul_apply,
    smul_eq_mul]
  exact (hm.of_le (by decide)).mul (ContDiff.sum fun j _ =>
    (hvol.mul (hinv j)).mul (partialD_smooth (m := 2) hφ j))

theorem lapseDifference_smooth {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) (H : RegularState c (z 0) (p 0))
    (hh : MatSmooth 3 ((z 0).metric c (p 0))) (hp : MatSmooth 2 ((z 0).momentum c (p 0)))
    (hφ : ContDiff ℝ 3 (z 0).phi)
    {m : Function3} (hm : ContDiff ℝ 3 m) {u : ℝ × Space3}
    (hu : 0 < ((z u.1).metric c (p u.1) u.2).det) :
    ContDiffAt ℝ 1 (fun a : ℝ × Space3 => difference c (z a.1) (z 0) (p a.1) (p 0) m 0 a.2) u := by
  let w := fun t => freezeMatter (z t) (z 0)
  have he : w 0 = z 0 := by
    change freezeMatter (z 0) (z 0) = z 0
    cases z 0; rfl
  have Fw : HamiltonianFamily c w p := by
    refine ⟨F.metric, F.momentum, ?_, ?_⟩
    · exact H.scalar.comp contDiff_snd
    · exact H.pi.comp contDiff_snd
  have h₀ := Fw.fixedMatter_difference_smooth (V := 0) (u := u) (fun _ => rfl) (fun _ => rfl)
    (by rw [he]; exact hh) (by rw [he]; exact hp) (by rw [he]; exact H)
    hm (fun i => by change ContDiff ℝ 2 (fun _ : Space3 => (0 : ℝ)); exact contDiff_const)
    (show 0 < ((w u.1).metric c (p u.1) u.2).det from hu)
  rw [he] at h₀
  have hn := ((hm.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)).comp contDiff_snd).contDiffAt (x := u)
  have hk := F.kinetic_smooth hu
  have hkw := Fw.kinetic_smooth (show 0 < ((w u.1).metric c (p u.1) u.2).det from hu)
  let U := scalarFlow ((z 0).metric c (p 0)) (z 0) m 0
  have hU (i : Axis) : ContDiff ℝ 2 (U i) := lapseScalarFlow_smooth2 H hφ hm i
  have hDiv : ContDiff ℝ 1 (divergence U) := ContDiff.sum fun i _ => partialD_smooth (hU i) i
  have hS (v : ℝ → Fields) (q : ℝ → Potentials) (hv : HamiltonianFamily c v q) :
      ContDiffAt ℝ 1 (fun a : ℝ × Space3 => scalarTerm 0 U (v a.1) a.2) u := by
    simp only [scalarTerm, advection, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub]
    exact ((ContDiffAt.sum fun i _ =>
      (((hU i).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp contDiff_snd).contDiffAt.mul
        ((hv.scalar_gradient i).contDiffAt)).add
      ((hDiv.comp contDiff_snd).contDiffAt.mul
        ((hv.scalar.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt))).neg
  have F0 : HamiltonianFamily c (fun _ => z 0) (fun _ => p 0) :=
    ⟨fun i j => (H.metric.smooth i j).comp contDiff_snd,
      fun i j => (H.momentum i j).comp contDiff_snd, H.scalar.comp contDiff_snd,
      H.pi.comp contDiff_snd⟩
  simp_rw [lapseDifference_matter (z := z _) (w := z 0)]
  exact (h₀.add (hn.mul (hk.sub hkw))).add ((hS z p F).sub (hS (fun _ => z 0) (fun _ => p 0) F0))

theorem lapseDensity_eq {c : Constants} {z : Fields} {p : Potentials}
    (m : Function3) (x : Space3) :
    density c z p m 0 x =
      m x * scalarResidual c z p x + (∑ i, flatRicci (z.metric c p) i i x) / c.gamma := by
  simp only [density, scalarResidual_kinetic, CurvatureChange.density, shiftDensity,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  ring

private theorem compact_shift_first_variation {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) (hh : MatSmooth 3 (z.metric c p))
    (hP : MatSmooth 2 (z.momentum c p)) (hφ : ContDiff ℝ 3 z.phi)
    {m : Function3} (hm : ContDiff ℝ 3 m) {X : Vector3}
    (hX : ∀ i, ContDiff ℝ 3 (X i)) (hXK : ∀ i, HasCompactSupport (X i))
    {r : ℝ} (hJ : ∀ t x, 0 < (jacobian3 (shiftMap X (compress r t)) x).det) :
    HasDerivAt (fun t => ∫ x, m x *
      (scalarResidual c (pullFields c z p (shiftMap X (compress r t))) p x -
        scalarResidual c z p x))
      (∫ x, pairing (generator c z p m 0 x) (generator c z p 0 X x)) 0 := by
  let Z := fun t => pullFields c z p (shiftMap X (compress r t))
  let K := ⋃ i, tsupport (X i)
  let F := fun a : ℝ × Space3 => difference c (Z a.1) z p p m 0 a.2
  let A := fun t => admVector ((Z t).metric c p) - admVector (z.metric c p)
  let B := fun t => boundary c (Z t) z p p m 0 - c.gamma⁻¹ • A t
  have hx : Current X := fun i => (hX i).of_le (by decide)
  have hK : IsCompact K := isCompact_iUnion fun i => hXK i
  have hZ0 : Z 0 = z := by simpa only [Z, compress_zero] using pullFields_shift_zero hx c z p
  have hg : HamiltonianFamily c Z (fun _ => p) := pullFields_shift_family H hX (r := r) hJ
  have hR (t : ℝ) : RegularState c (Z t) p := pullFields_shift_regular H hX (r := r) hJ t
  have hr0 : RegularState c (Z 0) p := hR 0
  have hloc (t : ℝ) (x : Space3) (hx : x ∉ K) :=
    pullFields_local (c := c) (z := z) (p := p) (X := X) (x := x)
      (fun i => notMem_tsupport_iff_eventuallyEq.mp (fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩)))
      (compress r t)
  have hF0 (t : ℝ) (x : Space3) (hx : x ∉ K) : F (t,x) = 0 := by
    obtain ⟨hh, hp, hf, hw⟩ := hloc t x hx
    exact (lapseDifference_zero_of_local H hh hp.eq_of_nhds hf hw.eq_of_nhds m 0).1
  have hKF (t : ℝ) : HasCompactSupport (fun x => F (t,x)) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x h => by
      by_contra hn
      exact h (hF0 t x hn)
  have hSm (t : ℝ) (x : Space3) : ContDiffAt ℝ 1 F (t,x) := by
    have hf := lapseDifference_smooth (z := Z) (p := fun _ => p) (u := (t,x)) hg hr0
      (show MatSmooth 3 ((Z 0).metric c p) by rwa [hZ0])
      (show MatSmooth 2 ((Z 0).momentum c p) by rwa [hZ0])
      (show ContDiff ℝ 3 (Z 0).phi by rwa [hZ0])
      hm ((hR t).metric.pos x)
    rwa [hZ0] at hf
  have hFD (x : Space3) : HasDerivAt (fun t => F (t,x))
      (pairing (generator c z p m 0 x) (generator c z p 0 X x)) 0 := by
    have h := difference_deriv (hg.curve_at
      (V := 0) (fun i => by change ContDiff ℝ 2 (fun _ : Space3 => (0 : ℝ)); exact contDiff_const) (hr0.metric.pos x)) m hr0
    rwa [pullFields_shift_direction H hx r x, hZ0] at h
  have hI := integral_joint_derivative hK (.of_forall hSm) hF0 hFD
  refine hI.congr_of_eventuallyEq (.of_forall fun t => ?_)
  have hB (i : Axis) : HasCompactSupport (B t i) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x h => by
      by_contra hx
      obtain ⟨hm', hp', hf', hw'⟩ := hloc t x hx
      have hb := (lapseDifference_zero_of_local H hm' hp'.eq_of_nhds hf' hw'.eq_of_nhds m i).2
      have ha := admVector_local hm' i
      apply h
      simp only [B, A, Z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hb, ha, sub_self,
        mul_zero]
  have hm2 : ContDiff ℝ 2 m := hm.of_le (by decide)
  have hV : Current (0 : Vector3) := fun i => by change ContDiff ℝ 1 (fun _ : Space3 => (0 : ℝ)); exact contDiff_const
  have hbt := boundary_smooth (hR t) H hm2 hV
  have hat := ((hR t).metric.adm.1.sub H.metric.adm.1).scale c.gamma⁻¹
  have hBC : Current (B t) := hbt.sub hat
  have hBI := compact_current_integral hBC hB
  have hFI : Integrable (fun x => F (t,x)) :=
    (continuous_iff_continuousAt.mpr fun x =>
      (hSm t x).continuousAt.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl
    ).integrable_of_hasCompactSupport (hKF t)
  have hEq (x : Space3) :
      m x * (scalarResidual c (Z t) p x - scalarResidual c z p x) = F (t,x) + divergence (B t) x := by
    have hD := density_sub (hR t) H hm2 hV x
    rw [lapseDensity_eq, lapseDensity_eq] at hD
    simp only [B, A, hbt.div_sub hat, div_scale,
      (hR t).metric.adm.1.div_sub H.metric.adm.1, (hR t).metric.adm.2, H.metric.adm.2]
    change _ = difference c (Z t) z p p m 0 x + _
    simp only [div_eq_mul_inv] at hD ⊢
    linear_combination hD
  have hzero : (∫ x, F (t,x) + divergence (B t) x) = ∫ x, F (t,x) := by
    rw [integral_add hFI hBI.1, hBI.2, add_zero]
  exact (integral_congr_ae (.of_forall hEq)).trans hzero

/-- Mixed lapse–shift bracket under Lebesgue integration. Its sign
matches (\{C[m],D[X]\}=-C[X\cdot dm]). -/
theorem mixed_bracket_integral {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) (hh : MatSmooth 3 (z.metric c p))
    (hP : MatSmooth 2 (z.momentum c p)) (hφ : ContDiff ℝ 3 z.phi)
    {m : Function3} (hm : ContDiff ℝ 3 m) (hmK : HasCompactSupport m)
    {X : Vector3} (hX : ∀ i, ContDiff ℝ 3 (X i)) (hXK : ∀ i, HasCompactSupport (X i)) :
    (∫ x, pairing (generator c z p m 0 x) (generator c z p 0 X x)) =
      -(∫ x, shiftAct X m x * scalarResidual c z p x) := by
  have hx : Current X := fun i => (hX i).of_le (by decide)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (jacobian3_shiftMap_det_pos hx hXK)
  have hJ (t : ℝ) (x : Space3) : 0 < (jacobian3 (shiftMap X (compress r t)) x).det := by
    apply hball (show compress r t ∈ Metric.ball (0 : ℝ) r from ?_) x
    simpa [Metric.mem_ball, Real.dist_eq] using compress_bound hr t
  let R := scalarResidual c z p
  have hbase : HamiltonianFamily c (fun _ => z) (fun _ => p) :=
    ⟨fun i j => (H.metric.smooth i j).comp contDiff_snd,
      fun i j => (H.momentum i j).comp contDiff_snd,
      H.scalar.comp contDiff_snd, H.pi.comp contDiff_snd⟩
  have hKinetic : ContDiff ℝ 1 (z.kinetic c p) := contDiff_iff_contDiffAt.mpr fun x =>
    (hbase.kinetic_smooth (u := (0,x)) (H.metric.pos x)).comp x
      (show ContDiffAt ℝ 1 (fun y : Space3 => ((0 : ℝ),y)) x from
        contDiffAt_const.prodMk contDiffAt_id)
  have hRes : ContDiff ℝ 1 R := by
    rw [show R = (fun x => z.kinetic c p x - curvatureVolume (z.metric c p) x / c.gamma) from
      funext scalarResidual_kinetic]
    exact hKinetic.sub ((curvatureVolume_smooth hh H.metric.pos).div_const _)
  let G := fun a : ℝ × Space3 => m a.2 *
    ((jacobian3 (shiftMap X (compress r a.1)) a.2).det * R (shiftMap X (compress r a.1) a.2) - R a.2)
  have hSm : ContDiff ℝ 1 G := by
    have hComp : ContDiff ℝ 1 (fun x : ℝ × Space3 => (compress r x.1,x.2)) :=
      ((compress_smooth r 1).comp contDiff_fst).prodMk contDiff_snd
    have hU : ContDiff ℝ 1 (fun x : ℝ × Space3 => shiftMap X (compress r x.1) x.2) :=
      (shiftMap_joint (fun i => (hX i).of_le (by decide))).comp hComp
    have hD : ContDiff ℝ 1 (fun x : ℝ × Space3 =>
       (jacobian3 (shiftMap X (compress r x.1)) x.2).det) := by
      simp only [Matrix.det_apply']
      exact ContDiff.sum fun σ _ => contDiff_const.mul
        (contDiff_prod fun i _ =>
          (jacobian3_shiftMap_joint (n := 1) (fun i => (hX i).of_le (by decide)) (σ i) i).comp hComp)
    exact ((hm.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)).comp contDiff_snd).mul
      ((hD.mul (hRes.comp hU)).sub (hRes.comp contDiff_snd))
  have hG0 (t : ℝ) (x : Space3) (hx : x ∉ tsupport m) : G (t,x) = 0 := by
    simp [G, image_eq_zero_of_notMem_tsupport hx]
  have hD (x : Space3) :
      HasDerivAt (fun t => G (t,x)) (m x * divergence (transport X R) x) 0 := by
    have ha := compress_deriv r
    have hD := (jacobian3_shiftMap_det_deriv hx x).comp_of_eq 0 ha (compress_zero r).symm
    have hR := (shiftMap_comp_deriv (X := X) (hRes.differentiable one_ne_zero x)).comp_of_eq
      0 ha (compress_zero r).symm
    have h := ((hD.mul hR).sub_const (R x)).const_mul (m x)
    simp only [Function.comp_def, compress_zero, jacobian3_shiftMap_zero hx, Matrix.det_one,
      one_mul, mul_one, shiftMap_zero] at h
    rw [transport_div X hx hRes, add_comm]
    exact h
  have hv := integral_joint_derivative hmK (.of_forall fun t x => hSm.contDiffAt) hG0 hD
  have hEq (t : ℝ) (x : Space3) :
      G (t,x) = m x *
        (scalarResidual c (pullFields c z p (shiftMap X (compress r t))) p x -
          scalarResidual c z p x) := by
    simp only [G, R, scalarResidual_pullFields H (shiftMap_smooth hX (compress r t)) (hJ t)]
  have hb := compact_shift_first_variation H hh hP hφ hm hX hXK hJ
  have h := hb.unique (hv.congr_of_eventuallyEq (.of_forall fun t =>
    (integral_congr_ae (.of_forall (hEq t))).symm))
  rw [h, (divergence_ibp (transport_smooth hx hRes) (hm.of_le (by decide)) hmK).2]
  congr 2
  funext x
  simp only [shiftAct, transport, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end QG.Geometry.Hamiltonian
