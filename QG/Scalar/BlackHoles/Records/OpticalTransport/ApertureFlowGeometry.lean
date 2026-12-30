import QG.Scalar.BlackHoles.Records.OpticalTransport.Aperture
import QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

/-! The phase-space position flow of the actual slit, with exact group
law, no crossing, and uniform displacement. -/

noncomputable section
open Filter Set
open scoped Topology NNReal ENNReal

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
variable {d : Mesh} {R : ℝ}

open private opticalWeight from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private opticalWeight_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport
open private apertureVelocity apertureVelocity_contDiff apertureVelocity_scaled_hasCompactSupport
  from QG.Scalar.BlackHoles.Records.OpticalTransport.Aperture

private def slitVelocity (a : Aperture d R) (x : ℝ) : ℝ :=
  2 * a.cut (x / Lw d R) * Real.log (x / Lw d R)

private theorem slitVelocity_regular (a : Aperture d R) (hR : 0 < R) :
    HasCompactSupport (slitVelocity a) ∧ ContDiff ℝ 1 (slitVelocity a) := by
  let s := Lw d R
  have hs : 0 < s := Real.rpow_pos_of_pos hR _
  have hc : HasCompactSupport (slitVelocity a) := by
    refine (isCompact_Icc (a := 0.6 * s) (b := 5.4 * s)).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hcut : a.cut (x / s) ≠ 0 := by
      intro hz
      exact hx (by simp [slitVelocity, show a.cut (x / Lw d R) = 0 from hz])
    obtain ⟨hl, hu⟩ := a.plateau.2.2.2 (subset_tsupport _ hcut)
    exact ⟨(le_div_iff₀ hs).mp hl, (div_le_iff₀ hs).mp hu⟩
  have hd : ContDiff ℝ 1 (slitVelocity a) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => (0 : ℝ)) 0).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (mul_pos (by norm_num : 0 < (0.6 : ℝ)) hs)] with x hx
      have hcut : a.cut (x / s) = 0 := by
        by_contra h
        exact ((div_lt_iff₀ hs).mpr hx).not_ge (a.plateau.2.2.2 (subset_tsupport _ h)).1
      simp [slitVelocity, show a.cut (x / Lw d R) = 0 from hcut]
    · have hd : ContDiffAt ℝ 1 (fun x : ℝ => x / s) x := by fun_prop
      have hcut := ((a.plateau.1 1).contDiffAt (x := x / s)).comp x hd
      have hlog := (Real.contDiffAt_log.2 (div_ne_zero hx hs.ne')).comp x hd
      exact (contDiffAt_const.mul hcut).mul hlog
  exact ⟨hc, hd⟩

private theorem slitVelocity_lipschitz (a : Aperture d R) (hR : 0 < R) :
    ∃ K, LipschitzWith K (slitVelocity a) :=
  let h := slitVelocity_regular a hR
  ContDiff.lipschitzWith_of_hasCompactSupport h.1 h.2 one_ne_zero

private theorem slitFlow_unique (a : Aperture d R) (hR : 0 < R)
    {f g : ℝ → ℝ} (hf : ∀ b, HasDerivAt f (slitVelocity a (f b)) b)
    (hg : ∀ b, HasDerivAt g (slitVelocity a (g b)) b) (h₀ : f 0 = g 0) : f = g := by
  obtain ⟨K, hK⟩ := slitVelocity_lipschitz a hR
  exact ODE_solution_unique_univ (v := fun _ => slitVelocity a) (s := fun _ => univ)
    (fun _ => hK.lipschitzOnWith) (fun b => ⟨hf b, mem_univ _⟩) (fun b => ⟨hg b, mem_univ _⟩) h₀

theorem aperture_flow_add (a : Aperture d R) (hR : 0 < R) (b c x : ℝ) :
    a.G (b + c) x = a.G b (a.G c x) := by
  have hf (z : ℝ) : HasDerivAt (fun w => a.G (w + c) x)
      (slitVelocity a (a.G (z + c) x)) z := by
    have h := ((a.flow x).2 (z+c)).scomp z ((hasDerivAt_id z).add_const c)
    simpa only [id_eq, one_smul, Function.comp_def, slitVelocity] using h
  have h := slitFlow_unique a hR hf (fun z => (a.flow (a.G c x)).2 z)
    (by rw [zero_add, (a.flow _).1])
  exact congrFun h b

theorem aperture_flow_inverse (a : Aperture d R) (hR : 0 < R) (b x : ℝ) :
    a.G (-b) (a.G b x) = x := by rw [← aperture_flow_add a hR, neg_add_cancel, (a.flow x).1]

theorem aperture_flow_fixed_launch (a : Aperture d R) (hR : 0 < R) (b : ℝ) :
    a.G b (Lw d R) = Lw d R := by
  have hL : Lw d R ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hv : slitVelocity a (Lw d R) = 0 := by
    simp [slitVelocity, hL]
  have h := slitFlow_unique a hR (f := fun z => a.G z (Lw d R))
    (g := fun _ => Lw d R) (fun z => (a.flow _).2 z)
    (fun z => hv.symm ▸ hasDerivAt_const z (Lw d R)) (a.flow _).1
  exact congrFun h b

/-- The actual characteristic never crosses another characteristic,
through either signed flow direction. -/
theorem aperture_flow_strictMono (a : Aperture d R) (hR : 0 < R) (b : ℝ) :
    StrictMono (a.G b) := by
  intro x y hxy
  have hsep (s : ℝ) : a.G s x ≠ a.G s y := by
    intro he
    exact hxy.ne (by simpa only [aperture_flow_inverse a hR] using congrArg (a.G (-s)) he)
  let e := fun s => a.G s y - a.G s x
  have hcont (z : ℝ) : Continuous (fun b => a.G b z) := by
    have hd : Differentiable ℝ (fun b => a.G b z) := fun s => ((a.flow z).2 s).differentiableAt
    exact hd.continuous
  have he : Continuous e := (hcont y).sub (hcont x)
  have h₀ : 0 < e 0 := by dsimp [e]; rw [(a.flow x).1, (a.flow y).1]; linarith
  by_contra! h
  have hb : e b ≤ 0 := sub_nonpos.mpr h
  obtain ⟨s, _, hs⟩ := (isPreconnected_univ.image e he.continuousOn).ordConnected.out
    (mem_image_of_mem e (mem_univ b)) (mem_image_of_mem e (mem_univ 0)) ⟨hb, h₀.le⟩
  exact hsep s (sub_eq_zero.mp hs).symm

/-- Absolute physical displacement in either direction, independent of
the aperture rank and the initial spatial point. -/
theorem aperture_flow_displacement (a : Aperture d R) (b x : ℝ) :
    |a.G b x - x| ≤ 10 * |b| := by
  have hb (s : ℝ) : DifferentiableAt ℝ (fun z => a.G z x) s := ((a.flow x).2 s).differentiableAt
  have hderiv (s : ℝ) : ‖deriv (fun z => a.G z x) s‖ ≤ 10 := by
    rw [((a.flow x).2 s).deriv]
    have h := opticalWeight_norm a (a.G s x)
    change ‖((slitVelocity a (a.G s x) : ℝ) : ℂ)‖ ≤ 10 at h
    rw [Complex.norm_real] at h
    exact h
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hb s) (fun s _ => hderiv s) (mem_univ b) (mem_univ 0)
  rw [(a.flow x).1, Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg, abs_sub_comm x] at h
  exact h

private theorem aperture_flow_dist_le_signed (a : Aperture d R) {K : ℝ≥0}
    (hK : LipschitzWith K (slitVelocity a)) (b x y : ℝ) :
    dist (a.G b x) (a.G b y) ≤ dist x y * Real.exp (K * |b|) := by
  let ε : ℝ := if 0 ≤ b then 1 else -1
  have hnorm : ‖ε‖ = 1 := by
    unfold ε
    split <;> simp
  have hb : ε * |b| = b := by
    unfold ε
    split
    · rename_i hb
      rw [one_mul, abs_of_nonneg hb]
    · rename_i hb
      rw [neg_one_mul, abs_of_nonpos (le_of_not_ge hb), neg_neg]
  let v := fun x => ε * slitVelocity a x
  have hLip : LipschitzWith K v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, show v x - v y = ε * (slitVelocity a x - slitVelocity a y) by
      simp only [v, mul_sub], ← Real.norm_eq_abs, norm_mul, hnorm, one_mul, Real.norm_eq_abs,
      ← Real.dist_eq]
    exact hK.dist_le_mul x y
  let z (x : ℝ) := fun s => a.G (ε * s) x
  have hderiv (x s : ℝ) : HasDerivAt (z x) (v (z x s)) s := by
    have h := ((a.flow x).2 (ε * s)).scomp s ((hasDerivAt_id s).const_mul ε)
    simpa only [z, v, slitVelocity, id_eq, mul_one, smul_eq_mul, Function.comp_def] using h
  have hcont (x : ℝ) : Continuous (z x) := by
    have hd : Differentiable ℝ (z x) := fun s => (hderiv x s).differentiableAt
    exact hd.continuous
  have hstart (x : ℝ) : z x 0 = x := by simp only [z, mul_zero, (a.flow x).1]
  have h := dist_le_of_trajectories_ODE (v := fun _ => v) (a := 0) (b := |b|)
    (fun _ => hLip) (hcont x).continuousOn (fun s _ => (hderiv x s).hasDerivWithinAt)
    (hcont y).continuousOn (fun s _ => (hderiv y s).hasDerivWithinAt)
    (show dist (z x 0) (z y 0) ≤ dist x y by simp only [hstart, le_rfl])
    |b| ⟨abs_nonneg _, le_rfl⟩
  simpa only [z, hb, sub_zero] using h

/-- The spatial distortion is bounded in both directions by the same
exponential, on the full line and through either signed flow. -/
theorem aperture_flow_distortion (a : Aperture d R) (hR : 0 < R) :
    ∃ K : ℝ≥0, ∀ b x y : ℝ,
      dist (a.G b x) (a.G b y) ≤ Real.exp (K * |b|) * dist x y ∧
      dist x y ≤ Real.exp (K * |b|) * dist (a.G b x) (a.G b y) := by
  obtain ⟨K, hK⟩ := slitVelocity_lipschitz a hR
  refine ⟨K, fun b x y => ⟨?_, ?_⟩⟩
  · rw [mul_comm]
    exact aperture_flow_dist_le_signed a hK b x y
  · have h := aperture_flow_dist_le_signed a hK (-b) (a.G b x) (a.G b y)
    rw [aperture_flow_inverse a hR, aperture_flow_inverse a hR, abs_neg, mul_comm] at h
    exact h

/-- The canonical slit has a fixed distortion constant in length-scaled
coordinates, independent of its spectral cutoff and radius. -/
theorem drivenAperture_flow_distortion :
    ∃ C : ℝ≥0, ∀ (d : Mesh) {R : ℝ} (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
      (b x y : ℝ),
      let G := (drivenAperture d hR hgap).G b
      let D := Real.exp ((C : ℝ) * (|b| / Lw d R))
      dist (G x) (G y) ≤ D * dist x y ∧ dist x y ≤ D * dist (G x) (G y) := by
  have hc : HasCompactSupport apertureVelocity := by
    simpa only [div_one] using apertureVelocity_scaled_hasCompactSupport (L := 1) zero_lt_one
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc
    apertureVelocity_contDiff one_ne_zero
  refine ⟨C, fun d R hR hgap b x y => ?_⟩
  let a := drivenAperture d hR hgap
  let L := Lw d R
  have hL : 0 < L := Real.rpow_pos_of_pos hR _
  let k : ℝ≥0 := C / ⟨L, hL.le⟩
  have hk (z : ℝ) : slitVelocity a z = apertureVelocity (z / L) := rfl
  have hLip : LipschitzWith k (slitVelocity a) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [hk, hk]
    convert hC.dist_le_mul (z / L) (w / L) using 1
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hL]
    change (C : ℝ) / L * |z - w| = C * (|z - w| / L)
    ring
  have hcoef : (k : ℝ) * |b| = C * (|b| / L) := by
    change (C : ℝ) / L * |b| = _
    ring
  dsimp only
  constructor
  · have h := aperture_flow_dist_le_signed a hLip b x y
    rwa [hcoef, mul_comm] at h
  · have h := aperture_flow_dist_le_signed a hLip (-b) (a.G b x) (a.G b y)
    rwa [aperture_flow_inverse a hR, aperture_flow_inverse a hR, abs_neg, hcoef, mul_comm] at h

theorem aperture_flow_fixed_off_belt (a : Aperture d R) (hR : 0 < R) (b x : ℝ)
    (hx : x ∉ Icc (0.6 * Lw d R) (5.4 * Lw d R)) : a.G b x = x := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hcut : a.cut (x / Lw d R) = 0 := by
    by_contra hn
    obtain ⟨hl, hu⟩ := a.plateau.2.2.2 (subset_tsupport _ hn)
    exact hx ⟨(le_div_iff₀ hL).mp hl, (div_le_iff₀ hL).mp hu⟩
  have hv : slitVelocity a x = 0 := by simp [slitVelocity, hcut]
  have h := slitFlow_unique a hR (f := fun z => a.G z x) (g := fun _ => x)
    (fun z => (a.flow x).2 z) (fun z => hv.symm ▸ hasDerivAt_const z x) (a.flow x).1
  exact congrFun h b

theorem aperture_flow_continuous_joint (a : Aperture d R) (hR : 0 < R) :
    Continuous (fun p : ℝ × ℝ => a.G p.1 p.2) := by
  obtain ⟨K, hK⟩ := aperture_flow_distortion a hR
  rw [continuous_iff_continuousAt]
  intro p
  apply (tendsto_iff_dist_tendsto_zero).mpr
  have ht : Tendsto (fun q : ℝ × ℝ => 10 * dist q.1 p.1 +
      Real.exp (K * |p.1|) * dist q.2 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ × ℝ => 10 * dist q.1 p.1 +
        Real.exp (K * |p.1|) * dist q.2 p.2) := by fun_prop
    simpa only [dist_self, mul_zero, add_zero] using (hc.continuousAt (x := p)).tendsto
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro q
  refine (dist_triangle _ (a.G p.1 q.2) _).trans (add_le_add ?_ (hK p.1 q.2 p.2).1)
  have he : a.G q.1 q.2 = a.G (q.1 - p.1) (a.G p.1 q.2) := by
    rw [← aperture_flow_add a hR, sub_add_cancel]
  rw [he, Real.dist_eq, Real.dist_eq]
  exact aperture_flow_displacement a (q.1 - p.1) _

end QG.Scalar.Records
