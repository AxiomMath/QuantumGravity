import QG.Scalar.Measurements.NullFaces.Charts.FaceRimTransverseGauge
import QG.Scalar.Measurements.NullFaces.Charts.FaceMovedCompactJet
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Harmonics
import QG.Scalar.Geometry.Flow.SignedParameterIntegral

/-! Cartesian transfer of the fixed-harmonic rim gauge on the punctured face. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Interval Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (coordinate_apply coordinate d4_mul d4_sum d4_chain d4_coord)

namespace QG.Scalar.Laboratory

open private abs_add_le_of_bounds abs_mul_le_of_bounds abs_sum4_le_of_bounds
  from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet
open private faceD4_add faceD4_const_mul faceVectorComponent_contDiffAt from QG.Scalar.Measurements.NullFaces.Charts.FaceCoordinateNoether

set_option autoImplicit false

/-- The angular coordinate of a punctured Cartesian ray. -/
def faceCartesianDirection (x : Space3) : Space3 := ‖x‖⁻¹ • x

private theorem faceCartesianDirection_unit {x : Space3} (hx : x ≠ 0) :
    ‖faceCartesianDirection x‖ = 1 := by
  rw [faceCartesianDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem faceCartesianDirection_scale {r : ℝ} (hr : 0 < r) (x : Space3) :
    faceCartesianDirection (r • x) = faceCartesianDirection x := by
  rw [faceCartesianDirection, faceCartesianDirection, norm_smul, Real.norm_of_nonneg hr.le,
    _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

private theorem faceCartesianDirection_smooth {x : Space3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 faceCartesianDirection x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

/-- The angular multiplier (Y(ω)), using the project harmonic
representative on the sphere. -/
def faceAngularY (H : Harmonics) (l : ℕ) (j : Fin (2*l+1)) (x : Space3) : ℝ :=
  H.Y l j (faceCartesianDirection x)

/-- The Cartesian component of the intrinsic sphere gradient of (Y). -/
def faceAngularDY (H : Harmonics) (l : ℕ) (j : Fin (2*l+1)) (i : Axis) (x : Space3) : ℝ :=
  sphereGradient (H.Y l j) (faceCartesianDirection x) i

/-- The (i)-th component of (Y(ω)ω), from the radial vector. -/
def faceAngularRadialY (H : Harmonics) (l : ℕ) (j : Fin (2*l+1)) (i : Axis) (x : Space3) : ℝ :=
  faceAngularY H l j x * faceCartesianDirection x i

private theorem faceAngular_project_smooth (i j : Axis) {x : Space3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun z : Space3 => Project z i j) x := by
  change ContDiffAt ℝ 2 (fun z : Space3 => kr i j - z i * z j / ‖z‖ ^ 2) x
  exact contDiffAt_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.mul
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt).div
    ((contDiffAt_norm ℝ hx).pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))

private theorem faceAngular_gradient_smooth {g : Function3} (hg : ContDiff ℝ 3 g)
    (i : Axis) {x : Space3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun z => sphereGradient g z i) x := by
  change ContDiffAt ℝ 2 (fun z => ∑ j, Project z i j * partialD g j z) x
  refine ContDiffAt.sum fun j _ => (faceAngular_project_smooth i j hx).mul ?_
  exact ((hg.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).contDiffAt

private theorem faceAngularY_smooth (H : Harmonics) (l : ℕ) (j : Fin (2*l+1))
    {x : Space3} (hx : x ≠ 0) : ContDiffAt ℝ 2 (faceAngularY H l j) x :=
  (H.smooth l j 2).contDiffAt.comp x (faceCartesianDirection_smooth hx)

private theorem faceAngularDY_smooth (H : Harmonics) (l : ℕ) (j : Fin (2*l+1))
    (i : Axis) {x : Space3} (hx : x ≠ 0) : ContDiffAt ℝ 2 (faceAngularDY H l j i) x := by
  have hn : faceCartesianDirection x ≠ 0 :=
    norm_ne_zero_iff.mp ((faceCartesianDirection_unit hx).trans_ne one_ne_zero)
  exact (faceAngular_gradient_smooth (H.smooth l j 3) i hn).comp x (faceCartesianDirection_smooth hx)

private theorem faceAngularRadialY_smooth (H : Harmonics) (l : ℕ) (j : Fin (2*l+1))
    (i : Axis) {x : Space3} (hx : x ≠ 0) : ContDiffAt ℝ 2 (faceAngularRadialY H l j i) x :=
  (faceAngularY_smooth H l j hx).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x (faceCartesianDirection_smooth hx))

private theorem faceCartesian_fderiv_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space3 → E} {w r : ℝ} {x : Space3} (hr : 0 < r) (hx : x ≠ 0)
    (hg : DifferentiableAt ℝ f x) (hf : DifferentiableAt ℝ f (r • x))
    (he : ∀ z ≠ 0, f (r • z) = w • f z) :
    fderiv ℝ f (r • x) = (w/r) • fderiv ℝ f x := by
  let L : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  have hLift : HasFDerivAt (fun z => f (r • z)) ((fderiv ℝ f (r • x)).comp L) x :=
    hf.hasFDerivAt.comp x L.hasFDerivAt
  have he' : (fun z => f (r • z)) =ᶠ[𝓝 x] fun z => w • f z := by
    filter_upwards [eventually_ne_nhds hx] with z hz
    exact he z hz
  have hm := hLift.unique ((hg.hasFDerivAt.const_smul w).congr_of_eventuallyEq he')
  have hAL : (fderiv ℝ f (r • x)).comp L = r • fderiv ℝ f (r • x) := by
    ext z
    change fderiv ℝ f (r • x) (r • z) = r • fderiv ℝ f (r • x) z
    simp
  rw [hAL] at hm
  calc
    _ = r⁻¹ • (r • fderiv ℝ f (r • x)) := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    _ = _ := by rw [hm, smul_smul, div_eq_mul_inv, mul_comm]

/-- The finite sphere norms and their punctured-ray prices. The second
quantity is the operator norm of the derivative of the first derivative. -/
theorem faceCartesian_rescaled_jet {f : Function3} {w : ℝ → ℝ}
    (hs : ∀ x ≠ 0, ContDiffAt ℝ 2 f x)
    (hHom : ∀ r > 0, ∀ x ≠ 0, f (r • x) = w r * f x)
    (hw : ∀ r > 0, 0 ≤ w r) :
    ∃ C ≥ 0, ∀ x ≠ 0,
      |f x| ≤ C * w ‖x‖ ∧
      ‖fderiv ℝ f x‖ ≤ C * (w ‖x‖ / ‖x‖) ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C * (w ‖x‖ / ‖x‖^2) := by
  let S := Metric.sphere (0 : Space3) 1
  let J := fun z : Space3 => |f z| + ‖fderiv ℝ f z‖ + ‖fderiv ℝ (fderiv ℝ f) z‖
  have hd₁ (z : Space3) (hz : z ≠ 0) := (hs z hz).fderiv_right (m := 1) (by norm_num)
  have hd₂ (z : Space3) (hz : z ≠ 0) := (hd₁ z hz).fderiv_right (m := 0) (by norm_num)
  have hC : ContinuousOn J S := by
    intro z hz
    have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).trans_ne one_ne_zero)
    exact ((((hs z hz₀).continuousAt.abs).add (hd₁ z hz₀).continuousAt.norm).add
      (hd₂ z hz₀).continuousAt.norm).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Space3) 1).bddAbove_image hC
  let C := max 0 M
  refine ⟨C, le_max_left _ _, fun x hx => ?_⟩
  let n := faceCartesianDirection x
  have hn : ‖n‖ = 1 := faceCartesianDirection_unit hx
  have hn₀ : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hRep : ‖x‖ • n = x := by
    simp [n, faceCartesianDirection, smul_smul, mul_inv_cancel₀ hr.ne']
  have hBase := (hM (mem_image_of_mem J (mem_sphere_zero_iff_norm.mpr hn))).trans (le_max_right 0 M)
  have hv : |f n| ≤ C := by dsimp only [J] at hBase; linarith [norm_nonneg (fderiv ℝ f n), norm_nonneg (fderiv ℝ (fderiv ℝ f) n)]
  have h₁ : ‖fderiv ℝ f n‖ ≤ C := by dsimp only [J] at hBase; linarith [abs_nonneg (f n), norm_nonneg (fderiv ℝ (fderiv ℝ f) n)]
  have h₂ : ‖fderiv ℝ (fderiv ℝ f) n‖ ≤ C := by dsimp only [J] at hBase; linarith [abs_nonneg (f n), norm_nonneg (fderiv ℝ f n)]
  have hD (r : ℝ) (hr : 0 < r) (z : Space3) (hz : z ≠ 0) :
      fderiv ℝ f (r • z) = (w r/r) • fderiv ℝ f z :=
    faceCartesian_fderiv_scale hr hz ((hs z hz).differentiableAt two_ne_zero)
      ((hs _ (smul_ne_zero hr.ne' hz)).differentiableAt two_ne_zero) (hHom r hr)
  have hDD := faceCartesian_fderiv_scale hr hn₀ ((hd₁ n hn₀).differentiableAt one_ne_zero)
    ((hd₁ _ (smul_ne_zero hr.ne' hn₀)).differentiableAt one_ne_zero) (hD ‖x‖ hr)
  rw [hRep] at hDD
  have h0 := hHom ‖x‖ hr n hn₀
  have hD' := hD ‖x‖ hr n hn₀
  rw [hRep] at h0 hD'
  constructor
  · rw [h0, abs_mul, abs_of_nonneg (hw ‖x‖ hr), mul_comm]
    exact mul_le_mul_of_nonneg_right hv (hw ‖x‖ hr)
  · constructor
    · rw [hD', norm_smul, Real.norm_of_nonneg (div_nonneg (hw ‖x‖ hr) hr.le), mul_comm]
      exact mul_le_mul_of_nonneg_right h₁ (div_nonneg (hw ‖x‖ hr) hr.le)
    · rw [hDD, pow_two, ← div_div]
      have hP := div_nonneg (div_nonneg (hw ‖x‖ hr) hr.le) hr.le
      exact (ContinuousLinearMap.opNorm_smul_le _ _).trans (by
        rw [Real.norm_of_nonneg hP, mul_comm]
        exact mul_le_mul_of_nonneg_right h₂ hP)

/-- A single finite fixed-harmonic constant covers (Y), (DY) and
(Yω), with Cartesian norms at orders zero, one and two. -/
theorem faceAngular_fixed_harmonic_jet (H : Harmonics) (l : ℕ) (j : Fin (2*l+1)) :
    ∃ C ≥ 0, ∀ x ≠ 0, ∀ g ∈ ({faceAngularY H l j} ∪ Set.range (faceAngularDY H l j) ∪
        Set.range (faceAngularRadialY H l j) : Set Function3),
      ContDiffAt ℝ 2 g x ∧ |g x| ≤ C ∧ ‖fderiv ℝ g x‖ ≤ C/‖x‖ ∧
      ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C/‖x‖^2 := by
  let F := ({faceAngularY H l j} ∪ Set.range (faceAngularDY H l j) ∪
        Set.range (faceAngularRadialY H l j) : Set Function3)
  have hFin : F.Finite := (finite_singleton _).union (finite_range _) |>.union (finite_range _)
  have hs (g : Function3) (hg : g ∈ F) (x : Space3) (hx : x ≠ 0) : ContDiffAt ℝ 2 g x := by
    rcases hg with (rfl | ⟨i,rfl⟩) | ⟨i,rfl⟩
    · exact faceAngularY_smooth H l j hx
    · exact faceAngularDY_smooth H l j i hx
    · exact faceAngularRadialY_smooth H l j i hx
  have hHom (g : Function3) (hg : g ∈ F) (r : ℝ) (hr : 0 < r) (x : Space3) : g (r • x) = g x := by
    rcases hg with (rfl | ⟨i,rfl⟩) | ⟨i,rfl⟩
    all_goals simp only [faceAngularY, faceAngularDY, faceAngularRadialY, faceCartesianDirection_scale hr]
  classical
  choose C hC hBound using fun g (hg : g ∈ F) =>
    faceCartesian_rescaled_jet (hs g hg) (w := fun _ => 1)
      (fun r hr x _ => by rw [hHom g hg r hr x, one_mul]) (fun _ _ => zero_le_one)
  let _ : Fintype F := hFin.fintype
  let B : ℝ := ∑ g : F, C g.val g.property
  have hBc (g : F) : C g.val g.property ≤ B :=
    Finset.single_le_sum (f := fun k : F => C k.val k.property)
      (fun k _ => hC k.val k.property) (Finset.mem_univ g)
  refine ⟨B, Finset.sum_nonneg (fun g _ => hC g.val g.property), fun x hx g hg => ?_⟩
  obtain ⟨h0,h1,h2⟩ := hBound g hg x hx
  have hB' := hBc ⟨g,hg⟩
  have hr := norm_nonneg x
  refine ⟨hs g hg x hx, ((by simpa only [mul_one] using h0 : |g x| ≤ C g hg).trans hB'), ?_, ?_⟩
  · rw [mul_one_div] at h1
    exact h1.trans (div_le_div_of_nonneg_right hB' hr)
  · rw [mul_one_div] at h2
    exact h2.trans (div_le_div_of_nonneg_right hB' (sq_nonneg _))

/-- Componentwise coordinate jets at a point of the punctured face chart. -/
structure FaceCartesianScalarJet (f : Function4) (p : Four) (V D W : ℝ) : Prop where
  value : |f p| ≤ V
  first : ∀ i, |d4 f i p| ≤ D
  second : ∀ i j, |d4 (d4 f i) j p| ≤ W
  smooth : ContDiffAt ℝ 2 f p

private theorem faceCartesian_d4_snd {g : Function3} {p : Four}
    (hg : DifferentiableAt ℝ g p.2) (i : Index) :
    d4 (fun q => g q.2) i p = fderiv ℝ g p.2 (unit4 i).2 := by
  change fderiv ℝ (g ∘ Prod.snd) p (unit4 i) = _
  rw [fderiv_comp p hg differentiableAt_snd, (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fderiv]
  rfl

private theorem faceCartesian_d4_d4_snd {g : Function3} {p : Four}
    (hg : ContDiffAt ℝ 2 g p.2) (i j : Index) :
    d4 (d4 (fun q => g q.2) i) j p =
      fderiv ℝ (fderiv ℝ g) p.2 (unit4 j).2 (unit4 i).2 := by
  have he : d4 (fun q => g q.2) i =ᶠ[𝓝 p] fun q => fderiv ℝ g q.2 (unit4 i).2 := by
    have hn := (hg.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually hn] with q hq
    exact faceCartesian_d4_snd (hq.differentiableAt two_ne_zero) i
  have hd : DifferentiableAt ℝ (fderiv ℝ g) p.2 :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hE : DifferentiableAt ℝ (fun x : Space3 => fderiv ℝ g x (unit4 i).2) p.2 :=
    hd.clm_apply (differentiableAt_const _)
  have hh := faceCartesian_d4_snd (g := fun x => fderiv ℝ g x (unit4 i).2) (p := p) hE j
  have hEv := ((ContinuousLinearMap.apply ℝ ℝ (unit4 i).2).hasFDerivAt.comp
    p.2 hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => fderiv ℝ g x (unit4 i).2) p.2 = _ at hEv
  rw [hEv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hh
  have hd4 : d4 (d4 (fun q => g q.2) i) j p =
      d4 (fun q => fderiv ℝ g q.2 (unit4 i).2) j p :=
    congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 j)) (he.fderiv_eq (𝕜 := ℝ))
  exact hd4.trans hh

private theorem faceCartesian_axis_bound (i : Index) : ‖(unit4 i).2‖ ≤ 1 := by
  cases i using Fin.cases with
  | zero => change ‖(0 : Space3)‖ ≤ 1; simp
  | succ i => change ‖axis i‖ ≤ 1; simp [axis]

private theorem faceCartesian_time_axis_bound (i : Index) : |(unit4 i).1| ≤ 1 := by
  cases i using Fin.cases with
  | zero => change |(1 : ℝ)| ≤ 1; simp
  | succ _ => change |(0 : ℝ)| ≤ 1; simp

private theorem faceCartesian_spatial_to_four {g : Function3} {p : Four} {V D W : ℝ}
    (hs : ContDiffAt ℝ 2 g p.2) (hV : |g p.2| ≤ V) (hD : ‖fderiv ℝ g p.2‖ ≤ D)
    (hW : ‖fderiv ℝ (fderiv ℝ g) p.2‖ ≤ W) :
    FaceCartesianScalarJet (fun q => g q.2) p V D W := by
  refine ⟨hV, ?_, ?_, hs.comp p contDiffAt_snd⟩
  · intro i
    rw [faceCartesian_d4_snd (hs.differentiableAt two_ne_zero), ← Real.norm_eq_abs]
    exact ((fderiv ℝ g p.2).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (faceCartesian_axis_bound i)).trans hD)
  · intro i j
    rw [faceCartesian_d4_d4_snd hs, ← Real.norm_eq_abs]
    exact (((fderiv ℝ (fderiv ℝ g) p.2 (unit4 j).2).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (faceCartesian_axis_bound i))).trans
      (((fderiv ℝ (fderiv ℝ g) p.2).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (faceCartesian_axis_bound j)).trans hW))

/-- Reusable norm-coordinate jet at the literal radius. -/
theorem faceCartesian_radius_jet :
    ∃ N ≥ 0, ∀ p : Four, p.2 ≠ 0 →
      FaceCartesianScalarJet (fun q => ‖q.2‖) p ‖p.2‖ N (N/‖p.2‖) := by
  obtain ⟨N,hN,h⟩ := faceCartesian_rescaled_jet (f := fun x => ‖x‖)
    (fun _ hx => contDiffAt_norm ℝ hx) (w := id)
    (fun r hr x _ => by simp [norm_smul, Real.norm_of_nonneg hr.le]) (fun _ hr => hr.le)
  refine ⟨N,hN, fun p hp => ?_⟩
  obtain ⟨_,hD,hW⟩ := h p.2 hp
  have hr := norm_ne_zero_iff.mpr hp
  rw [id_eq, div_self hr, mul_one] at hD
  rw [id_eq, pow_two, ← div_div, div_self hr, mul_one_div] at hW
  exact faceCartesian_spatial_to_four (contDiffAt_norm ℝ hp)
    (le_of_eq (abs_of_nonneg (norm_nonneg _))) hD hW

/-- The stated angular component estimates in the four face coordinates. -/
theorem faceAngular_fixed_harmonic_coordinate_jet (H : Harmonics) (l : ℕ) (j : Fin (2*l+1)) :
    ∃ C ≥ 0, ∀ p : Four, p.2 ≠ 0 →
      ∀ g ∈ ({faceAngularY H l j} ∪ Set.range (faceAngularDY H l j) ∪
        Set.range (faceAngularRadialY H l j) : Set Function3),
      FaceCartesianScalarJet (fun q => g q.2) p C (C/‖p.2‖) (C/‖p.2‖^2) := by
  obtain ⟨C,hC,h⟩ := faceAngular_fixed_harmonic_jet H l j
  exact ⟨C,hC, fun p hp g hg => by
    obtain ⟨hs,hV,hD,hW⟩ := h p.2 hp g hg
    exact faceCartesian_spatial_to_four hs hV hD hW⟩

/-- The two ordered coordinate directions in the amplitude plane
`(u,r)`. -/
def faceURPartial (c : Fin 2) (a : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ a q (Fin.cases (1,0) (fun _ => (0,1)) c)

/-- The value/first/second coordinate amplitudes before angular transfer.
Mixed entries correspond directly to the two checked radial-transverse orders. -/
structure FaceURAmplitudeJet (a : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (V D W : ℝ) : Prop where
  value : |a q| ≤ V
  first : ∀ i, |faceURPartial i a q| ≤ D
  second : ∀ i j, |faceURPartial j (faceURPartial i a) q| ≤ W
  smooth : ContDiffAt ℝ 2 a q

/-- The radial argument of a mode amplitude in literal Cartesian
coordinates. -/
def faceCartesianUR (p : Four) : ℝ × ℝ := (p.1, ‖p.2‖)

private theorem faceURPartial_differentiable {a : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (ha : ContDiffAt ℝ 2 a q) (i : Fin 2) : DifferentiableAt ℝ (faceURPartial i a) q :=
  ((ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

private theorem faceCartesianUR_derivative {a : ℝ × ℝ → ℝ} {p : Four}
    (ha : DifferentiableAt ℝ a (faceCartesianUR p))
    (hr : DifferentiableAt ℝ (fun z : Four => ‖z.2‖) p) (i : Index) :
    d4 (a ∘ faceCartesianUR) i p =
      (unit4 i).1 * faceURPartial 0 a (faceCartesianUR p) +
        d4 (fun z : Four => ‖z.2‖) i p * faceURPartial 1 a (faceCartesianUR p) := by
  have hQ : DifferentiableAt ℝ faceCartesianUR p := differentiableAt_fst.prodMk hr
  rw [d4, fderiv_comp p ha hQ, ContinuousLinearMap.comp_apply]
  change fderiv ℝ a (faceCartesianUR p) (fderiv ℝ (fun q : Four => (q.1, ‖q.2‖)) p (unit4 i)) = _
  rw [differentiableAt_fst.fderiv_prodMk hr, (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fderiv]
  change fderiv ℝ a (faceCartesianUR p) ((unit4 i).1,d4 (fun z : Four => ‖z.2‖) i p) = _
  have he : (((unit4 i).1,d4 (fun z : Four => ‖z.2‖) i p) : ℝ × ℝ) =
      (unit4 i).1 • ((1,0) : ℝ × ℝ) + d4 (fun z : Four => ‖z.2‖) i p • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [he,map_add,map_smul,map_smul]
  rfl

/-- The radial substitution into a mode amplitude preserves the
(O(1),O(r^{-1}),O(r^{-2})) coordinate orders. -/
theorem faceCartesianUR_jet {p : Four} {a : ℝ × ℝ → ℝ} {V D W N : ℝ}
    (hp : p.2 ≠ 0)
    (hρ : FaceCartesianScalarJet (fun z => ‖z.2‖) p ‖p.2‖ N (N/‖p.2‖))
    (ha : FaceURAmplitudeJet a (faceCartesianUR p) V (D/‖p.2‖) (W/‖p.2‖^2)) :
    FaceCartesianScalarJet (a ∘ faceCartesianUR) p V
      (((1+N)*D)/‖p.2‖) (((1+N)^2*W + N*D)/‖p.2‖^2) := by
  let ρ := fun z : Four => ‖z.2‖
  have hQ : ContDiffAt ℝ 2 faceCartesianUR p := contDiffAt_fst.prodMk hρ.smooth
  have hρD := hρ.smooth.differentiableAt two_ne_zero
  have hu (i : Fin 2) := faceURPartial_differentiable ha.smooth i
  have huQ (i : Fin 2) : DifferentiableAt ℝ (fun q => faceURPartial i a (faceCartesianUR q)) p :=
    (hu i).comp p (hQ.differentiableAt two_ne_zero)
  have hRad (i : Index) : d4 (a ∘ faceCartesianUR) i =ᶠ[𝓝 p] fun q =>
      (unit4 i).1 * faceURPartial 0 a (faceCartesianUR q) +
        d4 ρ i q * faceURPartial 1 a (faceCartesianUR q) := by
    have hNear := (hQ.continuousAt.tendsto.eventually (ha.smooth.eventually
      (by norm_num : (2 : ℕ∞ω) ≠ ∞)))
    filter_upwards [hNear, hρ.smooth.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)] with q hq hρq
    exact faceCartesianUR_derivative (hq.differentiableAt two_ne_zero)
      (hρq.differentiableAt two_ne_zero) i
  refine ⟨ha.value, ?_, ?_, ha.smooth.comp p hQ⟩
  · intro i
    rw [faceCartesianUR_derivative (ha.smooth.differentiableAt two_ne_zero) hρD]
    exact (abs_add_le_of_bounds (abs_mul_le_of_bounds (faceCartesian_time_axis_bound i) (ha.first 0))
      (abs_mul_le_of_bounds (hρ.first i) (ha.first 1))).trans_eq (by ring)
  · intro i j
    have hG : d4 (d4 (a ∘ faceCartesianUR) i) j p = d4 (fun q =>
        (unit4 i).1 * faceURPartial 0 a (faceCartesianUR q) +
          d4 ρ i q * faceURPartial 1 a (faceCartesianUR q)) j p :=
      congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 j)) ((hRad i).fderiv_eq (𝕜 := ℝ))
    have hρddi : DifferentiableAt ℝ (d4 ρ i) p := differentiableAt_d4 hρ.smooth i
    have hC : DifferentiableAt ℝ (fun q => (unit4 i).1 * faceURPartial 0 a (faceCartesianUR q)) p :=
      (huQ 0).const_mul _
    have hP : DifferentiableAt ℝ (fun q => d4 ρ i q * faceURPartial 1 a (faceCartesianUR q)) p :=
      hρddi.mul (huQ 1)
    have hBounds (b : Fin 2) : |d4 (fun q => faceURPartial b a (faceCartesianUR q)) j p| ≤
        (1+N)*(W/‖p.2‖^2) := by
      change |d4 (faceURPartial b a ∘ faceCartesianUR) j p| ≤ _
      rw [faceCartesianUR_derivative (hu b) hρD]
      exact (abs_add_le_of_bounds
        (abs_mul_le_of_bounds (faceCartesian_time_axis_bound j) (ha.second b 0))
        (abs_mul_le_of_bounds (hρ.first j) (ha.second b 1))).trans_eq (by ring)
    rw [hG, faceD4_add hC hP,
      faceD4_const_mul (huQ 0) _ j, d4_mul hρddi (huQ 1)]
    exact (abs_add_le_of_bounds (abs_mul_le_of_bounds (faceCartesian_time_axis_bound i) (hBounds 0))
      (abs_add_le_of_bounds (abs_mul_le_of_bounds (hρ.second i j) (ha.first 1))
        (abs_mul_le_of_bounds (hρ.first i) (hBounds 1)))).trans_eq (by
      field_simp [norm_ne_zero_iff.mpr hp]
      ring)

/-- Addition of componentwise coordinate jet bounds. -/
theorem faceCartesianScalarJet_add {p : Four} {f g : Function4} {V D W V' D' W' : ℝ}
    (hf : FaceCartesianScalarJet f p V D W) (hg : FaceCartesianScalarJet g p V' D' W') :
    FaceCartesianScalarJet (fun q => f q + g q) p (V+V') (D+D') (W+W') := by
  refine ⟨abs_add_le_of_bounds hf.value hg.value, ?_, ?_, hf.smooth.add hg.smooth⟩
  · intro i
    rw [faceD4_add (hf.smooth.differentiableAt two_ne_zero) (hg.smooth.differentiableAt two_ne_zero)]
    exact abs_add_le_of_bounds (hf.first i) (hg.first i)
  · intro i j
    have he : d4 (fun q => f q + g q) i =ᶠ[𝓝 p] fun q => d4 f i q + d4 g i q := by
      filter_upwards [hf.smooth.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞),
        hg.smooth.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)] with q hfq hgq
      exact faceD4_add (hfq.differentiableAt two_ne_zero) (hgq.differentiableAt two_ne_zero) i
    have hD : d4 (d4 (fun q => f q + g q) i) j p = d4 (fun q => d4 f i q + d4 g i q) j p :=
      congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 j)) (he.fderiv_eq (𝕜 := ℝ))
    rw [hD, faceD4_add (differentiableAt_d4 hf.smooth i) (differentiableAt_d4 hg.smooth i)]
    exact abs_add_le_of_bounds (hf.second i j) (hg.second i j)

/-- Product rule retaining all of the coordinate first and second jets. -/
theorem faceCartesianScalarJet_mul {p : Four} {f g : Function4} {V D W V' D' W' : ℝ}
    (hf : FaceCartesianScalarJet f p V D W) (hg : FaceCartesianScalarJet g p V' D' W') :
    FaceCartesianScalarJet (fun q => f q * g q) p (V*V') (D*V'+V*D') (W*V'+2*(D*D')+V*W') := by
  have hF := hf.smooth.differentiableAt two_ne_zero
  have hG := hg.smooth.differentiableAt two_ne_zero
  refine ⟨abs_mul_le_of_bounds hf.value hg.value, ?_, ?_, hf.smooth.mul hg.smooth⟩
  · intro i
    rw [d4_mul hF hG]
    exact abs_add_le_of_bounds (abs_mul_le_of_bounds (hf.first i) hg.value)
      (abs_mul_le_of_bounds hf.value (hg.first i))
  · intro i j
    have he : d4 (fun q => f q * g q) i =ᶠ[𝓝 p]
        fun q => d4 f i q * g q + f q * d4 g i q := by
      filter_upwards [hf.smooth.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞),
        hg.smooth.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)] with q hfq hgq
      exact d4_mul (hfq.differentiableAt two_ne_zero) (hgq.differentiableAt two_ne_zero) i
    have hD : d4 (d4 (fun q => f q * g q) i) j p =
        d4 (fun q => d4 f i q * g q + f q * d4 g i q) j p :=
      congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 j)) (he.fderiv_eq (𝕜 := ℝ))
    have hDf := differentiableAt_d4 hf.smooth i
    have hDg := differentiableAt_d4 hg.smooth i
    have hLeft : DifferentiableAt ℝ (fun q => d4 f i q * g q) p := hDf.mul hG
    have hRight : DifferentiableAt ℝ (fun q => f q * d4 g i q) p := hF.mul hDg
    rw [hD, faceD4_add hLeft hRight, d4_mul hDf hG, d4_mul hF hDg]
    exact (abs_add_le_of_bounds (abs_add_le_of_bounds
      (abs_mul_le_of_bounds (hf.second i j) hg.value)
      (abs_mul_le_of_bounds (hf.first i) (hg.first j)))
      (abs_add_le_of_bounds (abs_mul_le_of_bounds (hf.first j) (hg.first i))
        (abs_mul_le_of_bounds hf.value (hg.second i j)))).trans_eq (by ring)

private theorem faceCartesianScalarJet_mono {p : Four} {f : Function4} {V D W V' D' W' : ℝ}
    (h : FaceCartesianScalarJet f p V D W) (hV : V ≤ V') (hD : D ≤ D') (hW : W ≤ W') :
    FaceCartesianScalarJet f p V' D' W' :=
  ⟨h.value.trans hV, fun i => (h.first i).trans hD, fun i j => (h.second i j).trans hW, h.smooth⟩

private def faceCartesianAssemble (v : Index → Function4) (p : Four) : Four :=
  ∑ i, v i p • unit4 i

private theorem faceCartesianAssemble_components (v : Index → Function4) (i : Index) :
    (fun p => at4 (faceCartesianAssemble v p) i) = v i := by
  have hUnit (j : Index) : at4 (unit4 j) i = if i = j then 1 else 0 := by
    simpa only [QG.Scalar.Geometry.Gauge.matrixOf_apply, ContinuousLinearMap.id_apply,
      Matrix.one_apply] using congrArg (fun M : Tensor => M i j) QG.Scalar.Geometry.Gauge.matrixOf_id
  funext p
  rw [← coordinate_apply]
  simp only [faceCartesianAssemble, map_sum, map_smul, smul_eq_mul, coordinate_apply, hUnit]
  simp [mul_ite]

private theorem faceCartesianAssemble_jet {p : Four} {v : Index → Function4} {V D W : ℝ}
    (h : ∀ i, FaceCartesianScalarJet (v i) p V D W) :
    FaceMoveDisplacementCoordinateBound (faceCartesianAssemble v) p V D W :=
  ⟨fun i => by simpa only [congrFun (faceCartesianAssemble_components v i) p] using (h i).value,
    fun i a => by rw [faceCartesianAssemble_components]; exact (h a).first i,
    fun i j a => by rw [faceCartesianAssemble_components]; exact (h a).second i j,
    ContDiffAt.sum fun i _ => (h i).smooth.smul contDiffAt_const⟩

/-- The literal polar displacement transferred to `(u,x)`, with mode
amplitudes `α, β, r*y`. The spatial vector is `β Y ω + (r*y) D Y`. -/
def faceFixedHarmonicCartesian (H : Harmonics) (l : ℕ) (j : Fin (2*l+1))
    (α β Z : ℝ × ℝ → ℝ) : Four → Four :=
  faceCartesianAssemble (Fin.cases
    (fun p => α (faceCartesianUR p) * faceAngularY H l j p.2)
    (fun i p => β (faceCartesianUR p) * faceAngularRadialY H l j i p.2 +
      Z (faceCartesianUR p) * faceAngularDY H l j i p.2))

/-- The literal fixed-harmonic Cartesian displacement has the coordinate
orders needed for the moved compact Ward estimate. The constants `N` and
`C` are respectively the radius and fixed-harmonic constants. -/
theorem faceFixedHarmonicCartesian_jet {H : Harmonics} {l : ℕ} {j : Fin (2*l+1)}
    {p : Four} {α β Z : ℝ × ℝ → ℝ} {V D W N C : ℝ} (hp : p.2 ≠ 0)
    (hR : FaceCartesianScalarJet (fun q => ‖q.2‖) p ‖p.2‖ N (N/‖p.2‖))
    (hY : ∀ g ∈ ({faceAngularY H l j} ∪ Set.range (faceAngularDY H l j) ∪
        Set.range (faceAngularRadialY H l j) : Set Function3),
      FaceCartesianScalarJet (fun q => g q.2) p C (C/‖p.2‖) (C/‖p.2‖^2))
    (hα : FaceURAmplitudeJet α (faceCartesianUR p) V (D/‖p.2‖) (W/‖p.2‖^2))
    (hβ : FaceURAmplitudeJet β (faceCartesianUR p) V (D/‖p.2‖) (W/‖p.2‖^2))
    (hZ : FaceURAmplitudeJet Z (faceCartesianUR p) V (D/‖p.2‖) (W/‖p.2‖^2)) :
    let A := (1+N)*D
    let B := (1+N)^2*W + N*D
    FaceMoveDisplacementCoordinateBound (faceFixedHarmonicCartesian H l j α β Z) p
      (2*C*V) ((2*C*(A+V))/‖p.2‖) ((2*C*(B+2*A+V))/‖p.2‖^2) := by
  intro A B
  have hMul {a : ℝ × ℝ → ℝ} {g : Function3}
      (hA : FaceURAmplitudeJet a (faceCartesianUR p) V (D/‖p.2‖) (W/‖p.2‖^2))
      (hg : g ∈ ({faceAngularY H l j} ∪ Set.range (faceAngularDY H l j) ∪
        Set.range (faceAngularRadialY H l j) : Set Function3)) :
      FaceCartesianScalarJet (fun q => a (faceCartesianUR q) * g q.2) p
        (C*V) ((C*(A+V))/‖p.2‖) ((C*(B+2*A+V))/‖p.2‖^2) := by
    convert faceCartesianScalarJet_mul (faceCartesianUR_jet hp hR hA) (hY g hg) using 1
    · rfl
    · ring
    · dsimp only [A]
      ring
    · dsimp only [B, A]
      field_simp [norm_ne_zero_iff.mpr hp]
  have h0 := hMul hα (show faceAngularY H l j ∈ _ from Or.inl (Or.inl rfl))
  have hWider {f g : Function4}
      (hf : FaceCartesianScalarJet f p (C*V) ((C*(A+V))/‖p.2‖) ((C*(B+2*A+V))/‖p.2‖^2))
      (hg : FaceCartesianScalarJet g p (C*V) ((C*(A+V))/‖p.2‖) ((C*(B+2*A+V))/‖p.2‖^2)) :
      FaceCartesianScalarJet (fun q => f q + g q) p
        (2*C*V) ((2*C*(A+V))/‖p.2‖) ((2*C*(B+2*A+V))/‖p.2‖^2) := by
    convert faceCartesianScalarJet_add hf hg using 1 <;> ring
  apply faceCartesianAssemble_jet
  intro i
  cases i using Fin.cases with
  | zero =>
    have h₀V := (abs_nonneg _).trans h0.value
    have h₀D := (abs_nonneg _).trans (h0.first 0)
    have h₀W := (abs_nonneg _).trans (h0.second 0 0)
    exact faceCartesianScalarJet_mono h0 (by linarith)
      ((le_add_of_nonneg_right h₀D).trans_eq (by ring))
      ((le_add_of_nonneg_right h₀W).trans_eq (by ring))
  | succ i => exact hWider (hMul hβ (Or.inr ⟨i,rfl⟩)) (hMul hZ (Or.inl (Or.inr ⟨i,rfl⟩)))

private theorem faceCartesian_d4_eventuallyEq {p : Four} {f g : Function4}
    (h : f =ᶠ[𝓝 p] g) (i : Index) : d4 f i =ᶠ[𝓝 p] d4 g i :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hq => congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 i)) hq

private theorem faceCartesianScalarJet_sum {p : Four} {f : Index → Function4} {V D W : ℝ}
    (h : ∀ a, FaceCartesianScalarJet (f a) p V D W) :
    FaceCartesianScalarJet (fun q => ∑ a, f a q) p (4*V) (4*D) (4*W) := by
  have hD (i : Index) : d4 (fun q => ∑ a, f a q) i =ᶠ[𝓝 p] fun q => ∑ a, d4 (f a) i q := by
    have hs : ∀ᶠ q in 𝓝 p, ∀ a, ContDiffAt ℝ 2 (f a) q :=
      eventually_all.mpr (fun a => (h a).smooth.eventually (by norm_num))
    filter_upwards [hs] with q hq
    exact d4_sum Finset.univ (fun a _ => (hq a).differentiableAt two_ne_zero) i
  refine ⟨abs_sum4_le_of_bounds (fun a => (h a).value),
    fun i => ?_, fun i j => ?_, ContDiffAt.sum (fun a _ => (h a).smooth)⟩
  · rw [(hD i).self_of_nhds]
    exact abs_sum4_le_of_bounds (fun a => (h a).first i)
  · rw [(faceCartesian_d4_eventuallyEq (hD i) j).self_of_nhds,
      d4_sum Finset.univ (fun a _ => differentiableAt_d4 (h a).smooth i)]
    exact abs_sum4_le_of_bounds (fun a => (h a).second i j)

private theorem faceCartesian_comp_d4 {p : Four} {f : Function4} {Q : Four → Four}
    (hf : DifferentiableAt ℝ f (Q p)) (hQ : DifferentiableAt ℝ Q p) (i : Index) :
    d4 (f ∘ Q) i p = ∑ a, d4 (coordinate a ∘ Q) i p * d4 f a (Q p) := by
  simpa only [d4_coord hQ] using d4_chain hf hQ i

/-- Componentwise two-jet estimate for the change of chart, with bounds
(J,K) for the first and second coordinate derivatives of (Q). -/
theorem faceCartesianScalarJet_comp {p : Four} {f : Function4} {Q : Four → Four}
    {V D W J K : ℝ} (hf : FaceCartesianScalarJet f (Q p) V D W)
    (hQ : ContDiffAt ℝ 2 Q p)
    (hJ : ∀ a i, |d4 (coordinate a ∘ Q) i p| ≤ J)
    (hK : ∀ a i j, |d4 (d4 (coordinate a ∘ Q) i) j p| ≤ K) :
    FaceCartesianScalarJet (f ∘ Q) p V (4*J*D) (4*K*D+16*J^2*W) := by
  have hQd := hQ.differentiableAt two_ne_zero
  refine ⟨hf.value, ?_, ?_, hf.smooth.comp p hQ⟩
  · intro i
    rw [faceCartesian_comp_d4 (hf.smooth.differentiableAt two_ne_zero) hQd]
    exact (abs_sum4_le_of_bounds fun a => abs_mul_le_of_bounds (hJ a i) (hf.first a)).trans_eq
      (by ring)
  · intro i j
    let U (a : Index) := d4 (coordinate a ∘ Q) i
    let G (a : Index) := d4 f a ∘ Q
    have hU (a : Index) : DifferentiableAt ℝ (U a) p :=
      differentiableAt_d4 ((coordinate a).contDiff.contDiffAt.comp p hQ) i
    have hG (a : Index) : DifferentiableAt ℝ (G a) p :=
      (differentiableAt_d4 hf.smooth a).comp p hQd
    have he : d4 (f ∘ Q) i =ᶠ[𝓝 p] fun q => ∑ a, U a q * G a q := by
      have hgNear := hQ.continuousAt.tendsto.eventually (hf.smooth.eventually (by norm_num))
      filter_upwards [hQ.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞), hgNear] with q hq hgq
      exact faceCartesian_comp_d4 (hgq.differentiableAt two_ne_zero)
        (hq.differentiableAt two_ne_zero) i
    have hGjet (a : Index) : |d4 (G a) j p| ≤ 4*(J*W) := by
      rw [show G a = d4 f a ∘ Q from rfl, faceCartesian_comp_d4
        (differentiableAt_d4 hf.smooth a) hQd]
      exact abs_sum4_le_of_bounds fun b => abs_mul_le_of_bounds (hJ b j) (hf.second a b)
    rw [(faceCartesian_d4_eventuallyEq he j).self_of_nhds,
      d4_sum Finset.univ (f := fun a q => U a q * G a q) (fun a _ => (hU a).mul (hG a))]
    refine (abs_sum4_le_of_bounds (B := K*D+J*(4*(J*W))) (fun a => ?_)).trans_eq (by ring)
    rw [d4_mul (hU a) (hG a)]
    exact abs_add_le_of_bounds (abs_mul_le_of_bounds (hK a i j) (hf.first a))
      (abs_mul_le_of_bounds (hJ a i) (hGjet a))

/-- The component expression of a displacement in the signed chart,
with base change (Q) and the frame transition (M) in signed coordinates. -/
def faceSignedCartesianDisplacement (Q : Four → Four) (M : Metric4)
    (X : Four → Four) : Four → Four :=
  faceCartesianAssemble (fun a q => ∑ b, M q a b * at4 (X (Q q)) b)

/-- Given the transition bounds at the same physical radius (r = ‖(Q p).2‖),
transfer the Cartesian displacement estimate to the literal signed-chart
germ. The frame transition is the one acting on displacement components. -/
theorem faceSignedCartesianDisplacement_jet {p : Four} {Q X Xsigned : Four → Four}
    {M : Metric4} {V D W J K L : ℝ} (hp : (Q p).2 ≠ 0)
    (hQ : ContDiffAt ℝ 2 Q p)
    (hJ : ∀ a i, |d4 (coordinate a ∘ Q) i p| ≤ J)
    (hK : ∀ a i j, |d4 (d4 (coordinate a ∘ Q) i) j p| ≤ K/‖(Q p).2‖)
    (hM : ∀ a b, FaceCartesianScalarJet (fun q => M q a b) p L
      (L/‖(Q p).2‖) (L/‖(Q p).2‖^2))
    (hX : FaceMoveDisplacementCoordinateBound X (Q p) V (D/‖(Q p).2‖) (W/‖(Q p).2‖^2))
    (hSigned : faceSignedCartesianDisplacement Q M X =ᶠ[𝓝 p] Xsigned) :
    let A := 4*J*D
    let B := 4*K*D+16*J^2*W
    FaceMoveDisplacementCoordinateBound Xsigned p (4*L*V)
      ((4*L*(V+A))/‖(Q p).2‖) ((4*L*(V+2*A+B))/‖(Q p).2‖^2) := by
  intro A B
  let r := ‖(Q p).2‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hp
  have hComp (b : Index) : FaceCartesianScalarJet (fun q => at4 (X (Q q)) b) p
      V (A/r) (B/r^2) := by
    have hb : FaceCartesianScalarJet (fun q => at4 (X q) b) (Q p) V (D/r) (W/r^2) :=
      ⟨hX.value b, fun i => hX.first i b, fun i j => hX.second i j b,
        faceVectorComponent_contDiffAt hX.smooth b⟩
    convert faceCartesianScalarJet_comp hb hQ hJ hK using 1
    · rfl
    · dsimp only [A]
      ring
    · dsimp only [B]
      field_simp [hr]
      ring
  have hAsm : FaceMoveDisplacementCoordinateBound (faceSignedCartesianDisplacement Q M X) p
      (4*L*V) ((4*L*(V+A))/r) ((4*L*(V+2*A+B))/r^2) := by
    apply faceCartesianAssemble_jet
    intro a
    have hProd (b : Index) := faceCartesianScalarJet_mul (hM a b) (hComp b)
    convert faceCartesianScalarJet_sum hProd using 1
    · ring
    · ring
    · field_simp [hr]
      ring
  have he (a : Index) : (fun q => at4 (faceSignedCartesianDisplacement Q M X q) a) =ᶠ[𝓝 p]
      fun q => at4 (Xsigned q) a := hSigned.mono fun q hq => congrArg (fun v => at4 v a) hq
  refine ⟨fun a => ?_, fun i a => ?_, fun i j a => ?_,
    hAsm.smooth.congr_of_eventuallyEq hSigned.symm⟩
  · simpa only [hSigned.self_of_nhds] using hAsm.value a
  · simpa only [(faceCartesian_d4_eventuallyEq (he a) i).self_of_nhds] using hAsm.first i a
  · simpa only [(faceCartesian_d4_eventuallyEq
      (faceCartesian_d4_eventuallyEq (he a) i) j).self_of_nhds] using hAsm.second i j a

/-- Ordinary one-variable slice derivative in the specified `(u,r)` direction. -/
def faceURSliceDerivative (i : Fin 2) (a : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  Fin.cases (deriv (fun u => a (u,q.2)) q.1)
    (fun _ => deriv (fun r => a (q.1,r)) q.2) i

/-- Identify the first Cartesian amplitude-plane partial with the slice
derivative used by the anchored-integral formulas. -/
theorem faceURPartial_eq_slice {a : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a q) (i : Fin 2) :
    faceURPartial i a q = faceURSliceDerivative i a q := by
  rcases q with ⟨u,r⟩
  cases i using Fin.cases with
  | zero =>
    exact (ha.hasFDerivAt.comp_hasDerivAt u (f := fun t => (t,r))
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u r))).deriv.symm
  | succ i =>
    exact (ha.hasFDerivAt.comp_hasDerivAt r (f := fun t => (u,t))
      ((hasDerivAt_const r u).prodMk (hasDerivAt_id' r))).deriv.symm

/-- Identify both differentiated orders of the mixed amplitude partials.
The local joint regularity justifies agreement of the inner derivatives
on a neighborhood before taking the outer one. -/
theorem faceURPartial_second_eq_slice {a : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (ha : ContDiffAt ℝ 2 a q) (i j : Fin 2) :
    faceURPartial j (faceURPartial i a) q =
      faceURSliceDerivative j (faceURSliceDerivative i a) q := by
  have he : faceURPartial i a =ᶠ[𝓝 q] faceURSliceDerivative i a := by
    filter_upwards [ha.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)] with z hz
    exact faceURPartial_eq_slice (hz.differentiableAt two_ne_zero) i
  have h := he.fderiv_eq (𝕜 := ℝ)
  calc
    _ = faceURPartial j (faceURSliceDerivative i a) q := by rw [faceURPartial, faceURPartial, h]
    _ = _ := faceURPartial_eq_slice
      ((faceURPartial_differentiable ha i).congr_of_eventuallyEq he.symm) j

/-- Assemble the amplitude predicate from the radial and transverse
one-variable prices, with both mixed orders retained. -/
theorem faceURAmplitudeJet_of_slices {a : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {V D W : ℝ}
    (ha : ContDiffAt ℝ 2 a q) (hV : |a q| ≤ V)
    (hD : ∀ i, |faceURSliceDerivative i a q| ≤ D)
    (hW : ∀ i j, |faceURSliceDerivative j (faceURSliceDerivative i a) q| ≤ W) :
    FaceURAmplitudeJet a q V D W :=
  ⟨hV, fun i => by simpa only [faceURPartial_eq_slice (ha.differentiableAt two_ne_zero)] using hD i,
    fun i j => by simpa only [faceURPartial_second_eq_slice ha] using hW i j, ha⟩

/-- The actual three amplitudes used for the Cartesian displacement,
ordered as the anchored transverse shift, trace reset, and weighted
angular shift. -/
def faceRimCartesianAmplitudes (a R : ℝ) (k hrr hrA τ : ℝ → ℝ → ℝ) :
    Fin 3 → ℝ × ℝ → ℝ :=
  Fin.cases (fun q => faceRimAlpha R (k q.1) (hrr q.1) q.2) (Fin.cases
    (fun q => faceRimRadial a R (k q.1) (hrr q.1) (hrA q.1) (τ q.1) q.2)
    (fun _ q => q.2 * faceRimAngular R (k q.1) (hrr q.1) (hrA q.1) q.2))

private theorem faceRimCartesian_contDiffOn_primitive {U I : Set ℝ} {R : ℝ}
    {f : ℝ × ℝ → ℝ} (hU : IsOpen U) (hI : IsOpen I) (hOrd : OrdConnected I)
    (hR : R ∈ I) (hf : ContDiffOn ℝ 2 f (U ×ˢ I)) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ => ∫ t in R..q.2, f (q.1,t)) (U ×ˢ I) :=
  QG.Scalar.Geometry.Dirichlet.contDiffOn_signedParameterIntegral
    (f := fun z : (ℝ × ℝ) × ℝ => f (z.1.1,z.2))
    (hU.prod hI) hI hOrd (hf.comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn
      (fun _ hz => ⟨hz.1.1,hz.2⟩)) contDiffOn_const contDiffOn_snd
    (fun _ _ => hR) (fun _ h => h.2)

/-- Joint regularity of the literal solved amplitudes on an open positive
radial strip containing the rim. No derivative prices are consumed in
this regularity argument. -/
theorem faceRimCartesianAmplitudes_contDiffOn {U I : Set ℝ} {a R : ℝ}
    {k hrr hrA τ : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hOrd : OrdConnected I)
    (hR : R ∈ I) (hPositive : I ⊆ Ioi 0)
    (hk : ContDiffOn ℝ 2 (Function.uncurry k) (U ×ˢ I))
    (hh : ContDiffOn ℝ 2 (Function.uncurry hrr) (U ×ˢ I))
    (hm : ContDiffOn ℝ 2 (Function.uncurry hrA) (U ×ˢ I))
    (hτ : ContDiffOn ℝ 2 (Function.uncurry τ) (U ×ˢ I))
    (hn : ∀ q : ℝ × ℝ, q ∈ U ×ˢ I → k q.1 q.2 ≠ 0) (b : Fin 3) :
    ContDiffOn ℝ 2 (faceRimCartesianAmplitudes a R k hrr hrA τ b) (U ×ˢ I) := by
  have hα : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ => faceRimAlpha R (k q.1) (hrr q.1) q.2) (U ×ˢ I) :=
    faceRimCartesian_contDiffOn_primitive hU hI hOrd hR
      (hh.div (contDiffOn_const.mul hk) (fun q hq => mul_ne_zero (by norm_num) (hn q hq)))
  have hy : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ => faceRimAngular R (k q.1) (hrr q.1) (hrA q.1) q.2) (U ×ˢ I) :=
    faceRimCartesian_contDiffOn_primitive hU hI hOrd hR
      (((hk.mul hα).sub hm).div ((contDiffOn_snd (E := ℝ)).pow 2)
        (fun q hq => pow_ne_zero 2 ((hPositive hq.2).ne')))
  have hZ := contDiffOn_snd.mul hy
  cases b using Fin.cases with
  | zero => exact hα
  | succ b =>
    cases b using Fin.cases with
    | zero => exact (contDiffOn_const.mul hZ).sub ((contDiffOn_snd.mul hτ).div_const 4)
    | succ _ => exact hZ

/-- Specialization to the literal rim integrals and normalized project
harmonic. The signed chart may consume this vector's Cartesian estimate. -/
def faceRimFixedHarmonicCartesian (l : ℕ) (j : Fin (2*l+1))
    (R : ℝ) (k hrr hrA τ : ℝ → ℝ → ℝ) : Four → Four :=
  let F := faceRimCartesianAmplitudes ((l : ℝ)*(l+1)) R k hrr hrA τ
  faceFixedHarmonicCartesian QG.Scalar.Barriers.modes l j (F 0) (F 1) (F 2)

/-- The anchored rim-gauge displacement has the moved-compact Cartesian
orders. The one-variable prices here are for precisely the functions in
the checked radial and transverse gauge theorems. The two constants
from angular rescaling are independent of the rim radius and inputs. -/
theorem faceRimFixedHarmonicCartesian_jet (l : ℕ) (j : Fin (2*l+1)) :
    ∃ N ≥ 0, ∃ C ≥ 0,
      ∀ (p : Four) (R : ℝ) (k hrr hrA τ : ℝ → ℝ → ℝ) (V D W : ℝ),
        p.2 ≠ 0 →
        (∀ b, let f := faceRimCartesianAmplitudes ((l : ℝ)*(l+1)) R k hrr hrA τ b
          let q := faceCartesianUR p
          ContDiffAt ℝ 2 f q ∧ |f q| ≤ V ∧
            (∀ i, |faceURSliceDerivative i f q| ≤ D/‖p.2‖) ∧
            (∀ i j, |faceURSliceDerivative j (faceURSliceDerivative i f) q| ≤ W/‖p.2‖^2)) →
        let A := (1+N)*D
        let B := (1+N)^2*W+N*D
        FaceMoveDisplacementCoordinateBound (faceRimFixedHarmonicCartesian l j R k hrr hrA τ) p
          (2*C*V) ((2*C*(A+V))/‖p.2‖) ((2*C*(B+2*A+V))/‖p.2‖^2) := by
  obtain ⟨N,hN,hR⟩ := faceCartesian_radius_jet
  obtain ⟨C,hC,hY⟩ := faceAngular_fixed_harmonic_coordinate_jet QG.Scalar.Barriers.modes l j
  refine ⟨N,hN,C,hC,fun p R k hrr hrA τ V D W hp h => ?_⟩
  have hJet (b : Fin 3) := faceURAmplitudeJet_of_slices (h b).1 (h b).2.1 (h b).2.2.1 (h b).2.2.2
  exact faceFixedHarmonicCartesian_jet hp (hR p hp) (hY p hp) (hJet 0) (hJet 1) (hJet 2)

end QG.Scalar.Laboratory
