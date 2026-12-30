import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiData

/-! Local regularity of the coefficients and boundary term in the
relative potential variation. -/

noncomputable section

open Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric)
open QG.Canonical.BH.Late (lowerPotential)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

private theorem part_smoothAt {f : Radial} {p : Plane} (hf : ContDiffAt ℝ ∞ f p) (j : Idx) :
    ContDiffAt ℝ ∞ (part j f) p :=
  relative_fderiv_smoothAt hf (planeUnit j)

theorem contraction_smoothAt {A B : Base} {p : Plane}
    (hA : ContDiffAt ℝ ∞ A p) (hB : ContDiffAt ℝ ∞ B p) :
    ContDiffAt ℝ ∞ (fun q => contraction (A q) (B q)) p := by
  unfold contraction
  exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    ((contDiffAt_block2_iff.mp hA) j k).mul ((contDiffAt_block2_iff.mp hB) j k)

private theorem raised_smoothAt {g : Base} {f : Radial} {p : Plane}
    (hg : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p) (hf : ContDiffAt ℝ ∞ f p) (j : Idx) :
    ContDiffAt ℝ ∞ (fun q => raised g f q j) p := by
  simp only [raised, Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun k _ => ((contDiffAt_block2_iff.mp hg) j k).mul (part_smoothAt hf k)

private theorem laplace_smoothAt {g : Base} {f : Radial} {p : Plane}
    (hg : ContDiffAt ℝ ∞ g p) (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p)
    (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (laplace g f) p := by
  have hG := contDiffAt_block2_iff.mp hg
  have hI := contDiffAt_block2_iff.mp hInv
  have hΓ (a b c : Idx) : ContDiffAt ℝ ∞ (fun q => Γ₂ g q a b c) p := by
    unfold Γ₂
    apply ContDiffAt.div_const
    exact ContDiffAt.sum fun k _ => (hI a k).mul
      (((part_smoothAt (hG k c) b).add (part_smoothAt (hG k b) c)).sub
        (part_smoothAt (hG b c) k))
  have hH : ContDiffAt ℝ ∞ (Hess g f) p := by
    apply contDiffAt_block2_iff.mpr
    intro a b
    simp only [Hess, Matrix.of_apply]
    exact (part_smoothAt (part_smoothAt hf b) a).sub
      (ContDiffAt.sum fun k _ => (hΓ k a b).mul (part_smoothAt hf k))
  exact contraction_smoothAt hInv hH

theorem scalarWeight_smoothAt (i : ModeIndex) {h : Radial} {p : Plane}
    (hp : 0 < p.2) (hh : ContDiffAt ℝ ∞ h p) : ContDiffAt ℝ ∞ (scalarWeight i h) p := by
  unfold scalarWeight
  by_cases hs : i.type = .scalar
  · simp only [hs, ite_true]
    exact hh.div contDiffAt_snd hp.ne'
  · simpa only [hs, ite_false] using
      (contDiffAt_const (x := p) (𝕜 := ℝ) (n := ∞) (c := (0 : ℝ)))

private theorem eTerm_gradient_smoothAt {g : Base} {p : Plane} (i : ModeIndex)
    (hf : ContDiffAt ℝ ∞ (F₂ g Prod.snd) p) (hlt : F₂ g Prod.snd p < 1) :
    ContDiffAt ℝ ∞ (fun q => eTerm i.type i.degree (F₂ g Prod.snd q)) p :=
  (relative_eTerm_analyticAt i hlt).contDiffAt.fun_comp p hf

private theorem potentialSlope_smoothAt {g : Base} {p : Plane} (i : ModeIndex)
    (hf : ContDiffAt ℝ ∞ (F₂ g Prod.snd) p) (hlt : F₂ g Prod.snd p < 1) (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (potentialSlope g i) p := by
  unfold potentialSlope
  simp only [deriv_div_const]
  exact ((relative_eTerm_deriv_smoothAt i hlt).fun_comp p hf).div
    (contDiffAt_snd.pow 2) (pow_ne_zero _ hp.ne')

theorem F₂_smoothAt {g : Base} {p : Plane}
    (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p) :
    ContDiffAt ℝ ∞ (F₂ g Prod.snd) p := by
  unfold F₂
  exact ContDiffAt.sum fun j _ => (raised_smoothAt hInv contDiffAt_snd j).mul
    (part_smoothAt contDiffAt_snd j)

private theorem vacMetric_F₂_lt_one {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5)
    {p : Plane} (hp : 0 < p.2) : F₂ (vacMetric 1 b) Prod.snd p < 1 := by
  rw [relative_radius_gradient hb]
  exact sub_lt_self _ (div_pos (by norm_num) hp)

theorem radiusCoefficient_smoothAt_of_inverse {g : Base} {p : Plane}
    (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p) (hlt : F₂ g Prod.snd p < 1)
    (i : ModeIndex) {h : Radial} (hp : 0 < p.2) (hh : ContDiffAt ℝ ∞ h p) (j : Idx) :
    ContDiffAt ℝ ∞ (radiusCoefficient g i h j) p := by
  unfold radiusCoefficient
  exact ((contDiffAt_const.mul hh).mul (potentialSlope_smoothAt i (F₂_smoothAt hInv) hlt hp) |>.mul
    (raised_smoothAt hInv contDiffAt_snd j)).sub
      (raised_smoothAt hInv (scalarWeight_smoothAt i hp hh) j)

theorem radiusCoefficient_smoothAt {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5)
    (i : ModeIndex) {h : Radial} {p : Plane} (hp : 0 < p.2) (hh : ContDiffAt ℝ ∞ h p) (j : Idx) :
    ContDiffAt ℝ ∞ (radiusCoefficient (vacMetric 1 b) i h j) p :=
  radiusCoefficient_smoothAt_of_inverse (relative_inverse_smoothAt hb hp) (vacMetric_F₂_lt_one hb hp)
    i hp hh j

theorem radiusCoefficient_smooth {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5)
    (i : ModeIndex) {N : Set Plane} {h : Radial} (hN : IsOpen N) (hp : ∀ p ∈ N, 0 < p.2)
    (hh : ContDiffOn ℝ ∞ h N) (j : Idx) :
    ContDiffOn ℝ ∞ (radiusCoefficient (vacMetric 1 b) i h j) N :=
  fun p hP => (radiusCoefficient_smoothAt hb i (hp p hP) (hh.contDiffAt (hN.mem_nhds hP)) j).contDiffWithinAt

theorem jacobiRadius_smoothAt {g : Base} {p : Plane}
    (hG : ContDiffAt ℝ ∞ g p) (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p)
    (hlt : F₂ g Prod.snd p < 1) (i : ModeIndex) {h : Radial}
    (hp : 0 < p.2) (hh : ContDiffAt ℝ ∞ h p) : ContDiffAt ℝ ∞ (jacobiRadius g i h) p := by
  have hL := laplace_smoothAt hG hInv contDiffAt_snd
  have hDiv : ContDiffAt ℝ ∞ (planeDivergence (radiusCoefficient g i h)) p :=
    ContDiffAt.sum fun j _ => part_smoothAt (radiusCoefficient_smoothAt_of_inverse hInv hlt i hp hh j) j
  exact (((contDiffAt_const.mul hh).mul (eTerm_gradient_smoothAt i (F₂_smoothAt hInv) hlt) |>.div
    (contDiffAt_snd.pow 3) (pow_ne_zero _ hp.ne')).sub
      (((scalarWeight_smoothAt i hp hh).mul hL).div contDiffAt_snd hp.ne')).sub hDiv

theorem jacobiRadius_smooth {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5)
    (i : ModeIndex) {N : Set Plane} {h : Radial} (hN : IsOpen N) (hp : ∀ p ∈ N, 0 < p.2)
    (hh : ContDiffOn ℝ ∞ h N) : ContDiffOn ℝ ∞ (jacobiRadius (vacMetric 1 b) i h) N :=
  fun p hP => (jacobiRadius_smoothAt (relative_metric_smoothAt hb (hp p hP))
    (relative_inverse_smoothAt hb (hp p hP)) (vacMetric_F₂_lt_one hb (hp p hP))
    i (hp p hP) (hh.contDiffAt (hN.mem_nhds hP))).contDiffWithinAt

private theorem jacobiLowerPotential_smoothAt {g : Base} {p : Plane}
    (hg : ContDiffAt ℝ ∞ g p) (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p)
    (hlt : F₂ g Prod.snd p < 1) (i : ModeIndex) (hp : 0 < p.2)
    {h : Radial} (hh : ContDiffAt ℝ ∞ h p) : ContDiffAt ℝ ∞ (lowerPotential g i h) p := by
  have hG := contDiffAt_block2_iff.mp hg
  have hW := scalarWeight_smoothAt i hp hh
  have hS (j : Idx) := part_smoothAt (p := p) (f := Prod.snd) contDiffAt_snd j
  have hRadial : ContDiffAt ℝ ∞ (fun q => ∑ a, part a (scalarWeight i h) q * raised g Prod.snd q a) p :=
    ContDiffAt.sum fun j _ => (part_smoothAt hW j).mul (raised_smoothAt hInv contDiffAt_snd j)
  have hE := (eTerm_gradient_smoothAt i (F₂_smoothAt hInv) hlt).div (contDiffAt_snd.pow 2) (pow_ne_zero _ hp.ne')
  apply contDiffAt_block2_iff.mpr
  intro a b
  change ContDiffAt ℝ ∞ (fun q => lowerPotential g i h q a b) p
  simp only [lowerPotential, Matrix.of_apply]
  exact ((((hG a b).mul (hRadial.sub (hE.mul hh))).sub
    ((part_smoothAt hW a).mul (hS b))).sub ((part_smoothAt hW b).mul (hS a))).div_const 2 |>.add
      (((hh.mul (potentialSlope_smoothAt i (F₂_smoothAt hInv) hlt hp)).mul (hS a)).mul (hS b))

theorem untapered_potential_smoothAt {g : Base} {p : Plane}
    (hG : ContDiffAt ℝ ∞ g p) (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p)
    (hlt : F₂ g Prod.snd p < 1) (i : ModeIndex) (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (potential (fun _ => 1) i.type i.degree g Prod.snd) p := by
  have hU : ContDiffAt ℝ ∞ (fun q => eTerm i.type i.degree (F₂ g Prod.snd q) / q.2 ^ 2) p :=
    (eTerm_gradient_smoothAt i (F₂_smoothAt hInv) hlt).div (contDiffAt_snd.pow 2) (pow_ne_zero _ hp.ne')
  have hLap : ContDiffAt ℝ ∞ (fun q => if i.type = .scalar then laplace g Prod.snd q / q.2 else 0) p := by
    by_cases hs : i.type = .scalar
    · simp only [hs, ite_true]
      exact (laplace_smoothAt hG hInv contDiffAt_snd).div contDiffAt_snd hp.ne'
    · simp only [hs, ite_false]
      exact contDiffAt_const
  unfold potential
  simp only [one_mul]
  exact hU.add hLap

theorem jacobiMetric_smoothAt {g : Base} {p : Plane}
    (hG : ContDiffAt ℝ ∞ g p) (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p)
    (hlt : F₂ g Prod.snd p < 1) (i : ModeIndex) {h : Radial} (hp : 0 < p.2)
    (hh : ContDiffAt ℝ ∞ h p) : ContDiffAt ℝ ∞ (jacobiMetric g i h) p := by
  have hE := untapered_potential_smoothAt hG hInv hlt i hp
  have hL := jacobiLowerPotential_smoothAt hG hInv hlt i hp hh
  exact ((hInv.mul (hL.add (((hE.mul hh).div_const 2).smul hG))).mul hInv).neg

theorem jacobiMetric_smooth {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5)
    (i : ModeIndex) {N : Set Plane} {h : Radial} (hN : IsOpen N) (hp : ∀ p ∈ N, 0 < p.2)
    (hh : ContDiffOn ℝ ∞ h N) : ContDiffOn ℝ ∞ (jacobiMetric (vacMetric 1 b) i h) N :=
  fun p hP => (jacobiMetric_smoothAt (relative_metric_smoothAt hb (hp p hP))
    (relative_inverse_smoothAt hb (hp p hP)) (vacMetric_F₂_lt_one hb (hp p hP))
    i (hp p hP) (hh.contDiffAt (hN.mem_nhds hP))).contDiffWithinAt

theorem gradientVariation_smoothAt_of_inverse {g : Base} {p : Plane}
    (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p)
    {V : Base} {u : Radial} (hV : ContDiffAt ℝ ∞ V p)
    (hu : ContDiffAt ℝ ∞ u p) (j : Idx) :
    ContDiffAt ℝ ∞ (gradientVariation g V u j) p := by
  have hVol := (contraction_smoothAt hInv hV).div_const 2
  have hMat := (contDiffAt_block2_iff.mp ((hInv.mul hV).mul hInv)) j 1
  exact ((raised_smoothAt hInv hu j).add
    (hVol.mul (raised_smoothAt hInv contDiffAt_snd j))).sub hMat

theorem gradientVariation_smoothAt {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5)
    {V : Base} {u : Radial} {p : Plane} (hp : 0 < p.2) (hV : ContDiffAt ℝ ∞ V p)
    (hu : ContDiffAt ℝ ∞ u p) (j : Idx) :
    ContDiffAt ℝ ∞ (gradientVariation (vacMetric 1 b) V u j) p :=
  gradientVariation_smoothAt_of_inverse (relative_inverse_smoothAt hb hp) hV hu j

theorem variationBoundary_smoothAt_of_inverse {g : Base} {p : Plane}
    (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p) (hlt : F₂ g Prod.snd p < 1)
    (i : ModeIndex) {h : Radial} {V : Base} {u : Radial} (hp : 0 < p.2)
    (hh : ContDiffAt ℝ ∞ h p) (hV : ContDiffAt ℝ ∞ V p) (hu : ContDiffAt ℝ ∞ u p) (j : Idx) :
    ContDiffAt ℝ ∞ (variationBoundary g i h V u j) p :=
  ((scalarWeight_smoothAt i hp hh).mul (gradientVariation_smoothAt_of_inverse hInv hV hu j)).add
    ((radiusCoefficient_smoothAt_of_inverse hInv hlt i hp hh j).mul hu)

theorem variationBoundary_smoothAt {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5)
    (i : ModeIndex) {h : Radial} {V : Base} {u : Radial} {p : Plane} (hp : 0 < p.2)
    (hh : ContDiffAt ℝ ∞ h p) (hV : ContDiffAt ℝ ∞ V p) (hu : ContDiffAt ℝ ∞ u p) (j : Idx) :
    ContDiffAt ℝ ∞ (variationBoundary (vacMetric 1 b) i h V u j) p :=
  variationBoundary_smoothAt_of_inverse (relative_inverse_smoothAt hb hp) (vacMetric_F₂_lt_one hb hp)
    i hp hh hV hu j

end QG.Scalar.Barriers
