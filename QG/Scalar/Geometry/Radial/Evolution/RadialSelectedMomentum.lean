import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedConstraintRay
import QG.Scalar.Geometry.Dirichlet.FreeTransverse

/-! The differentiated native ADM momentum constraint on the selected ray. -/

noncomputable section
open Filter Set Matrix
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Geometry.SpatialSimilarity
open private partialD_affine from QG.Scalar.Geometry.MassVariation.MassRayFreeRates

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Derivative of the inverse of a pointwise metric along a real parameter.
The inverse matrix used here is the one in the native ADM formulas. -/
theorem radial_hasDerivAt_inverse_entry {H : ℝ → Mat3} {G : Mat3}
    (hH : ∀ i j, HasDerivAt (fun s => H s i j) (G i j) 0) (hdet : (H 0).det ≠ 0)
    (i j : Axis) :
    HasDerivAt (fun s => (H s)⁻¹ i j) (-((H 0)⁻¹ * G * (H 0)⁻¹) i j) 0 := by
  have det_diff {F : ℝ → Mat3}
      (hF : ∀ a b, DifferentiableAt ℝ (fun s => F s a b) 0) :
      DifferentiableAt ℝ (fun s => (F s).det) 0 := by
    simp only [Matrix.det_apply']
    refine DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul ?_
    suffices ∀ S : Finset Axis, DifferentiableAt ℝ (fun s => ∏ a ∈ S, F s (σ a) a) 0 from this _
    intro S
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (differentiableAt_const (1 : ℝ))
    | insert a S ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hF (σ a) a).mul ih
  have hD := det_diff (fun a b => (hH a b).differentiableAt)
  have hI (a b : Axis) : DifferentiableAt ℝ (fun s => (H s)⁻¹ a b) 0 := by
    rw [show (fun s => (H s)⁻¹ a b) = fun s =>
        (H s).det⁻¹ * ((H s).updateRow b (Pi.single a 1)).det from funext fun s => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
        Matrix.adjugate_apply]]
    refine (hD.inv hdet).mul (det_diff fun r l => ?_)
    by_cases hr : r = b
    · subst r
      simp only [Matrix.updateRow_self]
      exact differentiableAt_const _
    · simpa only [Matrix.updateRow_ne hr] using (hH r l).differentiableAt
  let V : Mat3 := Matrix.of fun a b => deriv (fun s => (H s)⁻¹ a b) 0
  have hI' (a b : Axis) : HasDerivAt (fun s => (H s)⁻¹ a b) (V a b) 0 := (hI a b).hasDerivAt
  have hp : G * (H 0)⁻¹ + H 0 * V = 0 := by
    ext a b
    have hd := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hH a k).mul (hI' k b)
    have he : ∀ᶠ s : ℝ in 𝓝 0, (H s).det ≠ 0 := hD.continuousAt.eventually_ne hdet
    have hz : (fun s => ∑ k, H s a k * (H s)⁻¹ k b) =ᶠ[𝓝 0] fun _ => (1 : Mat3) a b :=
      he.mono fun s hs => congrFun (congrFun (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)) a) b
    have hzero := (hd.congr_of_eventuallyEq hz.symm).unique (hasDerivAt_const 0 ((1 : Mat3) a b))
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Finset.sum_add_distrib,
      add_comm] using hzero
  have hV : V = -((H 0)⁻¹ * G * (H 0)⁻¹) := by
    calc
      V = (H 0)⁻¹ * (H 0 * V) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
      _ = -((H 0)⁻¹ * G * (H 0)⁻¹) := by
        rw [eq_neg_of_add_eq_zero_right hp, Matrix.mul_neg, Matrix.mul_assoc]
  have he : V i j = -((H 0)⁻¹ * G * (H 0)⁻¹) i j :=
    congrArg (fun M : Mat3 => M i j) hV
  exact (hI' i j).congr_deriv he

private def gammaJet (B : Mat3) (D : Axis → Mat3) (j k l : Axis) : ℝ :=
  ∑ a, B j a * ((D k a l + D l a k - D a k l) / 2)

private theorem gammaJet_eq (H : Metric3) (x : Space3) (j k l : Axis) :
    gammaJet (H x)⁻¹ (fun a => matD H a x) j k l = gamma3 H x j k l := by
  rw [gamma_formula]
  rfl

/-- The order-one source in the differentiated flat longitudinal equation.
The arguments are the inverse metric, first metric jet, momentum, scalar
momentum and scalar gradient, together with their variations. -/
def radialMomentumSource (B dB : Mat3) (D dD : Axis → Mat3) (P dP : Mat3)
    (p dp : ℝ) (a da : Axis → ℝ) (j : Axis) : ℝ :=
  (∑ k, (dB j k * (p * a k) + B j k * (dp * a k + p * da k))) / 2 -
    ∑ k, ∑ l, ((gammaJet dB D j k l + gammaJet B dD j k l) * P k l +
      gammaJet B D j k l * dP k l)

private theorem momentum_divergence_of_adm (c : Constants) (z : Fields) (p : Potentials)
    (x : Space3) (hdet : (z.metric c p x).det ≠ 0)
    (he : ∀ i, momentumResidual c z p x i = 0) (j : Axis) :
    (∑ k, entryD (z.momentum c p) k j k x) =
    (∑ k, (z.metric c p x)⁻¹ j k * (z.pi x * partialD z.phi k x)) / 2 -
      ∑ k, ∑ l, gamma3 (z.metric c p) x j k l * z.momentum c p x k l := by
  let H := z.metric c p x
  let P := z.momentum c p
  let V (i : Axis) := ∑ k, (entryD P k i k x + ∑ l, gamma3 (z.metric c p) x i k l * P x k l)
  let S (i : Axis) := z.pi x * partialD z.phi i x
  have hV : H *ᵥ V = fun i => S i / 2 := by
    funext i
    have h := he i
    change -2 * (H *ᵥ V) i + S i = 0 at h
    exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by linarith)
  have hSol := congrArg (H⁻¹ *ᵥ ·) hV
  rw [Matrix.mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec] at hSol
  have hh := congrFun hSol j
  change V j = (∑ k, H⁻¹ j k * (S k / 2)) at hh
  simp only [V, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div] at hh
  exact (eq_sub_iff_add_eq.mpr hh)

private theorem energy_momentum_divergence (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (p : Potentials) (hY : ∀ j, ContDiff ℝ 2 (p.Y j)) (x : Space3) (j : Axis) :
    (∑ k, entryD ((Energy.data y).momentum c p) k j k x) = vectorLap p.Y j x := by
  let Z := (Energy.data y).momentum c p
  have hZ (a b : Axis) : (fun x => Z x a b) =
      (fun x => velocity y (tt a b) x / c.kappa) + longitudinal p.Y a b := by
    funext r
    change velocity y (tt a b) r / c.kappa + _ + _ - _ = _
    simp only [longitudinal, divergence, Pi.add_apply]
    ring
  have hV (k : Axis) : ∑ j, partialD (velocity y (tt k j)) j x = 0 := by
    simp_rw [(Energy.tensor_fields_symm hy k _).2]
    exact (free_transverse hy).2.2.2 k x
  have hD (k : Axis) :
      entryD Z k j k x = partialD (velocity y (tt j k)) k x / c.kappa +
        partialD (longitudinal p.Y j k) k x := by
    unfold entryD
    rw [hZ]
    have hv := (Energy.velocity_smooth hy (tt j k)).differentiable (by decide) x
    have hf (a b : Axis) :=
      (partialD_smooth (m := 1) (hY b) a).differentiable one_ne_zero x
    have hL : DifferentiableAt ℝ (longitudinal p.Y j k) x := by
      exact ((hf j k).add (hf k j)).sub
        (((divergence_smooth hY).differentiable one_ne_zero x).const_mul _)
    simp only [partialD, div_eq_mul_inv, fderiv_add (hv.mul_const _) hL,
      fderiv_mul_const hv, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  change (∑ k, entryD Z k j k x) = _
  simp only [hD, Finset.sum_add_distrib, ← Finset.sum_div, hV, zero_div, zero_add]
  exact longitudinal_div hY j x

private theorem radial_hasDerivAt_gammaJet {B : ℝ → Mat3} {dB : Mat3}
    {D : ℝ → Axis → Mat3} {dD : Axis → Mat3}
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (dB i j) 0)
    (hD : ∀ k i j, HasDerivAt (fun s => D s k i j) (dD k i j) 0) (j k l : Axis) :
    HasDerivAt (fun s => gammaJet (B s) (D s) j k l)
      (gammaJet dB (D 0) j k l + gammaJet (B 0) dD j k l) 0 := by
  simp only [gammaJet, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun a _ =>
    (hB j a).mul ((((hD k a l).add (hD l a k)).sub (hD a k l)).div_const 2)

private theorem radial_hasDerivAt_momentumSource {H : ℝ → Mat3} {dH : Mat3}
    {D : ℝ → Axis → Mat3} {dD : Axis → Mat3} {P : ℝ → Mat3} {dP : Mat3}
    {p : ℝ → ℝ} {dp : ℝ} {a : ℝ → Axis → ℝ} {da : Axis → ℝ}
    (hH : ∀ i j, HasDerivAt (fun s => H s i j) (dH i j) 0) (hdet : (H 0).det ≠ 0)
    (hD : ∀ k i j, HasDerivAt (fun s => D s k i j) (dD k i j) 0)
    (hP : ∀ i j, HasDerivAt (fun s => P s i j) (dP i j) 0)
    (hp : HasDerivAt p dp 0) (ha : ∀ i, HasDerivAt (fun s => a s i) (da i) 0)
    (j : Axis) :
    HasDerivAt (fun s => (∑ k, (H s)⁻¹ j k * (p s * a s k)) / 2 -
      ∑ k, ∑ l, gammaJet (H s)⁻¹ (D s) j k l * P s k l)
      (radialMomentumSource (H 0)⁻¹ (-((H 0)⁻¹ * dH * (H 0)⁻¹))
        (D 0) dD (P 0) dP (p 0) dp (a 0) da j) 0 := by
  have hB (i j : Axis) := radial_hasDerivAt_inverse_entry hH hdet i j
  exact ((HasDerivAt.fun_sum fun k _ => (hB j k).mul (hp.mul (ha k))).div_const 2).sub
    (HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
      (radial_hasDerivAt_gammaJet hB hD j k l).mul (hP k l))

private theorem radial_hasDerivAt_vectorLap {Y : ℝ → Vector3} {V : Vector3} (x : Space3)
    (hY : ∀ j k l, HasDerivAt (fun s => partialD (partialD (Y s j) l) k x)
      (partialD (partialD (V j) l) k x) 0)
    (hR : ∀ᶠ s : ℝ in 𝓝 0, ∀ j, ContDiff ℝ 2 (Y s j))
    (hV : ∀ j, ContDiff ℝ 2 (V j)) (j : Axis) :
    HasDerivAt (fun s => vectorLap (Y s) j x) (vectorLap V j x) 0 := by
  have hDiv (U : Vector3) (hU : ∀ j, ContDiff ℝ 2 (U j)) :
      partialD (divergence U) j x = ∑ k, partialD (partialD (U k) k) j x :=
    partialD_sum _ (f := fun k => partialD (U k) k)
      (fun k _ => (partialD_smooth (m := 1) (hU k) k).differentiable one_ne_zero x) j
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hY j k k).add
    ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hY k j k).const_mul (1/3 : ℝ))
  rw [vectorLap, hDiv V hV]
  refine hd.congr_of_eventuallyEq (hR.mono fun s hs => ?_)
  exact (congrArg (fun z : ℝ => grad2 (Y s j) x + 1/3 * z) (hDiv (Y s) hs))

/-- Pointwise metric variation and its first spatial jet in the native chart. -/
def radialMetricVariationJet (c : Constants) (w : Amp) (v : AuxiliarySlot → ScalarCompletion 6)
    (l : List Axis) (x : Space3) : Mat3 :=
  Matrix.of fun i j =>
    spatialDerivative (nativeAuxiliaryIncrement v).1.1 l x * kr i j +
      c.kappa * spatialDerivative (position w (tt i j)) l x

/-- Native momentum variation, comprising the free TT velocity and the
Cartesian trace-free longitudinal tensor. -/
def radialMomentumVariation (c : Constants) (w : Amp) (v : AuxiliarySlot → ScalarCompletion 6)
    (x : Space3) : Mat3 :=
  Matrix.of fun i j => velocity w (tt i j) x / c.kappa +
    longitudinal (nativeAuxiliaryIncrement v).1.2 i j x

/-- Differentiating the actual ADM momentum equation yields the flat
longitudinal operator with the explicit source evaluated on the selected
tangent. The source uses only values and first spatial derivatives of
auxiliary variations and free configuration fields. -/
theorem continuation_selected_momentum_equation
    {Shape : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry Shape δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ C * xNorm 6 w ∧
        (∀ q : AuxiliarySlot, ∀ l : List Axis, l.length ≤ 4 → ∀ x : Space3,
          HasDerivAt (fun s : ℝ =>
            spatialDerivative (auxiliarySlot (A.solve t (A.y t+s • w)) q) l x)
            (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l x) 0) ∧
        ∀ x j,
          let z := Energy.data (A.y t)
          let p := Energy.potentials (A.a t)
          let H := z.metric units p
          let B := (H x)⁻¹
          let P := z.momentum units p x
          let dH := radialMetricVariationJet units w v [] x
          let dD := fun k => radialMetricVariationJet units w v [k] x
          vectorLap (nativeAuxiliaryIncrement v).1.2 j x =
            radialMomentumSource B (-(B * dH * B)) (fun k => matD H k x) dD P
              (radialMomentumVariation units w v x) (z.pi x) (velocity w sc x)
              (fun k => partialD z.phi k x) (fun k => partialD (position w sc) k x) j := by
  obtain ⟨C, hC, hgraph⟩ := continuation_selected_constraint_ray A hK
  obtain ⟨I, _, _, hKI, _, _, _, r, hr, _, _, _, ⟨S, hS⟩, _⟩ := A.moves K hK
  refine ⟨C, hC, fun t ht w hw => ?_⟩
  obtain ⟨v, hv, hjet, _⟩ := hgraph t ht w hw
  let y (s : ℝ) := A.y t+s • w
  let a (s : ℝ) := A.solve t (y s)
  let z (s : ℝ) := Energy.data (y s)
  let p (s : ℝ) := Energy.potentials (a s)
  let H (s : ℝ) := (z s).metric units (p s)
  let P (s : ℝ) := (z s).momentum units (p s)
  have hy₀ := (A.lift t).2.1
  have hy (s : ℝ) : SmoothEnergy (y s) := fun m => x_add (hy₀ m) (x_smul s (hw m))
  have hzero : a 0 = A.a t := by simp [a, y, (hS t (hKI ht)).1]
  have hyzero : y 0 = A.y t := by simp [y]
  have hstat : ∀ᶠ s : ℝ in 𝓝 0, Energy.Stationary units (y s) 0 (a s) := by
    have hc : Continuous (fun s : ℝ => |s| * xNorm 6 w) :=
      continuous_abs.mul continuous_const
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (by simpa using hr)]
      with s hs
    apply ((hS t (hKI ht)).2 _ (hy s) ?_).1
    dsimp only [y]
    rwa [add_comm (A.y t), add_sub_cancel_right, xNorm_smul s (hw 6)]
  refine ⟨v, hv, hjet, fun x j => ?_⟩
  have hR : ∀ᶠ s : ℝ in 𝓝 0, ∀ j, ContDiff ℝ 2 ((p s).Y j) :=
    hstat.mono fun s hs j => (hs.regular _ (auxiliarySlot_mem (a s) (false, some j))).1 2
  have hV (j : Axis) : ContDiff ℝ 2 ((nativeAuxiliaryIncrement v).1.2 j) :=
    (nativeAuxiliaryIncrement_dirichlet v (false,some j)).1
  have hg (X : ℝ → Function3) (f g : Function3) (he : ∀ s, X s = f + s • g) :
      HasDerivAt (fun s => X s x) (g x) 0 := by
    simp_rw [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const (g x)).const_add (f x)
  have hgd (X : ℝ → Function3) (f g : Function3) (he : ∀ s, X s = f + s • g)
      (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Axis) :
      HasDerivAt (fun s => partialD (X s) k x) (partialD g k x) 0 := by
    simp_rw [he, partialD_affine hf hg]
    simpa only [one_mul] using
      ((hasDerivAt_id' 0).mul_const (partialD g k x)).const_add (partialD f k x)
  have hφ : ∀ k, HasDerivAt (fun s => partialD (z s).phi k x)
      (partialD (position w sc) k x) 0 := by
    intro k
    exact hgd _ _ _ (fun s => (massRay_freeField_affine (hy₀ 2) (hw 2) s).1 sc)
      ((Energy.position_smooth hy₀ sc).differentiable (by decide) x)
      ((Energy.position_smooth hw sc).differentiable (by decide) x) k
  have hπ : HasDerivAt (fun s => (z s).pi x) (velocity w sc x) 0 :=
    hg _ _ _ (fun s => (massRay_freeField_affine (hy₀ 2) (hw 2) s).2 sc)
  have hH (i j : Axis) : HasDerivAt (fun s => H s x i j)
      (radialMetricVariationJet units w v [] x i j) 0 := by
    have hu := (hjet (false,none) [] (by decide) x).const_add (1 : ℝ)
    have hq := hg _ _ _ (fun s => (massRay_freeField_affine (hy₀ 2) (hw 2) s).1 (tt i j))
    exact (hu.mul_const (kr i j)).add (hq.const_mul units.kappa)
  have hD (k i j : Axis) : HasDerivAt (fun s => matD (H s) k x i j)
      (radialMetricVariationJet units w v [k] x i j) 0 := by
    have hq := hgd _ _ _ (fun s => (massRay_freeField_affine (hy₀ 2) (hw 2) s).1 (tt i j))
      ((Energy.position_smooth hy₀ (tt i j)).differentiable (by decide) x)
      ((Energy.position_smooth hw (tt i j)).differentiable (by decide) x) k
    have h := ((hjet (false,none) [k] (by simp) x).mul_const (kr i j)).add
      (hq.const_mul units.kappa)
    refine h.congr_of_eventuallyEq (hstat.mono fun s hs => ?_)
    have hu := ((hs.regular _ (auxiliarySlot_mem (a s) (false,none))).1 1).differentiable
      (by decide) x
    change DifferentiableAt ℝ (p s).u x at hu
    have hq' := (Energy.position_smooth (hy s) (tt i j)).differentiable (by decide) x
    change partialD (fun r => (1+(p s).u r) * kr i j + units.kappa * position (y s) (tt i j) r) k x =
      partialD (p s).u k x * kr i j + units.kappa * partialD (position (y s) (tt i j)) k x
    unfold partialD
    rw [fderiv_fun_add ((hu.const_add (1 : ℝ)).mul_const _) (hq'.const_mul _),
      fderiv_mul_const (hu.const_add (1 : ℝ)), fderiv_const_add, fderiv_const_mul hq',
      _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hP (i j : Axis) : HasDerivAt (fun s => P s x i j) (radialMomentumVariation units w v x i j) 0 := by
    have hp := hg _ _ _ (fun s => (massRay_freeField_affine (hy₀ 2) (hw 2) s).2 (tt i j))
    have hd := (((hp.div_const units.kappa).add (hjet (false,some j) [i] (by simp) x)).add
      (hjet (false,some i) [j] (by simp) x)).sub
        ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hjet (false,some k) [k] (by simp) x).const_mul
          (2/3 * kr i j))
    refine hd.congr_deriv ?_
    simp only [radialMomentumVariation, Matrix.of_apply, longitudinal, divergence, spatialDerivative,
      List.foldr_cons, List.foldr_nil]
    change velocity w (tt i j) x / units.kappa +
        partialD ((nativeAuxiliaryIncrement v).1.2 j) i x +
        partialD ((nativeAuxiliaryIncrement v).1.2 i) j x -
          2/3 * kr i j * (∑ k, partialD ((nativeAuxiliaryIncrement v).1.2 k) k x) =
      velocity w (tt i j) x / units.kappa +
        (partialD ((nativeAuxiliaryIncrement v).1.2 j) i x +
          partialD ((nativeAuxiliaryIncrement v).1.2 i) j x -
          2/3 * kr i j * (∑ k, partialD ((nativeAuxiliaryIncrement v).1.2 k) k x))
    ring
  have hd : ∀ᶠ s : ℝ in 𝓝 0, (H s x).det ≠ 0 :=
    hstat.mono fun s hs => (hs.margins x).1.det_pos.ne'
  have hSource := radial_hasDerivAt_momentumSource hH hd.self_of_nhds hD hP hπ hφ j
  have hL := radial_hasDerivAt_vectorLap (Y := fun s => (p s).Y) (V := (nativeAuxiliaryIncrement v).1.2)
    x (fun j k l => hjet (false,some j) [k,l] (by simp) x) hR hV j
  have hEq : (fun s => vectorLap (p s).Y j x) =ᶠ[𝓝 0]
      fun s => (∑ k, (H s x)⁻¹ j k * ((z s).pi x * partialD (z s).phi k x)) / 2 -
        ∑ k, ∑ l, gammaJet (H s x)⁻¹ (fun k => matD (H s) k x) j k l * P s x k l := by
    filter_upwards [hstat,hR,hd] with s hs hRs hds
    simp_rw [gammaJet_eq]
    rw [← energy_momentum_divergence units (hy s) (p s) hRs x j]
    exact momentum_divergence_of_adm units (z s) (p s) x hds
      ((stationary_adm_equations (hy s) hs x).2) j
  have hEqJet := (hL.congr_of_eventuallyEq hEq.symm).unique hSource
  simpa only [z, p, P, H, hyzero, hzero] using hEqJet

end QG.Scalar.Geometry.Dirichlet
