import QG.Scalar.Geometry.MassVariation.MixedFreeJetLimit
import QG.Scalar.Geometry.Spacetime.MixedVacuumLapse

/-! The original mixed stationary ray passes the ADM constraints to its
translated profile, with the lapse equation on the positive locus. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1100000

open private dirichletValue_scalarOrderSixShift from QG.Scalar.Geometry.MassVariation.MassRayStrongShift
open private nativeDirichlet_contDiff_two from QG.Scalar.Geometry.MassVariation.MassRayEntranceAction
open private partialD_add_right from QG.Scalar.Geometry.Dirichlet.VariationOrbit
open private longitudinalDerivative from QG.Scalar.Geometry.MassVariation.MassRayScalarTranslationLimit
open private admLapseAt from QG.Scalar.Geometry.Spacetime.MixedVacuumLapse

private theorem spatialMetric_contDiff_two {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) :
    MatSmooth 2 (spatialMetric c y a) := by
  intro i j
  have hH : ContDiff ℝ 2 a.1.1 := (ha.regular _ (auxiliarySlot_mem a (false, none))).1 2
  change ContDiff ℝ 2 (fun x => (1 + a.1.1 x) * kr i j + c.kappa * position y (tt i j) x)
  exact ((contDiff_const.add hH).mul contDiff_const).add
    (contDiff_const.mul (position_smooth_order hy (tt i j) 2))

private theorem spatialMomentum_contDiff_one {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) :
    MatSmooth 1 (spatialMomentum c y a) := by
  intro i j
  have hY (k : Axis) : ContDiff ℝ 2 (a.1.2 k) :=
    (ha.regular _ (auxiliarySlot_mem a (false, some k))).1 2
  change ContDiff ℝ 1 (fun x => velocity y (tt i j) x / c.kappa + partialD (a.1.2 i) j x +
    partialD (a.1.2 j) i x - 2 / 3 * kr i j * ∑ k, partialD (a.1.2 k) k x)
  exact ((((velocity_smooth_order hy (tt i j) 1).div_const c.kappa).add
    (partialD_smooth (hY i) j)).add (partialD_smooth (hY j) i)).sub
    (contDiff_const.mul (ContDiff.sum fun k _ => partialD_smooth (hY k) k))

theorem mixed_stationary_translated_primal_constraints
    {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (shift : ℕ → Space3)
    (hs : Tendsto shift atTop (Bornology.cobounded Space3))
    (a : ℕ → Aux) (ha : ∀ n, Energy.Stationary units (y + t n • w) 0 (a n))
    (U : ℕ → AuxiliarySlot → ScalarCompletion 6) (hU : ∀ n, RepresentsStrongAuxiliary (U n) (a n))
    (V : AuxiliarySlot → ScalarCompletion 6) (hLimit : ∀ q (l : List Axis), l.length ≤ 3 →
      ∀ K : Set Space3, IsCompact K → TendstoUniformlyOn
        (fun n => spatialDerivative (dirichletValue 4 (strongAuxiliaryShift (shift n) (U n) q)) l)
        (spatialDerivative (dirichletValue 4 (V q)) l) atTop K) :
    let h : Function3 := fun x => 1 + dirichletValue 4 (V (false,none)) x
    let Y : Vector3 := fun k => dirichletValue 4 (V (false,some k))
    (∀ x, 0 ≤ h x) ∧
      (∀ i x, (∑ j, partialD (fun z => (h z • radialLongitudinal Y z) i j) j x) = 0) ∧
      (∀ x, 0 < h x →
        admLapseAt units (fun z => h z • (1 : Mat3)) (radialLongitudinal Y x) 0 0 x = 0) := by
  let Yn (n : ℕ) : Vector3 := fun k => dirichletValue 4 (strongAuxiliaryShift (shift n) (U n) (false,some k))
  let un (n : ℕ) : Function3 := dirichletValue 4 (strongAuxiliaryShift (shift n) (U n) (false,none))
  let h (x : Space3) := 1 + dirichletValue 4 (V (false,none)) x
  let Y : Vector3 := fun k => dirichletValue 4 (V (false,some k))
  let H (n : ℕ) (x : Space3) := spatialMetric units (y + t n • w) (a n) (x + shift n)
  let P (n : ℕ) (x : Space3) := spatialMomentum units (y + t n • w) (a n) (x + shift n)
  let π (n : ℕ) (x : Space3) := velocity (y + t n • w) sc (x + shift n)
  let φd (n : ℕ) (i : Axis) (x : Space3) := partialD (position (y + t n • w) sc) i (x + shift n)
  have hYRep (n k) : Yn n k = fun x => (a n).1.2 k (x + shift n) :=
    funext fun x => (dirichletValue_scalarOrderSixShift _ _ _).trans (hU n (false,some k) _)
  have huRep (n) : un n = fun x => (a n).1.1 (x + shift n) :=
    funext fun x => (dirichletValue_scalarOrderSixShift _ _ _).trans (hU n (false,none) _)
  have hHRep (n i j x) : H n x i j = (1 + un n x) * kr i j +
      units.kappa * position (y + t n • w) (tt i j) (x + shift n) := by
    rw [huRep]
    rfl
  have hPRep (n i j x) : P n x i j = velocity (y + t n • w) (tt i j) (x + shift n) / units.kappa +
      radialLongitudinal (Yn n) x i j := by
    simp only [P, spatialMomentum, radialLongitudinal, Matrix.of_apply, hYRep, partialD_add_right]
    ring
  have hPt (q : AuxiliarySlot) (l : List Axis) (hl : l.length ≤ 3) (x : Space3) :=
    (hLimit q l hl {x} isCompact_singleton).tendsto_at (mem_singleton x)
  have hys (n : ℕ) : SmoothEnergy (y + t n • w) := fun m => x_add (hy m) (x_smul (t n) (hw m))
  have hTrans (n : ℕ) : ContDiff ℝ ∞ (fun x : Space3 => x + shift n) := contDiff_id.add contDiff_const
  have hHs (n : ℕ) : MatSmooth 2 (H n) := fun i j =>
    ((spatialMetric_contDiff_two (hys n) (ha n)) i j).comp ((hTrans n).of_le (by simp))
  have hPs (n : ℕ) : MatSmooth 1 (P n) := fun i j =>
    ((spatialMomentum_contDiff_one (hys n) (ha n)) i j).comp ((hTrans n).of_le (by simp))
  have hH (i j x) : Tendsto (fun n => H n x i j) atTop (𝓝 (h x * kr i j)) := by
    have haux : Tendsto (fun n => un n x) atTop (𝓝 (dirichletValue 4 (V (false,none)) x)) :=
      hPt (false,none) [] (by simp) x
    simp_rw [hHRep]
    simpa only [mul_zero, add_zero, spatialDerivative, List.foldr_nil, List.foldr_cons] using ((haux.const_add 1).mul_const (kr i j)).add
      ((mixed_affine_free_jets_tendsto_zero hy hw ht hs (tt i j) [] x).1.const_mul units.kappa)
  have hEntry (n : ℕ) (i j k : Axis) (x : Space3) : entryD (H n) k i j x = partialD (un n) k x * kr i j +
      units.kappa * partialD (position (y + t n • w) (tt i j)) k (x + shift n) := by
    unfold entryD
    simp_rw [hHRep]
    have hu : DifferentiableAt ℝ (un n) x :=
      (nativeDirichlet_contDiff_two _).differentiable (by decide) x
    have hfree : DifferentiableAt ℝ (fun z => position (y + t n • w) (tt i j) (z + shift n)) x :=
      (((position_smooth_order (hys n) (tt i j) 1).comp
        ((hTrans n).of_le (by simp))).differentiable one_ne_zero x)
    unfold partialD
    rw [fderiv_fun_add ((hu.const_add 1).mul_const (kr i j)) (hfree.const_mul units.kappa),
      _root_.add_apply, fderiv_mul_const (hu.const_add 1), fderiv_const_mul hfree,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, fderiv_const_add]
    change kr i j * partialD (un n) k x +
      units.kappa * partialD (fun z => position (y + t n • w) (tt i j) (z + shift n)) k x = _
    rw [partialD_add_right, mul_comm (kr i j)]
    rfl
  have hHd (i j k x) : Tendsto (fun n => entryD (H n) k i j x) atTop
      (𝓝 (partialD h k x * kr i j)) := by
    have hdh : partialD h k x = partialD (dirichletValue 4 (V (false,none))) k x := by
      simp [h, partialD, fderiv_const_add]
    simp_rw [hEntry, hdh]
    simpa only [mul_zero, add_zero, spatialDerivative, List.foldr_nil, List.foldr_cons] using ((hPt (false,none) [k] (by simp) x).mul_const (kr i j)).add
      ((mixed_affine_free_jets_tendsto_zero hy hw ht hs (tt i j) [k] x).1.const_mul units.kappa)
  have hYs (n k) : ContDiff ℝ 2 (Yn n k) := nativeDirichlet_contDiff_two _
  have hY₀ (k) : ContDiff ℝ 2 (Y k) := nativeDirichlet_contDiff_two _
  have hLong (i j x) : Tendsto (fun n => radialLongitudinal (Yn n) x i j) atTop
      (𝓝 (radialLongitudinal Y x i j)) := by
    simp only [radialLongitudinal, Matrix.of_apply]
    exact ((hPt (false,some i) [j] (by simp) x).add (hPt (false,some j) [i] (by simp) x)).sub
      (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun k _ =>
        hPt (false,some k) [k] (by simp) x))
  have hPn (i j x) : Tendsto (fun n => P n x i j) atTop (𝓝 (radialLongitudinal Y x i j)) := by
    simp_rw [hPRep]
    simpa only [zero_div, zero_add, spatialDerivative, List.foldr_nil, List.foldr_cons] using
      ((mixed_affine_free_jets_tendsto_zero hy hw ht hs (tt i j) [] x).2.div_const units.kappa).add (hLong i j x)
  have hPd (i j k x) : Tendsto (fun n => entryD (P n) k i j x) atTop
      (𝓝 (entryD (radialLongitudinal Y) k i j x)) := by
    have he (n : ℕ) : entryD (P n) k i j x =
        partialD (velocity (y + t n • w) (tt i j)) k (x + shift n) / units.kappa +
        entryD (radialLongitudinal (Yn n)) k i j x := by
      unfold entryD
      simp_rw [hPRep]
      have hfree : DifferentiableAt ℝ (fun z => velocity (y + t n • w) (tt i j) (z + shift n)) x :=
        (((velocity_smooth_order (hys n) (tt i j) 1).comp
          ((hTrans n).of_le (by simp))).differentiable one_ne_zero x)
      have hLongS : ContDiff ℝ 1 (fun z => radialLongitudinal (Yn n) z i j) := by
        simp only [radialLongitudinal, Matrix.of_apply]
        exact ((partialD_smooth (hYs n i) j).add (partialD_smooth (hYs n j) i)).sub
          (contDiff_const.mul (ContDiff.sum fun l _ => partialD_smooth (hYs n l) l))
      have hFD : DifferentiableAt ℝ
          (fun z => velocity (y + t n • w) (tt i j) (z + shift n) / units.kappa) x :=
        by simpa only [div_eq_mul_inv] using hfree.mul_const units.kappa⁻¹
      unfold partialD
      rw [fderiv_fun_add hFD (hLongS.differentiable one_ne_zero x),
        _root_.add_apply]
      simp_rw [div_eq_mul_inv, fderiv_mul_const hfree, smul_apply, smul_eq_mul]
      rw [show fderiv ℝ (fun z => velocity (y + t n • w) (tt i j) (z + shift n)) x (axis k) =
        partialD (velocity (y + t n • w) (tt i j)) k (x + shift n) from partialD_add_right _ _ _ _]
      simp only [partialD, mul_comm]
    simp_rw [he]
    have hLongD : Tendsto (fun n => entryD (radialLongitudinal (Yn n)) k i j x)
        atTop (𝓝 (entryD (radialLongitudinal Y) k i j x)) := by
      unfold entryD
      simp only [longitudinalDerivative _ (hYs _) i j k x, longitudinalDerivative Y hY₀ i j k x]
      exact ((hPt (false,some i) [k,j] (by simp) x).add
        (hPt (false,some j) [k,i] (by simp) x)).sub
        (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun l _ =>
          hPt (false,some l) [k,l] (by simp) x))
    simpa only [zero_div, zero_add, spatialDerivative, List.foldr_nil, List.foldr_cons] using
      ((mixed_affine_free_jets_tendsto_zero hy hw ht hs (tt i j) [k] x).2.div_const units.kappa).add hLongD
  have hEq (n i x) : 2 * divergence (momentumVector (H n) (P n) i) x =
      mixedMomentumSource (H n) (P n) (π n) (φd n i) i x := by
    have he := mixed_stationary_momentum_equation (ha n) (spatialMetric_contDiff_two (hys n) (ha n))
      (spatialMomentum_contDiff_one (hys n) (ha n)) (velocity_smooth_order (hys n) sc 1).continuous
      (position_smooth_order (hys n) sc 1) i (x + shift n)
    let hn := spatialMetric units (y + t n • w) (a n)
    let pn := spatialMomentum units (y + t n • w) (a n)
    have hDiv : divergence (momentumVector (H n) (P n) i) x =
        divergence (momentumVector hn pn i) (x + shift n) := by
      unfold divergence
      exact Finset.sum_congr rfl fun j _ => partialD_add_right (momentumVector hn pn i j) j (shift n) x
    have hEntry (k l : Axis) : entryD (H n) i k l x = entryD hn i k l (x + shift n) :=
      partialD_add_right (fun z => hn z k l) i (shift n) x
    rw [hDiv]
    unfold mixedMomentumSource
    simp only [hEntry, P, π, φd]
    exact he
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have hpos (n : ℕ) : 0 < H n x 0 0 := by
      have hdiag := ((ha n).margins (x + shift n)).1.2
        (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
      simpa [H] using hdiag
    have hd : Tendsto (fun n => H n x 0 0) atTop (𝓝 (h x)) := by
      simpa [kr] using hH 0 0 x
    exact ge_of_tendsto hd (.of_forall fun n => (hpos n).le)
  · exact conformal_vacuum_momentum_of_mixed_jet_limit H P h Y
      (fun n i j => (hHs n i j).of_le (by decide)) hPs
      (contDiff_const.add ((nativeDirichlet_contDiff_two _).of_le (by decide))) hY₀ π φd
      hH hHd hPn hPd
      (fun x => (mixed_affine_free_jets_tendsto_zero hy hw ht hs sc [] x).2)
      (fun i x => (mixed_affine_free_jets_tendsto_zero hy hw ht hs sc [i] x).1) hEq

  · intro x hx
    let G : Metric3 := fun z => h z • (1 : Mat3)
    have hG (i j : Axis) : (fun z => G z i j) = fun z => h z * kr i j := by
      funext z
      simp only [G, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, kr]
    have hh : ContDiff ℝ 2 h := contDiff_const.add (nativeDirichlet_contDiff_two _)
    have hGs : MatSmooth 2 G := fun i j => by rw [hG]; exact hh.mul contDiff_const
    have hGd (k i j : Axis) : entryD G k i j = fun z => partialD h k z * kr i j := by
      funext z
      unfold entryD
      rw [hG]
      change fderiv ℝ (fun y => h y * kr i j) z (axis k) = _
      rw [fderiv_mul_const (hh.differentiable (by decide) z), smul_apply, smul_eq_mul, mul_comm]
      rfl
    have hGdd (k l i j : Axis) : partialD (entryD G l i j) k x =
        partialD (partialD h l) k x * kr i j := by
      rw [hGd]
      have hd := (partialD_smooth (m := 1) hh l).differentiable one_ne_zero x
      change fderiv ℝ (fun y => partialD h l y * kr i j) x (axis k) = _
      rw [fderiv_mul_const hd, smul_apply, smul_eq_mul, mul_comm]
      rfl
    have hHdd (k l i j : Axis) : Tendsto
        (fun n => partialD (entryD (H n) l i j) k x)
        atTop (𝓝 (partialD (entryD G l i j) k x)) := by
      have he (n : ℕ) : partialD (entryD (H n) l i j) k x =
          partialD (partialD (un n) l) k x * kr i j +
            units.kappa * partialD (partialD (position (y + t n • w) (tt i j)) l) k (x + shift n) := by
        rw [show entryD (H n) l i j = _ from funext (hEntry n i j l)]
        have hu : DifferentiableAt ℝ (partialD (un n) l) x :=
          (partialD_smooth (m := 1) (nativeDirichlet_contDiff_two _) l).differentiable
          one_ne_zero x
        let F : Function3 := fun z => partialD (position (y + t n • w) (tt i j)) l (z + shift n)
        have hfree : DifferentiableAt ℝ F x := (((partialD_smooth (m := 1)
          (position_smooth_order (hys n) (tt i j) 2) l).comp
          ((hTrans n).of_le (by simp))).differentiable one_ne_zero x)
        change fderiv ℝ (fun z => partialD (un n) l z * kr i j + units.kappa * F z) x (axis k) = _
        rw [fderiv_fun_add (hu.mul_const (kr i j)) (hfree.const_mul units.kappa),
          _root_.add_apply, fderiv_mul_const hu, fderiv_const_mul hfree,
          smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        change kr i j * partialD (partialD (un n) l) k x + units.kappa * partialD F k x = _
        rw [show partialD F k x = _ from partialD_add_right _ _ _ _, mul_comm (kr i j)]
      have hdh : partialD h l = partialD (dirichletValue 4 (V (false,none))) l := by
        funext z
        simp [h, partialD, fderiv_const_add]
      simp only [he, hGdd, hdh]
      simpa only [mul_zero, add_zero, spatialDerivative, List.foldr_nil, List.foldr_cons] using
        ((hPt (false,none) [k,l] (by simp) x).mul_const (kr i j)).add
          ((mixed_affine_free_jets_tendsto_zero hy hw ht hs (tt i j) [k,l] x).1.const_mul units.kappa)
    have hGpos : 0 < (G x).det := by
      simp only [G, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_pos hx _
    apply vacuumLapse_eq_zero_of_jet_limit units hHs hGs hGpos
      (fun i j => by rw [congrFun (hG i j) x]; exact hH i j x)
      (fun k i j => by simpa only [hGd] using hHd i j k x)
      hHdd (fun i j => hPn i j x)
      ((mixed_affine_free_jets_tendsto_zero hy hw ht hs sc [] x).2)
      (fun i => (mixed_affine_free_jets_tendsto_zero hy hw ht hs sc [i] x).1)
    intro n
    exact translated_stationary_lapse (hys n) (ha n) (shift n) x

end QG.Scalar.Geometry.Dirichlet
