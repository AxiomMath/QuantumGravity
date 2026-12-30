import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarTipRegular
import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarMoveSeed

/-! Both inner endpoint charges vanish on the actual signed upper graph. -/

noncomputable section

open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Canonical.Null (polarGauge)
open QG.Geometry (UnitSphere)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedKomar_ray_eventually seedKomar_polar_jet
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarTipChart
open private seedKomar_background_cut_bounds seedKomar_original_cut_bounds
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarTipRegular
open private vacuum_axis_norm from QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace
open private entry entry_apply from QG.Scalar.Geometry.Spacetime.MetricDifferential

set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedKomar_unit4_norm (i : Index) : ‖unit4 i‖ = 1 := by
  cases i using Fin.cases <;> simp [unit4,Prod.norm_def,vacuum_axis_norm]

private theorem seedKomar_at4_le (v : Four) (i : Index) : |at4 v i| ≤ ‖v‖ := by
  cases i using Fin.cases with
  | zero => exact (Real.norm_eq_abs v.1) ▸ norm_fst_le v
  | succ i => exact ((Real.norm_eq_abs (v.2 i)) ▸ PiLp.norm_apply_le v.2 i).trans (norm_snd_le v)

private theorem seedKomar_entry_le (M : Tensor) (i j : Index) : |M i j| ≤ ‖M‖ := by
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow, ← Real.norm_eq_abs]
  refine Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun k => ‖M i k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_)
  exact Finset.single_le_sum (f := fun l => ∑ k, ‖M l k‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem seedKomar_displacement_cut_bounds
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {X : Four → Four} {w : Source} (hX : polarGauge (P.realize hχ hz).q (P.realize hχ hz).patch X w)
    {T : ℝ → ℝ} (hT : ContinuousAt T 0) (hT₀ : T 0 = P.future)
    (hGraph : ∀ r ∈ Icc 0 b, ∃ s ∈ Icc 0 P.rim, P.q (0,s) = (T r,r)) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere,
      SeedKomarDisplacementBounds X (T r,r • n.val) M := by
  obtain ⟨hSmooth,η,hη,C,hC,shift,hin,_,_,_,_,_,hJet⟩ := hX
  let M := C*η+‖shift 0‖+C
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  filter_upwards [seedKomar_ray_eventually P hT hT₀ hGraph hη] with r ⟨s,hs,hsη,hq,_⟩ n
  have ha : ((0:ℝ),s) ∈ Ioo (-η) η ×ˢ Ioo 0 η := ⟨⟨neg_lt_zero.mpr hη,hη⟩,hs.1,hsη⟩
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hp : radialMap (P.realize hχ hz).q (0,s) n.val = (T r,r • n.val) := by
    change radialMap P.q (0,s) n.val = _
    simp [radialMap,hq]
  obtain ⟨hVal,hDer⟩ := hJet (0,s) ha n.val hn
  rw [hp] at hVal hDer
  have hm := (hSmooth (0,s) (hin ha) n.val hn 1).differentiableAt_one
  rw [hp] at hm
  let p : Four := (T r,r • n.val)
  have hBound : ‖X p‖ ≤ C*η+‖shift 0‖ := by
    calc
      ‖X p‖ = ‖(X p - shift 0) + shift 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖X p - shift 0‖ + ‖shift 0‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hVal.trans (mul_le_mul_of_nonneg_left hsη.le hC.le)) le_rfl
  refine ⟨fun i => (seedKomar_at4_le (X p) i).trans (hBound.trans (le_add_of_nonneg_right hC.le)),?_⟩
  intro i j
  have hCoord : HasFDerivAt (fun y => at4 (X y) j) ((coordinate j).comp (fderiv ℝ X p)) p := by
    simpa only [Function.comp_def, coordinate_apply] using
      (coordinate j).hasFDerivAt.comp p hm.hasFDerivAt
  rw [d4,hCoord.fderiv,ContinuousLinearMap.comp_apply,coordinate_apply]
  calc
    _ ≤ ‖fderiv ℝ X p (unit4 i)‖ := seedKomar_at4_le _ _
    _ ≤ ‖fderiv ℝ X p‖ * ‖unit4 i‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M := by
      rw [seedKomar_unit4_norm,mul_one]
      exact hDer.trans (by dsimp [M]; linarith [mul_nonneg hC.le hη.le, norm_nonneg (shift 0)])

private theorem seedKomar_moved_cut_bounds
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {J R A : Source}
    (hR : Green c (P.realize hχ hz).g (P.realize hχ hz).field (P.realize hχ hz).slab J R true)
    (hA : Green c (P.realize hχ hz).g (P.realize hχ hz).field (P.realize hχ hz).slab J A false)
    {X : Four → Four}
    (hX : let D := P.realize hχ hz; polarGauge D.q D.patch X (movePoints D.g D.field (A-R) X))
    {T : ℝ → ℝ} (hT : ContinuousAt T 0) (hT₀ : T 0 = P.future)
    (hGraph : ∀ r ∈ Icc 0 b, ∃ s ∈ Icc 0 P.rim, P.q (0,s) = (T r,r)) :
    let D := P.realize hχ hz
    let w := movePoints D.g D.field (A-R) X
    ∃ H ≥ (1 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere,
      SeedKomarPerturbationBounds w (T r,r • n.val) H (H/r) := by
  intro D w
  obtain ⟨_,_,_,_,_,hSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR hA hX
  obtain ⟨_,η,hη,_,_,_,_,_,_,hMetric,hScalar,_,_⟩ := hX
  obtain ⟨M,hM,hMjet⟩ := seedKomar_polar_jet P hχ hz hT hT₀ hGraph hη
    (show QG.Canonical.Null.polarLimit η (fun a n => w.1 (radialMap P.q a n)) from hMetric)
  obtain ⟨S,hS,hSjet⟩ := seedKomar_polar_jet P hχ hz hT hT₀ hGraph hη
    (show QG.Canonical.Null.polarLimit η (fun a n => w.2 (radialMap P.q a n)) from hScalar)
  let H := 2*M+S
  refine ⟨H,by dsimp [H]; linarith,?_⟩
  filter_upwards [hMjet,hSjet,seedKomar_ray_eventually P hT hT₀ hGraph hη]
    with r hMr hSr ⟨s,hs,_,hq,_⟩ n
  let p : Four := (T r,r • n.val)
  have hrEq : (P.q (0,s)).2 = r := congrArg Prod.snd hq
  have hr : 0 < r := hrEq ▸ (P.fields.orientation (0,s) ⟨P.zero_u,P.arc ⟨hs.1.le,hs.2⟩⟩ hs.1).1
  have hp : p ∈ seedRicciPhysicalPatch D := by
    apply (P.seedRicciPhysicalPatch_geometry hχ hz p).mpr
    refine ⟨(0,s),⟨P.zero_u,P.arc ⟨hs.1.le,hs.2⟩,hs.1⟩,n.val,
      mem_sphere_zero_iff_norm.mp n.property,?_⟩
    change radialMap P.q (0,s) n.val = _
    simp [radialMap,hq,p]
  obtain ⟨hVal,hDer,hDiff⟩ := hMr n
  have hEntry (i j : Index) : HasFDerivAt (fun y => w.1 y i j)
      ((entry i j).comp (fderiv ℝ w.1 p)) p :=
    (entry i j).hasFDerivAt.comp p hDiff.hasFDerivAt
  refine ⟨fun i j => (seedKomar_entry_le (w.1 p) i j).trans (hVal.trans (by dsimp [H]; linarith)),
    ?_,((Real.norm_eq_abs _) ▸ (hSr n).1).trans (by dsimp [H]; linarith),
    fun i j => (hEntry i j).differentiableAt,hSym p hp⟩
  intro i j k
  rw [d4,(hEntry i j).fderiv,ContinuousLinearMap.comp_apply,entry_apply]
  calc
    _ ≤ ‖fderiv ℝ w.1 p (unit4 k)‖ := seedKomar_entry_le _ _ _
    _ ≤ (2*M/r) * ‖unit4 k‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hDer (norm_nonneg _))
    _ ≤ H/r := by
      rw [seedKomar_unit4_norm,mul_one]
      exact div_le_div_of_nonneg_right (by change 2*M ≤ 2*M+S; linarith) hr.le

/-- Both inner Komar charges of the ordered signed Green moves tend to zero
on the positive physical ADM cuts of the upper graph. The same solid-angle
measure and graph date are used in each charge. -/
theorem SeedDiamondRawInputs.signedGreen_twoGauges_inner_komar_tendsto
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J₁ J₂ R₁ R₂ A₁ A₂ : Source},
      Green c D.g D.field D.slab J₁ R₁ true → Green c D.g D.field D.slab J₁ A₁ false →
      Green c D.g D.field D.slab J₂ R₂ true → Green c D.g D.field D.slab J₂ A₂ false →
      ∀ {Xs Xc : Four → Four},
      let u := A₁-R₁
      let u' := movePoints D.g D.field u Xs
      let v' := movePoints D.g D.field (A₂-R₂) Xc
      polarGauge D.q D.patch Xs u' → polarGauge D.q D.patch Xc v' →
      ∀ {T : ℝ → ℝ}, ContinuousAt T 0 → T 0 = D.future →
      (∀ r ∈ Icc 0 b, T r ∈ Icc 0 D.future ∧ ∃ s ∈ Icc 0 D.rim, D.q (0,s) = (T r,r)) →
      let f : Function3 := fun y => T ‖y‖
      Tendsto (seedKomarGraphCharge f (faceKomarCutDensity c D.g D.field u Xc))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (seedKomarGraphCharge f (faceKomarCutDensity c D.g D.field v' Xs))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro D J₁ J₂ R₁ R₂ A₁ A₂ hR₁ hA₁ hR₂ hA₂ Xs Xc u u' v' hs hc T hT hDate hGraph f
  have hRaw : ∀ r ∈ Icc 0 b, ∃ s ∈ Icc 0 P.rim, P.q (0,s) = (T r,r) :=
    fun r hr => (hGraph r hr).2
  obtain ⟨B,hB,hγ,hG⟩ := seedKomar_background_cut_bounds D hT hDate
  obtain ⟨U,hU,hUjet⟩ := seedKomar_original_cut_bounds D hR₁ hA₁ hT hDate
  obtain ⟨V,hV,hVjet⟩ := seedKomar_moved_cut_bounds P hχ hz hR₂ hA₂ hc hT hDate hRaw
  obtain ⟨C,hC,hCjet⟩ := seedKomar_displacement_cut_bounds P hχ hz hc hT hDate hRaw
  obtain ⟨M,hM,hMjet⟩ := seedKomar_displacement_cut_bounds P hχ hz hs hT hDate hRaw
  exact ⟨seedKomarGraphCharge_tendsto_zero hB hγ (by linarith) hC hG hUjet hCjet,
    seedKomarGraphCharge_tendsto_zero hB hγ (by linarith) hM hG hVjet hMjet⟩

end QG.Scalar.Laboratory
