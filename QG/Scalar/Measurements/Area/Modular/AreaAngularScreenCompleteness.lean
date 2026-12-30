import QG.Scalar.Measurements.Area.Modular.AreaAngularScreenProjection
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAngularModes
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshProductBasis

/-! The original scalar, odd and polar modes are total in the complex angular screen. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Scalar.Records
open QG.Scalar.Barriers QG.Scalar.Evaporation.TerminalAngularTranslation
open QG.Scalar.Evaporation.TerminalTensorSeparation
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open private ae_zero_of_solid_coefficients from QG.Scalar.Geometry.Radial.Mesh.RadialMeshProductBasis
open private canonical_tensor_screen scalarLift from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private HasPolynomialComponents polynomialComponents_real polynomialComponents_zero
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorSeparation
open private solidModeVector_memLp from QG.Scalar.BlackHoles.Records.Outgoing.SolidAngleModes

local instance areaScreenFiniteSolid : IsFiniteMeasure solid := by unfold solid; infer_instance

local instance areaScreenCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private abbrev AngularLp := Lp RealFrameFibre 2 solid

/-- The full complex angular screen is the closed fixed space of the
pointwise Cartesian projection on the original solid-angle Hilbert space. -/
def areaAngularScreen : Submodule ℂ AngularLp :=
  (areaAngularScreenProject - ContinuousLinearMap.id ℂ AngularLp).ker

theorem areaAngularScreen_mem_iff (v : AngularLp) :
    v ∈ areaAngularScreen ↔ ∀ᵐ n ∂solid, Screen n.val (WithLp.ofLp (v n)) := by
  change areaAngularScreenProject v - v = 0 ↔ _
  rw [sub_eq_zero, areaAngularScreenProject_fixed_iff]

theorem areaAngularScreen_isClosed : IsClosed (areaAngularScreen : Set AngularLp) :=
  (areaAngularScreenProject - ContinuousLinearMap.id ℂ AngularLp).isClosed_ker

private def solidRow (i : ModeIndex) : C(Angle, RealFrameFibre) :=
  ⟨solidModeVector modes i, solidModeVector_continuous modes i⟩

private theorem solidRow_toLp (i : ModeIndex) :
    ContinuousMap.toLp 2 solid ℂ (solidRow i) = solidModeLp modes i := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) solid (solidRow i)).trans
    (solidModeVector_memLp modes i).coeFn_toLp.symm

private theorem solidRow_mem_screen (i : ModeIndex) : solidModeLp modes i ∈ areaAngularScreen := by
  apply (areaAngularScreen_mem_iff _).2
  filter_upwards [(solidModeVector_memLp modes i).coeFn_toLp] with n hn
  change solidModeLp modes i n = solidModeVector modes i n at hn
  rw [hn]
  change Screen n.val (fun a => (angularFiber modes i n.val a : ℂ))
  by_cases h : i.type = .scalar
  · simp [Screen, angularFiber, h, tt]
  · exact canonical_tensor_screen i h n

private def rowSpan : Submodule ℂ (Angle → Fibre) :=
  Submodule.span ℂ (range fun i : ModeIndex => fun n a => (angularFiber modes i n.val a : ℂ))

private theorem polynomial_screen_mem_rowSpan {f : Angle → RealFrameFibre}
    (hF : ∀ n, Screen n.val (WithLp.ofLp (f n)))
    (hP : ∀ a : Component, HasPolynomialComponents (fun n => f n a)) :
    (fun n => WithLp.ofLp (f n)) ∈ rowSpan := by
  classical
  choose P Q hPQ using hP
  let m := Finset.univ.sup (fun a => max (P a).totalDegree (Q a).totalDegree)
  have hM (a : Component) : (fun n => f n a) ∈ scalarCutSpan m := by
    have hmax : max (P a).totalDegree (Q a).totalDegree ≤ m :=
      Finset.le_sup (f := fun a => max (P a).totalDegree (Q a).totalDegree) (Finset.mem_univ a)
    rw [funext (hPQ a)]
    exact (scalarCutSpan m).add_mem
      (restrict_polynomial_mem_scalarCutSpan _ ((le_max_left _ _).trans hmax))
      ((scalarCutSpan m).smul_mem Complex.I
        (restrict_polynomial_mem_scalarCutSpan _ ((le_max_right _ _).trans hmax)))
  let g : Angle → ℂ := fun n => f n sc
  let u : Angle → Fibre := fun n a => Sum.elim (fun ij => f n (.inl ij)) (fun _ => 0) a
  have hu (n : Angle) : u n sc = 0 ∧ Screen n.val (u n) := by
    exact ⟨rfl, hF n⟩
  have huM (a : Component) : (fun n => u n a) ∈ scalarCutSpan m := by
    cases a with
    | inl ij => exact hM (.inl ij)
    | inr a => exact (scalarCutSpan m).zero_mem
  have hTensor : tensorCutSpan (m + 2) ≤ rowSpan := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  have ht : u ∈ rowSpan := hTensor (ttSpanIdentification m u hu huM)
  have hs : scalarLift g ∈ rowSpan := by
    have hMap : (scalarCutSpan m).map scalarLift ≤ rowSpan := by
      rw [scalarCutSpan, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨j,rfl⟩, rfl⟩
      let k : ModeIndex := ⟨.scalar, j.val.1, j.val.2, fun h => (h rfl).elim⟩
      apply Submodule.subset_span
      refine ⟨k, ?_⟩
      funext n a
      cases a <;> simp [scalarLift, angularFiber, k, Harmonics.atMode, solidHarmonic_apply]
    exact hMap ⟨g, hM sc, rfl⟩
  have hsum : (fun n => WithLp.ofLp (f n)) = u + scalarLift g := by
    funext n a
    rcases a with a | a <;> simp [u, g, scalarLift, sc]
  rw [hsum]
  exact rowSpan.add_mem ht hs

private def angularFun : C(Angle, RealFrameFibre) →ₗ[ℂ] (Angle → Fibre) where
  toFun f n := WithLp.ofLp (f n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem project_polynomial_mem_angularSpan (f : C(Angle, RealFrameFibre))
    (hf : ∀ a : Component, HasPolynomialComponents (fun n => f n a)) :
    areaAngularScreenProject (ContinuousMap.toLp 2 solid ℂ f) ∈ areaEnclosureAngularSpan modes := by
  let g : C(Angle, RealFrameFibre) := ⟨fun n => areaAngularProject n (f n),
    areaAngularProject_continuous.comp (continuous_id.prodMk f.continuous)⟩
  have hG : angularFun g ∈ rowSpan :=
    polynomial_screen_mem_rowSpan (fun n => areaAngularProject_screen n (f n))
      (fun a => areaAngularProject_polynomial hf a)
  have hMap : (Submodule.span ℂ (range solidRow)).map angularFun = rowSpan := by
    rw [rowSpan, Submodule.map_span, ← range_comp]
    rfl
  rw [← hMap] at hG
  obtain ⟨g', hg', he⟩ := hG
  have heq : g' = g := by
    ext n a
    exact congrFun (congrFun he n) a
  have hGLp : ContinuousMap.toLp 2 solid ℂ g ∈
      Submodule.span ℂ (range (solidModeLp modes)) := by
    have hMapLp : (Submodule.span ℂ (range solidRow)).map (ContinuousMap.toLp 2 solid ℂ).toLinearMap =
        Submodule.span ℂ (range (solidModeLp modes)) := by
      rw [Submodule.map_span, ← range_comp]
      rw [show (ContinuousMap.toLp 2 solid ℂ).toLinearMap ∘ solidRow = solidModeLp modes from
        funext solidRow_toLp]
    rw [← hMapLp]
    exact ⟨g, heq ▸ hg', rfl⟩
  have hQ : areaAngularScreenProject (ContinuousMap.toLp 2 solid ℂ f) =
      ContinuousMap.toLp 2 solid ℂ g := by
    apply Lp.ext
    filter_upwards [areaAngularScreenProject_ae (ContinuousMap.toLp 2 solid ℂ f),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) solid f,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) solid g] with n h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  rw [hQ]
  exact Submodule.le_topologicalClosure _ hGLp

private def componentHarmonic (q : Component × SolidHarmonicIndex) : C(Angle, RealFrameFibre) where
  toFun n := WithLp.toLp 2 (fun a => if a = q.1 then (solidHarmonic q.2 n : ℂ) else 0)
  continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Component => ℂ)).comp (continuous_pi fun a => by
    by_cases h : a = q.1
    · simp only [ite_eq_left h]
      change Continuous (Complex.ofReal ∘ solidHarmonic q.2)
      exact Complex.continuous_ofReal.comp (solidHarmonic q.2).continuous
    · simp only [ite_eq_right h]
      exact continuous_const)

private def componentHarmonicLp (q : Component × SolidHarmonicIndex) : AngularLp :=
  ContinuousMap.toLp 2 solid ℂ (componentHarmonic q)

private theorem componentHarmonic_polynomial (q : Component × SolidHarmonicIndex) (a : Component) :
    HasPolynomialComponents (fun n => componentHarmonic q n a) := by
  change HasPolynomialComponents (fun n => if a = q.1 then (solidHarmonic q.2 n : ℂ) else 0)
  by_cases h : a = q.1
  · simp only [ite_eq_left h]
    exact polynomialComponents_real _
  · simp only [ite_eq_right h]
    exact polynomialComponents_zero

private theorem componentHarmonic_pair (v : AngularLp) (a : Component) (i : SolidHarmonicIndex) :
    ⟪componentHarmonicLp (a,i), v⟫_ℂ = ∫ n, (solidHarmonic i n : ℂ) * v n a ∂solid := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) solid (componentHarmonic (a,i))] with n hn
  change componentHarmonicLp (a,i) n = componentHarmonic (a,i) n at hn
  rw [hn, PiLp.inner_apply]
  simp only [RCLike.inner_apply', componentHarmonic, ContinuousMap.coe_mk]
  simp [apply_ite (starRingEnd ℂ), ite_mul, Complex.conj_ofReal]

private theorem componentHarmonicLp_dense :
    (Submodule.span ℂ (range componentHarmonicLp)).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (range componentHarmonicLp)
  let : CompleteSpace S.topologicalClosure := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  change S.topologicalClosure = ⊤
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  apply bot_unique
  intro v hv
  have hCoeff (a : Component) (i : SolidHarmonicIndex) :
      (∫ n, (solidHarmonic i n : ℂ) * v n a ∂solid) = 0 := by
    rw [← componentHarmonic_pair]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self (a,i))) hv
  have hv0 (a : Component) : (fun n => v n a) =ᵐ[solid] 0 :=
    ae_zero_of_solid_coefficients ((PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp v) (hCoeff a)
  rw [Submodule.mem_bot]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hv0, Lp.coeFn_zero RealFrameFibre 2 solid] with n hn hz
  rw [hz]
  ext a
  exact hn a

/-- The scalar, odd and polar rows span precisely the full screened angular
Hilbert space, including all original mode degrees. -/
theorem areaEnclosureAngularSpan_eq_screen : areaEnclosureAngularSpan modes = areaAngularScreen := by
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (fun _ ⟨i, hi⟩ => hi ▸ solidRow_mem_screen i)) areaAngularScreen_isClosed
  · intro v hv
    have hFixed : areaAngularScreenProject v = v :=
      (areaAngularScreenProject_fixed_iff _).2 ((areaAngularScreen_mem_iff _).1 hv)
    let S := Submodule.span ℂ (range componentHarmonicLp)
    have hMap : S ≤ (areaEnclosureAngularSpan modes).comap areaAngularScreenProject.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q, rfl⟩
      exact project_polynomial_mem_angularSpan (componentHarmonic q) (componentHarmonic_polynomial q)
    have hClosed : IsClosed ((areaEnclosureAngularSpan modes).comap
        areaAngularScreenProject.toLinearMap : Set AngularLp) :=
      (Submodule.isClosed_topologicalClosure _).preimage areaAngularScreenProject.continuous
    have hIncl := Submodule.topologicalClosure_minimal S hMap hClosed
    have hV := hIncl (show v ∈ S.topologicalClosure by
      change v ∈ (Submodule.span ℂ (range componentHarmonicLp)).topologicalClosure
      rw [componentHarmonicLp_dense]; exact Submodule.mem_top)
    change areaAngularScreenProject v ∈ areaEnclosureAngularSpan modes at hV
    rwa [hFixed] at hV

/-- The full screened angular carrier has the physical `ModeIndex` Hilbert basis. -/
def areaAngularScreenBasis : HilbertBasis ModeIndex ℂ areaAngularScreen :=
  HilbertBasis.ofRepr ((LinearIsometryEquiv.ofEq areaAngularScreen (areaEnclosureAngularSpan modes)
    areaEnclosureAngularSpan_eq_screen.symm).trans (areaEnclosureAngularBasis modes).repr)

theorem areaAngularScreenBasis_row (i : ModeIndex) :
    (areaAngularScreenBasis i : AngularLp) = solidModeLp modes i := by
  classical
  rw [← areaAngularScreenBasis.repr_symm_single]
  change ((LinearIsometryEquiv.ofEq (areaEnclosureAngularSpan modes) areaAngularScreen
    areaEnclosureAngularSpan_eq_screen) ((areaEnclosureAngularBasis modes).repr.symm
      (lp.single 2 i (1 : ℂ))) : AngularLp) = solidModeLp modes i
  rw [HilbertBasis.repr_symm_single, LinearIsometryEquiv.coe_ofEq_apply]
  exact areaEnclosureAngularBasis_row modes i

end QG.Scalar.Laboratory
