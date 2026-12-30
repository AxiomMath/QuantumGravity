import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon
import QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
import QG.Spectral.Core

/-! Comparison of screened occupation dynamics on a common carrier. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private lowerClock_groups_tendsto from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

local notation "UnitRest" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "UnitCore" => fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future

/-- Carry the entire physical evolution to unit rest by the screened Bose
unitary on the whole occupation sum. -/
def fixedTotalRestGroup (P : Four) (hP : P ∈ futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P hP)) :
    BoundedInteraction.Group UnitRest := by
  let e := fixedTotalOccupationSumUnitary P hP
  let U (t : ℝ) : Unitary UnitRest UnitRest := (e.trans (G.U t)).trans e.symm
  have hU (t : ℝ) (u : (UnitRest).E) : U t u = e.symm (G.U t (e u)) := rfl
  refine ⟨U, fun a b u => ?_, fun u => ?_⟩
  · simp only [hU, LinearIsometryEquiv.apply_symm_apply, G.add]
  · simp only [hU]
    exact e.symm.continuous.comp (G.continuous (e u))

theorem fixedTotalRestGroup_apply (P : Four) (hP : P ∈ futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P hP)) (t : ℝ) (u : (UnitRest).E) :
    (fixedTotalRestGroup P hP G).U t u =
      (fixedTotalOccupationSumUnitary P hP).symm (G.U t (fixedTotalOccupationSumUnitary P hP u)) := rfl

private theorem fixedTotalRestGroup_deriv_iff (P : Four) (hP : P ∈ futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P hP)) (u y : (UnitRest).E) :
    HasDerivAt (fun t => (fixedTotalRestGroup P hP G).U t u) (Complex.I • y) 0 ↔
      HasDerivAt (fun t => G.U t (fixedTotalOccupationSumUnitary P hP u))
        (Complex.I • fixedTotalOccupationSumUnitary P hP y) 0 := by
  let e := fixedTotalOccupationSumUnitary P hP
  constructor
  · intro h
    have hd := ((e.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) h
    change HasDerivAt (fun t => e (e.symm (G.U t (e u)))) (e (Complex.I • y)) 0 at hd
    simpa only [LinearIsometryEquiv.apply_symm_apply, map_smul] using hd
  · intro h
    have hd := ((e.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) h
    change HasDerivAt (fun t => (fixedTotalRestGroup P hP G).U t u) (e.symm (Complex.I • e y)) 0 at hd
    simpa only [LinearIsometryEquiv.symm_apply_apply, map_smul] using hd

private theorem fixedTotalRestGroup_graph (P : Four) (hP : P ∈ futureCone)
    {S : Spectrum (fixedTotalOccupationSumHilbert P hP)} {G : BoundedInteraction.Group _}
    (hS : Stone S G.U) {R : Spectrum UnitRest} (hR : Stone R (fixedTotalRestGroup P hP G).U)
    (u y : (UnitRest).E) :
    Graph R.operator u y ↔ Graph S.operator (fixedTotalOccupationSumUnitary P hP u)
      (fixedTotalOccupationSumUnitary P hP y) :=
  (hR.2 _ _).symm.trans ((fixedTotalRestGroup_deriv_iff P hP G u y).trans (hS.2 _ _))

private theorem fixedTotalRestGroup_graphCore (P : Four) (hP : P ∈ futureCone)
    {S : Spectrum (fixedTotalOccupationSumHilbert P hP)} {G : BoundedInteraction.Group _}
    (hS : Stone S G.U) {R : Spectrum UnitRest} (hR : Stone R (fixedTotalRestGroup P hP G).U)
    (hC : IsGraphCore S.operator (fixedTotalFiniteOccupations P hP)) :
    IsGraphCore R.operator UnitCore := by
  let e := fixedTotalOccupationSumUnitary P hP
  intro u v
  constructor
  · intro h
    have hp := (fixedTotalRestGroup_graph P hP hS hR u v).mp h
    obtain ⟨xs, ys, hxy, hx, hy⟩ := hC.approximate hp
    have hx' : Tendsto (fun n => e.symm (xs n)) atTop (𝓝 u) := by
      simpa only [Function.comp_def, e, LinearIsometryEquiv.symm_apply_apply] using
        (e.symm.continuous.tendsto (e u)).comp hx
    have hy' : Tendsto (fun n => e.symm (ys n)) atTop (𝓝 v) := by
      simpa only [Function.comp_def, e, LinearIsometryEquiv.symm_apply_apply] using
        (e.symm.continuous.tendsto (e v)).comp hy
    apply mem_closure_of_tendsto (hx'.prodMk_nhds hy')
    refine Eventually.of_forall fun n => ?_
    refine ⟨(fixedTotalOccupationSumUnitary_finite_iff P hP _).mp (by
      change e (e.symm (xs n)) ∈ _
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (hxy n).1), (fixedTotalRestGroup_graph P hP hS hR _ _).mpr ?_⟩
    simpa only [← show e = fixedTotalOccupationSumUnitary P hP from rfl,
      LinearIsometryEquiv.apply_symm_apply] using (hxy n).2
  · intro h
    apply graphMem.mpr
    have hclosed := (R.real (fun e => e) measurable_id).isClosed
    exact closure_minimal (fun _ hz => graphMem.mp hz.2) hclosed h

/-- Strong convergence of the transported generator on each finite-occupation
core vector gives the strong limit of the full transported middle group, at
each signed time. -/
theorem fixedTotalRestGroup_tendsto {ι : Type*} {l : Filter ι}
    {P : ι → Four} (hP : ∀ i, P i ∈ futureCone) {Q : Four} (hQ : Q ∈ futureCone)
    {S : ∀ i, Spectrum (fixedTotalOccupationSumHilbert (P i) (hP i))}
    {G : ∀ i, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (P i) (hP i))}
    {R : Spectrum (fixedTotalOccupationSumHilbert Q hQ)}
    {W : BoundedInteraction.Group (fixedTotalOccupationSumHilbert Q hQ)}
    (hS : ∀ i, Stone (S i) (G i).U) (hR : Stone R W.U)
    (hC : IsGraphCore R.operator (fixedTotalFiniteOccupations Q hQ))
    (hD : ∀ i, fixedTotalFiniteOccupations (P i) (hP i) ≤ (S i).operator.domain)
    (hE : fixedTotalFiniteOccupations Q hQ ≤ R.operator.domain)
    (h : ∀ u : UnitCore,
      let v (i : ι) := fixedTotalOccupationSumUnitary (P i) (hP i) u.val
      let w := fixedTotalOccupationSumUnitary Q hQ u.val
      Tendsto (fun i => (fixedTotalOccupationSumUnitary (P i) (hP i)).symm
        ((S i).operator ⟨v i, hD i ((fixedTotalOccupationSumUnitary_finite_iff _ _ _).mpr u.property)⟩))
        l (𝓝 ((fixedTotalOccupationSumUnitary Q hQ).symm
          (R.operator ⟨w, hE ((fixedTotalOccupationSumUnitary_finite_iff _ _ _).mpr u.property)⟩))))
    (t : ℝ) (u : (UnitRest).E) :
    Tendsto (fun i => (fixedTotalRestGroup (P i) (hP i) (G i)).U t u) l
      (𝓝 ((fixedTotalRestGroup Q hQ W).U t u)) := by
  let A (i : ι) := fixedTotalRestGroup (P i) (hP i) (G i)
  let B := fixedTotalRestGroup Q hQ W
  choose T hT using fun i => Boson.stone_exists (A i).U (A i).add (A i).continuous
  obtain ⟨L,hL⟩ := Boson.stone_exists B.U B.add B.continuous
  apply lowerClock_groups_tendsto (fun i => (A i).U) B.U T L hT hL
    (fixedTotalRestGroup_graphCore Q hQ hR hL hC) _ t u
  intro v hv y hy
  let z : UnitCore := ⟨v,hv⟩
  let e₀ := fixedTotalOccupationSumUnitary Q hQ
  let e (i : ι) := fixedTotalOccupationSumUnitary (P i) (hP i)
  let a (i : ι) := (S i).operator ⟨e i v,
    hD i ((fixedTotalOccupationSumUnitary_finite_iff _ _ _).mpr hv)⟩
  let b := R.operator ⟨e₀ v, hE ((fixedTotalOccupationSumUnitary_finite_iff _ _ _).mpr hv)⟩
  have hb : Graph R.operator (e₀ v) b := ⟨_,rfl⟩
  have he : e₀.symm b = y := by
    rw [graphUnique hb ((fixedTotalRestGroup_graph Q hQ hR hL v y).mp hy),
      LinearIsometryEquiv.symm_apply_apply]
  refine ⟨fun i => (e i).symm (a i), fun i => ?_, ?_⟩
  · apply (fixedTotalRestGroup_deriv_iff (P i) (hP i) (G i) _ _).mpr
    change HasDerivAt (fun t => (G i).U t (e i v)) (Complex.I • e i ((e i).symm (a i))) 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact ((hS i).2 _ _).mpr ⟨_,rfl⟩
  · rw [← he]
    exact h z

end QG.Scalar.Scattering
