import QG.Scalar.Fields.Flight.Screen.FlightFrameSlab
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerSlices

/-! Uniform spatial derivatives of the tensor logarithm on the whole
slice, at every order needed in the ordinary inverse expansion. -/

noncomputable section

open Set Metric
open scoped ContDiff ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical Canonical.BH.RegularFlow QG.Geometry
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Measurements.Stations
open private euler_multilinear_norm_le_coordinates euler_spatialDerivative_ofFn
  from QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerSlices

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem frame_spatial_log {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) {f : E → Function3} (hf : ∀ q ∈ K, ContDiff ℝ ∞ (f q))
    (h : ∀ l : List Axis, ∃ u : E → ScalarCompletion 2, ContinuousOn u K ∧
      ∀ q ∈ K, spatialDerivative (f q) l = ⇑(scalarDerivativeBCF [] (by simp) (u q)))
    {δ : ℝ} (hδ : 0 < δ) (hFloor : ∀ q ∈ K, ∀ x, δ ≤ 1+f q x) :
    ∃ D : ℕ → ℝ, (∀ j, 0 ≤ D j) ∧ ∀ q ∈ K,
    let a := fun x => ((-(1/2:ℝ)*Real.log (1+f q x) : ℝ) : ℂ)
    ContDiff ℝ ∞ a ∧ ∀ n x, ‖iteratedFDeriv ℝ n a x‖ ≤ D n := by
  have hCoord (l : List Axis) : ∃ C ≥ (0:ℝ), ∀ q ∈ K, ∀ z, ‖spatialDerivative (f q) l z‖ ≤ C := by
    obtain ⟨u,hu,he⟩ := h l
    let P := (scalarDerivativeBCF [] (by simp)) ∘ u
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
      ((scalarDerivativeBCF [] (by simp)).continuous.comp_continuousOn hu)
    refine ⟨max 0 C,le_max_left ..,fun q hq z => ?_⟩
    rw [he q hq]
    exact ((P q).norm_coe_le_norm z).trans ((hC q hq).trans (le_max_right ..))
  choose C hC hPrice using hCoord
  let V (j : ℕ) := ∑ e : Fin j → Axis, C (List.ofFn e)
  have hV (j : ℕ) : 0 ≤ V j := Finset.sum_nonneg (fun _ _ => hC _)
  have hJet (q) (hq : q ∈ K) (j : ℕ) (x : Space3) :
      ‖iteratedFDeriv ℝ j (f q) x‖ ≤ V j := by
    refine (euler_multilinear_norm_le_coordinates _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [← euler_spatialDerivative_ofFn (hf q hq)]
    exact hPrice _ q hq x
  let I := Icc (δ-1) (C [])
  let U := Ioi (-1 : ℝ)
  have hSub : I ⊆ U := fun _ hx => lt_of_lt_of_le (by linarith only [hδ]) hx.1
  have hMem (q) (hq : q ∈ K) (x) : f q x ∈ I :=
    ⟨by linarith only [hFloor q hq x],(le_abs_self _).trans (hPrice [] q hq x)⟩
  let L : ℝ → ℂ := fun r => ((-(1/2:ℝ)*Real.log (1+r) : ℝ) : ℂ)
  have hL : ContDiffOn ℝ ∞ L U := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_id).log ?_))
    intro x hx
    change -1 < x at hx
    change 1+x ≠ 0
    linarith
  have hEach (j : ℕ) : ∃ H ≥ (0:ℝ), ∀ x ∈ I, ‖iteratedFDerivWithin ℝ j L U x‖ ≤ H := by
    have hj : ContinuousOn (iteratedFDeriv ℝ j L) U :=
      ContinuousOn.continuousOn_iteratedFDeriv hL isOpen_Ioi (show (j : ℕ∞ω) ≤ ∞ by simp)
    obtain ⟨H,hH⟩ := isCompact_Icc.exists_bound_of_continuousOn (hj.mono hSub)
    refine ⟨max 0 H,le_max_left ..,fun x hx => ?_⟩
    rw [iteratedFDerivWithin_of_isOpen j isOpen_Ioi (hSub hx)]
    exact (hH x hx).trans (le_max_right ..)
  choose H hH hEach' using hEach
  let R (j : ℕ) := ∑ i ∈ Finset.range (j+1), H i
  let B (j : ℕ) := 1 + ∑ i ∈ Finset.range (j+1), V i
  have hR (j) : 0 ≤ R j := Finset.sum_nonneg (fun _ _ => hH _)
  have hB (j) : 1 ≤ B j := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => hV _))
  refine ⟨fun j => (j.factorial:ℝ) * R j * B j ^ j,
    fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hR _))
      (pow_nonneg (zero_le_one.trans (hB j)) _),?_⟩
  intro q hq a
  have hRange : range (f q) ⊆ U := by
    rintro _ ⟨x,rfl⟩
    exact hSub (hMem q hq x)
  refine ⟨contDiffOn_univ.mp (hL.comp (hf q hq).contDiffOn
    (fun x _ => hRange (mem_range_self x))),?_⟩
  intro n x
  apply norm_iteratedFDeriv_comp_le' hRange isOpen_Ioi.uniqueDiffOn hL (hf q hq) (by simp) x
  · intro i hi
    exact (hEach' i _ (hMem q hq x)).trans
      (Finset.single_le_sum (fun k _ => hH k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  intro i hi hj
  exact (hJet q hq i x).trans ((Finset.single_le_sum (fun k _ => hV k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (hB n) (Nat.ne_of_gt hi))))

theorem flight_frame_spatial {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {K : Set (Param × ℝ)} (hK : IsCompact K)
    (hIn : K ⊆ (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ) :
    ∃ D : ℕ → ℝ, (∀ j, 0 ≤ D j) ∧ ∀ q ∈ K,
    ∃ a : Space3 → ℂ, ContDiff ℝ ∞ a ∧ (∀ n x, ‖iteratedFDeriv ℝ n a x‖ ≤ D n) ∧
      (∀ x, conj (a x) = a x) ∧
      ∀ x : Space3, x ≠ 0 → a x = ((-(1/2:ℝ) * Real.log ((B.A q.1).ψ (q.2,‖x‖)^4) : ℝ) : ℂ) := by
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ
  have hU : IsOpen U := (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod isOpen_Ioo
  let Y (q : Param × ℝ) := e.flow (energyData c (B.z q.1)) q.2
  let f (q : Param × ℝ) := (e.lift (Y q)).1.1
  obtain ⟨hReg,hSmooth⟩ := flight_frame_regular B
  have hBall (q) (hq : q ∈ U) : inBall E.radius (Y q) ∧ SmoothEnergy (Y q) :=
    ⟨⟨(hReg q hq).1.1,(hReg q hq).1.2.trans_le hRadius⟩,(hReg q hq).2⟩
  obtain ⟨δ,hδ,_,_,hSlab⟩ := flight_frame_slab B E hLift hRadius hK hIn
  have hWords (l : List Axis) :
      ∃ u : Param × ℝ → ScalarCompletion 2, ContinuousOn u K ∧ ∀ q ∈ K,
        spatialDerivative (f q) l = ⇑(scalarDerivativeBCF [] (by simp) (u q)) := by
    obtain ⟨u,hu,he⟩ := flight_frame_orbit E hU hBall hSmooth (false,none) l
    refine ⟨u,hu.mono hIn,fun q hq => ?_⟩
    dsimp only [f]
    rw [hLift]
    exact he q (hIn hq)
  have hf (q) (hq : q ∈ K) : ContDiff ℝ ∞ (f q) := by
    rw [contDiff_infty]
    exact (e.constrained _ (hReg q (hIn hq)).1 (hReg q (hIn hq)).2).1.regular _
      (auxiliarySlot_mem (e.lift (Y q)) (false,none)) |>.1
  obtain ⟨D,hD,h⟩ := frame_spatial_log hK hf hWords hδ (fun q hq z => ((hSlab q hq).2.1 z).1)
  refine ⟨D,hD,fun q hq => ⟨_,(h q hq).1,(h q hq).2,fun _ => Complex.conj_ofReal _,?_⟩⟩
  intro x hx
  have he : 1 + f q x = (B.A q.1).ψ (q.2,‖x‖)^4 :=
    ((flight_frame_halo B q.1 (hIn hq).2).2.2 x hx).1
  rw [he]

end QG.Scalar.Fields
