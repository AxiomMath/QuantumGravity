import QG.Scalar.Fields.Flight.Grazing.FlightGrazingDirections

/-! Bounded solved directions and their derivatives along the fixed parameter line. -/

noncomputable section

namespace QG.Scalar.Fields

open Set Filter ScalarModel ScalarModel.Null Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingDatePairs
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem flight_grazing_line {c : Constants} (F : EinsteinFlow c)
    {z : Param → Amp} {O : Set Param} {D : ℝ} (hO : IsOpen O)
    (hY : ∀ p ∈ O ×ˢ Ioo (-D) D, SmoothEnergy (F.flow (z p.1) p.2))
    (cY : ∀ m, ContDiffOn ℝ 3 (fun p : Param × ℝ => coordinates m (F.flow (z p.1) p.2))
      (O ×ˢ Ioo (-D) D))
    {K : Set (Param × ℝ)} (hK : IsCompact K) (hin : K ⊆ O ×ˢ Ioo (-D) D) :
    ∃ M ≥ (1:ℝ), ∀ {x a : Param} {t h : ℝ}, ‖a‖ = 1 → 0 < h →
      (∀ s ∈ Icc 0 h, (x+s • a,t) ∈ K) →
      ∀ {O' : Set Param} {D' : ℝ} (Y : SolvedDirection F z O' D' a),
      x ∈ O' → t ∈ Ioo (-D') D' →
      let y := fun s : ℝ => F.flow (z (x + s • a)) t
      ∃ A d : ℝ → Amp, A 0 = Y.value (x,t) ∧ ∀ s ∈ Icc 0 h,
        SmoothEnergy (y s) ∧ SmoothEnergy (A s) ∧ xNorm 3 (A s) ≤ M ∧
        SmoothEnergy (d s) ∧ xNorm 3 (d s) ≤ M ∧
        HasDerivAt (coordinates 2 ∘ y) (coordinates 2 (A s)) s ∧
        HasDerivAt (coordinates 2 ∘ A) (coordinates 2 (d s)) s := by
  obtain ⟨M, hM, directions⟩ := flight_grazing_directions F hO hY cY hK hin
  refine ⟨M, hM, ?_⟩
  intro x a t h ha hh hseg O' D' Y hx' ht' y
  obtain ⟨V, d, hV⟩ := directions a ha
  let p (s : ℝ) := (x + s • a,t)
  let A (s : ℝ) := if s = 0 then Y.value (x,t) else V.value (p s)
  have hstart : (x,t) ∈ O ×ˢ Ioo (-D) D := by
    simpa only [zero_smul, add_zero] using hin (hseg 0 (left_mem_Icc.mpr hh.le))
  have hcoord (s : ℝ) (m : ℕ) : coordinates m (A s) = coordinates m (V.value (p s)) := by
    by_cases hs : s = 0
    · subst s
      simpa only [A, p, ite_eq_left rfl, zero_smul, add_zero] using
        (Y.derivative x hx' t ht' m).unique (V.derivative x hstart.1 t hstart.2 m)
    · simp only [A, ite_eq_right hs]
  have htranslate (s u : ℝ) : (x + s • a) + (u - s) • a = x + u • a := by
    rw [sub_smul]
    abel
  refine ⟨A, fun s => d (p s), by simp [A], ?_⟩
  intro s hs
  have hp : p s ∈ K := hseg s hs
  have hpU := hin hp
  obtain ⟨hbound, hd, hdbound, hderiv⟩ := hV (p s) hp
  have hAs : SmoothEnergy (A s) := by
    by_cases hs₀ : s = 0
    · subst s
      simpa only [A, ite_eq_left rfl] using Y.smooth (x,t) ⟨hx',ht'⟩
    · simpa only [A, ite_eq_right hs₀] using V.smooth (p s) hpU
  have hAbound : xNorm 3 (A s) ≤ M := by
    rw [xNorm_eq_of_ae 3 (Canonical.SmallBranch.ae_eq_of_coordinates_eq (hAs 3)
      (V.smooth (p s) hpU 3) (hcoord s 3))]
    exact hbound
  have hshift := (hasDerivAt_id' s).sub_const s
  refine ⟨hY (p s) hpU, hAs, hAbound, hd, hdbound, ?_, ?_⟩
  · rw [hcoord s 2]
    simpa only [Function.comp_def, p, y, htranslate, one_smul] using
      (V.derivative (x + s • a) hpU.1 t hpU.2 2).scomp_of_eq s hshift (sub_self s).symm
  · have hline : HasDerivAt (fun u => coordinates 2 (V.value (p u))) (coordinates 2 (d (p s))) s := by
      simpa only [Function.comp_def, p, htranslate, one_smul] using
        hderiv.scomp_of_eq s hshift (sub_self s).symm
    exact hline.congr_of_eventuallyEq (Eventually.of_forall fun u => hcoord u 2)

end QG.Scalar.Fields
