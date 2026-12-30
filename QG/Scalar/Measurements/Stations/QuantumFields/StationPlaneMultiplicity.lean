import QG.Scalar.Fields.Operators.PlaneVacuum
import Mathlib.LinearAlgebra.Determinant

/-! A commuting Weyl pair forces infinite multiplicity of the active plane. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Approximation QG.Scalar.Fields
open private packet packet_int from QG.Scalar.Fields.Operators.PlaneVacuum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem stationPlane_ground_mem {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (U : Unitary H H) (hU : ∀ a v, U (A.W a v) = A.W a (U v))
    {v : H.E} (hv : v ∈ A.ground) : U v ∈ A.ground := by
  refine closure_minimal (s := (LinearMap.range A.average : Set H.E))
    (t := {z | U z ∈ A.ground}) ?_ (A.ground_closed.preimage U.continuous) hv
  rintro _ ⟨u,rfl⟩
  change U (A.average u) ∈ A.ground
  have he : U (A.average u) = A.average (U u) := by
    change U.toLinearIsometry.toContinuousLinearMap (∫ a, packet A u a) = _
    rw [← U.toLinearIsometry.toContinuousLinearMap.integral_comp_comm (packet_int A u)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => by
      change U (packet A u a) = packet A (U u) a
      rw [packet, packet, map_smul, hU])
  rw [he]
  exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _)

private def stationPlane_groundEquiv {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (U : Unitary H H) (hU : ∀ a v, U (A.W a v) = A.W a (U v)) :
    A.spectator.E ≃ₗ[ℂ] A.spectator.E where
  toFun v := ⟨U v.val, stationPlane_ground_mem A U hU v.property⟩
  invFun v := ⟨U.symm v.val, stationPlane_ground_mem A U.symm (fun a v => by
    apply U.injective
    rw [U.apply_symm_apply, hU, U.apply_symm_apply]) v.property⟩
  left_inv v := Subtype.ext (U.symm_apply_apply v.val)
  right_inv v := Subtype.ext (U.apply_symm_apply v.val)
  map_add' v w := Subtype.ext (map_add U v.val w.val)
  map_smul' r v := Subtype.ext (map_smul U r v.val)

private theorem stationPlane_spectator_nontrivial {H : Hilbert} [Nontrivial H.E]
    {n : ℕ} (A : PlaneAction H n) : Nontrivial A.spectator.E := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  have hs : Set.range (fun p : PhaseSpace n × A.spectator.E => A.W p.1 (A.includeGround p.2)) ⊆
      (⊥ : Submodule ℂ H.E) := by
    rintro _ ⟨⟨a,v⟩,rfl⟩
    change A.W a (A.includeGround v) ∈ (⊥ : Submodule ℂ H.E)
    rw [h.elim v 0, map_zero, map_zero, Submodule.mem_bot]
  have hd := A.orbit_total.mono (Submodule.span_le.mpr hs)
  obtain ⟨v,hv⟩ := exists_ne (0 : H.E)
  apply hv
  simpa only [Submodule.bot_coe, isClosed_singleton.closure_eq, Set.mem_singleton_iff] using hd v

/-- A commuting Weyl pair acts on the actual Gaussian-average range.
For finite dimension (m>0) its determinant would force the Weyl
scalar to have (m)th power one, contradicted at time `π/m`. -/
theorem stationPlane_spectator_infinite {H : Hilbert} [Nontrivial H.E] {n : ℕ}
    (A : PlaneAction H n) (Q : Unitary H H) (P : ℝ → Unitary H H)
    (hQ : ∀ a v, Q (A.W a v) = A.W a (Q v))
    (hP : ∀ t a v, P t (A.W a v) = A.W a (P t v))
    (hPair : ∀ t v, P t (Q v) = Complex.exp ((t : ℂ) * Complex.I) • Q (P t v)) :
    ¬ FiniteDimensional ℂ A.spectator.E := by
  intro hFinite
  let _ : FiniteDimensional ℂ A.spectator.E := hFinite
  let _ := stationPlane_spectator_nontrivial A
  let m := Module.finrank ℂ A.spectator.E
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := A.spectator.E)).ne'
  let t := Real.pi / (m : ℝ)
  let X := stationPlane_groundEquiv A Q hQ
  let Y := stationPlane_groundEquiv A (P t) (hP t)
  let d := Complex.exp ((t : ℂ) * Complex.I)
  have h : Y.toLinearMap.comp X.toLinearMap = d • X.toLinearMap.comp Y.toLinearMap := by
    ext v
    apply Subtype.ext
    exact hPair t v.val
  have hx : LinearMap.det X.toLinearMap ≠ 0 := by
    intro hz
    have hId : X.toLinearMap.comp X.symm.toLinearMap = LinearMap.id := by
      ext v
      exact X.apply_symm_apply v
    have he := congrArg LinearMap.det hId
    exact zero_ne_one (by simpa only [LinearMap.det_comp, LinearMap.det_id, hz, zero_mul] using he)
  have hy : LinearMap.det Y.toLinearMap ≠ 0 := by
    intro hz
    have hId : Y.toLinearMap.comp Y.symm.toLinearMap = LinearMap.id := by
      ext v
      exact Y.apply_symm_apply v
    have he := congrArg LinearMap.det hId
    exact zero_ne_one (by simpa only [LinearMap.det_comp, LinearMap.det_id, hz, zero_mul] using he)
  have hd := congrArg LinearMap.det h
  simp only [LinearMap.det_comp, LinearMap.det_smul] at hd
  rw [mul_comm (LinearMap.det Y.toLinearMap)] at hd
  have hr : (1 : ℂ) = d ^ m := mul_right_cancel₀ (mul_ne_zero hx hy) (by simpa only [one_mul] using hd)
  have hn : d ^ m = -1 := by
    change Complex.exp (↑(Real.pi / (m : ℝ)) * Complex.I) ^ m = -1
    rw [← Complex.exp_nat_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      ← mul_assoc, mul_div_cancel₀ _ hm, Complex.exp_pi_mul_I]
  rw [hn] at hr
  norm_num at hr

end QG.Scalar.Measurements.Stations
