import QG.Scalar.Fields.Flight.Corrections.FlightFrameModeEquation

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open Matrix QG.Geometry.Hamiltonian Boson.TensorTests

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Entries" => Component → ℝ
local notation "Profile" => (Index) → ℝ

open private tt_scale from QG.Scalar.Fields.Flight.Corrections.FlightFramePlanePrincipal

def flightFrameCrossPlane (c : Constants) (z : Space3 → Jet) (x : Space3) :
    Matrix (Index) (Index) ℂ :=
  Matrix.of fun r a => if flightFrameJetWeight r = 0 ∧ flightFrameJetWeight a = 1
    then (flightFrameJetEntry c z r a x : ℂ) else 0

private theorem cross_profile_form {ι κ : Type*}
    (c : Constants) (z : Space3 → Jet) (x : Space3)
    {F : Matrix (Index) ι ℂ} {G : Matrix (Index) κ ℂ} (i : ι) (j : κ)
    (a b : ℂ) (v w : Profile)
    (hv : ∀ r, flightFrameJetWeight r ≠ 0 → v r = 0)
    (hw : ∀ r, flightFrameJetWeight r ≠ 1 → w r = 0)
    (hF : ∀ r, flightFrameJetWeight r = 0 → F r i = a * v r)
    (hG : ∀ r, flightFrameJetWeight r = 1 → G r j = b * w r) :
    (Fᴴ * (flightFrameCrossPlane c z x * G)) i j =
      conj a * b * (fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (z x)
        (flightFrameJetSum c w) (flightFrameJetSum c v) : ℝ) := by
  have hessian :
      fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (z x)
        (flightFrameJetSum c w) (flightFrameJetSum c v) =
        ∑ r, ∑ s, v r * w s * flightFrameJetEntry c z r s x := by
    simp only [flightFrameJetSum, map_sum, map_smul, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, Finset.mul_sum, flightFrameJetEntry]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, hessian,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hr : flightFrameJetWeight r = 0
  · by_cases hs : flightFrameJetWeight s = 1
    · simp only [flightFrameCrossPlane, Matrix.of_apply, ite_eq_left (show flightFrameJetWeight r = 0 ∧ flightFrameJetWeight s = 1 from ⟨hr,hs⟩), hF r hr, hG s hs,
        map_mul, Complex.conj_ofReal]
      ring
    · simp [flightFrameCrossPlane, hr, hs, hw s hs]
  · simp [flightFrameCrossPlane, hr, hv r hr]

theorem flight_frame_cross_plane (c : Constants) (z : Space3 → Jet) (x : Space3)
    (H : DensityValues) (hψ : 0 < flightFrameRoot H)
    (hH : H.metric = (flightFrameRoot H)^4 • (1:Mat3))
    (A : DensityRates) (hz : z x = (H.coords,A.entry))
    {k : Space3} (hk : k ≠ 0) (s b : Bool) {j : Component} (hj : j ≠ sc) :
    let M := flightFrameCrossPlane c z x
    ((flightFrameFreePlane s k)ᴴ *
      (M * (flightFrameFreePlane b k * flightFrameProjector k))) sc j = 0 := by
  intro M
  let α := Complex.I / (Real.sqrt ‖k‖ : ℂ)
  let β := (Real.sqrt ‖k‖ : ℂ)⁻¹
  let e : Entries := Pi.single sc 1
  let v := flightFramePlaneProfile 1 k s e
  let q : Entries := fun i => if i = sc then 0 else flightFrameScreenRow k j i
  have hScalar : flightFrameScreenRow k j sc = 0 := by
    rcases j with p | ⟨⟩
    · rfl
    · exact (hj rfl).elim
  have hq : q = flightFrameScreenRow k j := by
    funext i
    by_cases hi : i = sc
    · subst i
      simp [q, hScalar]
    · simp [q, hi]
  let w : Profile
    | .inr (.inl i, none) => q i
    | _ => 0
  have hv (r : Index) (hr : flightFrameJetWeight r ≠ 0) : v r = 0 := by
    rcases r with i | ⟨i | i, _ | d⟩ <;> simp [flightFrameJetWeight] at hr
    all_goals rfl
  have hw (r : Index) (hr : flightFrameJetWeight r ≠ 1) : w r = 0 := by
    rcases r with i | ⟨i | i, _ | d⟩ <;> simp [flightFrameJetWeight] at hr
    all_goals rfl
  have hRoot : (Real.sqrt ‖k‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)).ne'
  have hSquare : (Real.sqrt ‖k‖ : ℂ)^2 = (‖k‖ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg k)]
  have hFactor : α * (‖k‖ : ℂ) = Complex.I * (Real.sqrt ‖k‖ : ℂ) := by
    have hCancel : (Real.sqrt ‖k‖ : ℂ)⁻¹ * (‖k‖ : ℂ) = (Real.sqrt ‖k‖ : ℂ) := by
      rw [← hSquare, pow_two, ← mul_assoc, inv_mul_cancel₀ hRoot, one_mul]
    change Complex.I / (Real.sqrt ‖k‖ : ℂ) * (‖k‖ : ℂ) = _
    rw [div_eq_mul_inv, mul_assoc, hCancel]
  have hMomentum :
      (if s then Complex.I else -Complex.I) * (Real.sqrt ‖k‖ : ℂ) =
        α * ((-flightFramePolarity s * ‖k‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_neg]
    rw [show α * (-(flightFramePolarity s : ℂ) * (‖k‖ : ℂ)) =
      -(flightFramePolarity s : ℂ) * (α * (‖k‖ : ℂ)) by ring, hFactor]
    cases s <;> simp [flightFramePolarity]
  have hLeft (r : Index) (hr : flightFrameJetWeight r = 0) :
      flightFrameFreePlane s k r sc = α * (v r : ℂ) := by
    rcases r with i | ⟨i | i, _ | d⟩
    · by_cases hi : i = sc
      · subst i
        simpa [flightFrameFreePlane, v, flightFramePlaneProfile, flightFrameQScale, e, sc]
          using hMomentum
      · simp [flightFrameFreePlane, v, flightFramePlaneProfile, e, hi]
    · simp [flightFrameJetWeight] at hr
    · by_cases hi : i = sc
      · subst i
        simp [flightFrameFreePlane, v, flightFramePlaneProfile, flightFrameQScale, α, e, sc,
          div_eq_mul_inv]
        ring
      · simp [flightFrameFreePlane, v, flightFramePlaneProfile, e, hi]
    · simp [flightFrameJetWeight] at hr
    · simp [flightFrameFreePlane, v, flightFramePlaneProfile]
  have hRight (r : Index) (hr : flightFrameJetWeight r = 1) :
      (flightFrameFreePlane b k * flightFrameProjector k) r j = β * (w r : ℂ) := by
    rcases r with i | ⟨i | i, _ | d⟩
    · simp [flightFrameJetWeight] at hr
    · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [flightFrameFreePlane, flightFrameProjector, β, w, hq, flight_frame_screen_row]
      · intro a _ ha
        simp [flightFrameFreePlane, ha.symm]
    · simp [flightFrameJetWeight] at hr
    · simp [Matrix.mul_apply, flightFrameFreePlane, w]
    · simp [flightFrameJetWeight] at hr
  let D : DensityRates := ⟨0,0,-flightFramePolarity s * ‖k‖,fun a => k a * 1,0,0⟩
  have hZeroTensor : flightFrameTensor e = 0 := by
    ext a d
    simp [flightFrameTensor, tt, e, sc]
  have hOne : e sc = 1 := by simp [e]
  have hD : flightFramePlaneMode c 1 k (flightFrameTensor e)
      ((-flightFramePolarity s) • flightFrameTensor e)
      (e sc) (-flightFramePolarity s * e sc) = D := by
    simp [hZeroTensor, hOne, flightFramePlaneMode, flightFramePlaneFree, D, mul_comm]
    rfl
  have hVJet : flightFrameJetSum c v = (0,D.entry) := by
    simp only [v, flight_frame_profile_jet, hD]
  let Q := flightFrameTensor q
  let V : DensityValues := ⟨c.kappa • Q,0,0⟩
  have hExpand : ((q,0,0) : Entries × Entries × (Axis → Entries)) =
      ∑ i : Component, q i • ((Pi.single i 1,0,0) : Entries × Entries × (Axis → Entries)) := by
    refine Prod.ext ?_ ?_
    · simpa only [Prod.fst_sum, Prod.smul_fst] using pi_single_expand q
    · have hPair : ((0,0) : Entries × (Axis → Entries)) = 0 := rfl
      simp only [Prod.snd_sum, Prod.smul_snd, hPair, smul_zero, Finset.sum_const_zero]
  have hSum : flightFrameJetSum c w = flightFrameFreeJet c (q,0,0) := by
    rw [hExpand, map_sum]
    simp only [flightFrameJetSum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option,
      w, flightFrameJetSlot, zero_smul, Finset.sum_const_zero, zero_add, add_zero, map_smul]
  have hWJet : flightFrameJetSum c w = (V.coords,0) := by
    rw [hSum, flight_frame_free_jet]
    apply Prod.ext
    · rfl
    · funext r
      rcases r with (⟨a,d,e⟩ | ⟨a,d⟩ | ⟨⟩ | a | a | ⟨a,d⟩) <;>
        simp [DensityRates.entry]
  let T := ((flightFrameRoot H)^2)⁻¹ • Q
  have hTT : FlightFrameTT (fun a => k a) T := by
    have hQ : FlightFrameTT (fun a => k a) Q := by
      simpa only [Q, hq] using flight_frame_profile_tt k j
    exact tt_scale hQ _
  have hScale : (flightFrameRoot H)^2 • T = Q := by
    change (flightFrameRoot H)^2 • (((flightFrameRoot H)^2)⁻¹ • Q) = Q
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hψ.ne'), one_smul]
  have hDecouple := flight_frame_plane_decouple c H hψ hH A k hTT 1 (-flightFramePolarity s * ‖k‖)
  dsimp only at hDecouple
  rw [hScale] at hDecouple
  have hZero :
      fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (z x)
        (flightFrameJetSum c w) (flightFrameJetSum c v) = 0 := by
    rw [hz, hWJet, hVJet]
    exact hDecouple
  rw [cross_profile_form c z x sc j α β v w hv hw hLeft hRight, hZero, Complex.ofReal_zero, mul_zero]

end QG.Scalar.Fields
