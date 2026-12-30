import QG.Scalar.Fields.Flight.Columns.FlightFrameWeightMultiplier
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysicalMap
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysicalEq
import QG.Scalar.Fields.Flight.Screen.FlightFrameDual

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped BoundedContinuousFunction ComplexConjugate

local notation "Op" => FourierLp →L[ℝ] FourierLp

open scoped Convolution

theorem flight_frame_scalar_operator {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    {a : Space3 → ℂ} (ha : Measurable a) (h : ∀ k, (1+b*‖k‖) * ‖a k‖ ≤ M) :
    ∃ X Y : (Space3 →ᵇ ℝ) →L[ℝ] (Op),
    ∀ (p : Space3 →ᵇ ℝ) {d : Space3 → ℂ}, Measurable d → Integrable d →
    (∀ x, x ≠ 0 → radialAngularInverse d x = (p x : ℂ)) →
    (∀ u : FourierLp, ⇑(X p u) =ᵐ[volume]
        radialAngularProductSpectrum d (fun k => conj (a (-k) * u (-k)))) ∧
    (∀ u : FourierLp, ⇑(Y p u) =ᵐ[volume] fun k => conj (a k) *
        radialAngularProductSpectrum d (fun q => conj (u (-q))) k) ∧
    (∀ u v, (∫ k, conj (X p u k) * v k) = ∫ k, conj (Y p v k) * u k) ∧
    ∀ D ≥ (0:ℝ), (∀ j : ℕ, j ≤ 8 →
      let f := fun k : Space3 => (1+b*‖k‖)^j * ‖d k‖
      Integrable f ∧ lpNorm f 1 volume ≤ D) →
    ∀ R ∈ ({X p,Y p} : Set (Op)), ∀ j i : ℕ, j ≤ 8 → i ≤ 8 → i ≤ j+1 →
    let w := fun k : Space3 => 1+b*‖k‖
    ∀ u : FourierLp, MemLp (fun k => w k ^ j • u k) 2 volume →
      MemLp (fun k => w k ^ i • R u k) 2 volume ∧
      lpNorm (fun k => w k ^ i • R u k) 2 volume ≤
        (‖radialAngularFactor‖ * D * M) * lpNorm (fun k => w k ^ j • u k) 2 volume := by
  obtain ⟨P, Q, hP, hQ, hAdj, hWeight⟩ := flight_frame_weight_multiplier hb hM ha h
  obtain ⟨C, hC⟩ := flight_frame_physical_map
  let comp := ContinuousLinearMap.compL ℝ FourierLp FourierLp FourierLp
  let X := (comp.flip (P.restrictScalars ℝ)).comp C
  let Y := (comp (Q.restrictScalars ℝ)).comp C
  refine ⟨X, Y, ?_⟩
  intro p d hd hi hp
  have hX (u : FourierLp) : X p u = C p (P u) := rfl
  have hY (u : FourierLp) : Y p u = Q (C p u) := rfl
  have hCp := flight_frame_physical_eq hd hi hp (hC p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    rw [hX]
    have hReflect : (fun k => conj (P u (-k))) =ᵐ[volume] fun k => conj (a (-k) * u (-k)) := by
      have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
      filter_upwards [hNeg.ae (hP u)] with k hk
      exact congrArg (fun z : ℂ => conj z) hk
    refine (hCp (P u)).trans (.of_eq ?_)
    unfold radialAngularProductSpectrum
    rw [convolution_congr _ EventuallyEq.rfl hReflect]
  · intro u
    rw [hY]
    refine (hQ (C p u)).trans ?_
    exact (hCp u).mono fun k hk => congrArg (conj (a k) * ·) hk
  · intro u v
    rw [hX, hY]
    let S (z : FourierLp) := radialAngularProductSpectrum d (fun k => conj (z (-k)))
    have hPair (x y : FourierLp) : (∫ k, conj (C p x k) * y k) = ∫ k, conj (S x k) * y k :=
      integral_congr_ae ((hCp x).mono fun k hk => congrArg (fun z : ℂ => conj z * y k) hk)
    calc
      _ = ∫ k, conj (S (P u) k) * v k := hPair (P u) v
      _ = ∫ k, conj (S v k) * P u k := flight_frame_dual hd hi (P u) v
      _ = ∫ k, conj (C p v k) * P u k := (hPair v (P u)).symm
      _ = _ := by
        have he := congrArg (fun z : ℂ => conj z) (hAdj u (C p v))
        simp only [← integral_conj, map_mul, starRingEnd_self_apply] at he
        simpa only [mul_comm] using he
  · intro D hD₀ hD R hR j i hj hi₈ hij w u hu
    obtain ⟨L, hL, _, hLW⟩ := flight_frame_convolution hd hi
    have hCL (v : FourierLp) : C p v = L v :=
      Lp.ext ((hCp v).trans (hL v).symm)
    have hCW (n : ℕ) (hn : n ≤ 8) (v : FourierLp)
        (hv : MemLp (fun k => w k ^ n • v k) 2 volume) :
        MemLp (fun k => w k ^ n • C p v k) 2 volume ∧
        lpNorm (fun k => w k ^ n • C p v k) 2 volume ≤
          (‖radialAngularFactor‖ * D) * lpNorm (fun k => w k ^ n • v k) 2 volume := by
      obtain ⟨hm, he⟩ := hD n hn
      obtain ⟨hmL, heL⟩ := hLW hb n hm v hv
      rw [hCL]
      exact ⟨hmL, heL.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (norm_nonneg _)) lpNorm_nonneg)⟩
    rcases Set.mem_insert_iff.mp hR with hRX | hRY
    · subst R
      obtain ⟨hmP, heP⟩ := hWeight P (by simp) j i hij u hu
      obtain ⟨hmC, heC⟩ := hCW i hi₈ (P u) hmP
      rw [hX]
      refine ⟨hmC, heC.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left heP (mul_nonneg (norm_nonneg _) hD₀)).trans_eq
        (mul_assoc ..).symm
    · have hEq : R = Y p := Set.mem_singleton_iff.mp hRY
      subst R
      obtain ⟨hmC, heC⟩ := hCW j hj u hu
      obtain ⟨hmQ, heQ⟩ := hWeight Q (by simp) j i hij (C p u) hmC
      rw [hY]
      refine ⟨hmQ, heQ.trans ?_⟩
      refine (mul_le_mul_of_nonneg_left heC hM).trans_eq ?_
      ring

end QG.Scalar.Fields
