import QG.Scalar.Fields.Flight.Screen.FlightFrameConvolution

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped InnerProductSpace ComplexConjugate

open scoped ENNReal

theorem flight_frame_weight_multiplier {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    {a : Space3 → ℂ} (ha : Measurable a) (h : ∀ k, (1+b*‖k‖) * ‖a k‖ ≤ M) :
    ∃ P Q : FourierLp →L[ℂ] FourierLp,
      (∀ u, ⇑(P u) =ᵐ[volume] fun k => a k * u k) ∧
      (∀ u, ⇑(Q u) =ᵐ[volume] fun k => conj (a k) * u k) ∧
      (∀ u v, (∫ k, conj (P u k) * v k) = ∫ k, conj (u k) * Q v k) ∧
      ∀ R ∈ ({P,Q} : Set (FourierLp →L[ℂ] FourierLp)), ∀ j i : ℕ, i ≤ j+1 →
      let w := fun k : Space3 => 1+b*‖k‖
      ∀ u : FourierLp, MemLp (fun k => w k ^ j • u k) 2 volume →
        MemLp (fun k => w k ^ i • R u k) 2 volume ∧
        lpNorm (fun k => w k ^ i • R u k) 2 volume ≤
          M * lpNorm (fun k => w k ^ j • u k) 2 volume := by
  have hw₁ (k : Space3) : 1 ≤ 1 + b * ‖k‖ :=
    le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg _))
  have hMul {d : Space3 → ℂ} (hd : Measurable d)
      (hdM : ∀ k, (1 + b * ‖k‖) * ‖d k‖ ≤ M) :
      ∃ R : FourierLp →L[ℂ] FourierLp, ∀ u, ⇑(R u) =ᵐ[volume] fun k => d k * u k := by
    have hdBound (k : Space3) : ‖d k‖ ≤ M := by
      calc
        ‖d k‖ = 1 * ‖d k‖ := (one_mul _).symm
        _ ≤ (1 + b * ‖k‖) * ‖d k‖ := mul_le_mul_of_nonneg_right (hw₁ k) (norm_nonneg _)
        _ ≤ M := hdM k
    have hdLp : MemLp d ∞ volume :=
      memLp_top_of_bound hd.aestronglyMeasurable M (.of_forall hdBound)
    refine ⟨((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2) (hdLp.toLp d), fun u => ?_⟩
    exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (hdLp.toLp d) u).trans
      (hdLp.coeFn_toLp.mono fun k hk => by
        change hdLp.toLp d k * u k = d k * u k
        rw [hk])
  have hConj (k : Space3) : (1 + b * ‖k‖) * ‖conj (a k)‖ ≤ M := by
    simpa only [Complex.norm_conj] using h k
  obtain ⟨P, hP⟩ := hMul ha h
  obtain ⟨Q, hQ⟩ := hMul (Complex.continuous_conj.measurable.comp ha) hConj
  have hGraph {d : Space3 → ℂ} {R : FourierLp →L[ℂ] FourierLp}
      (hR : ∀ u, ⇑(R u) =ᵐ[volume] fun k => d k * u k)
      (hdM : ∀ k, (1 + b * ‖k‖) * ‖d k‖ ≤ M) (j i : ℕ) (hij : i ≤ j + 1) :
      let w := fun k : Space3 => 1 + b * ‖k‖
      ∀ u : FourierLp, MemLp (fun k => w k ^ j • u k) 2 volume →
        MemLp (fun k => w k ^ i • R u k) 2 volume ∧
        lpNorm (fun k => w k ^ i • R u k) 2 volume ≤
          M * lpNorm (fun k => w k ^ j • u k) 2 volume := by
    intro w u hu
    let f (k : Space3) := w k ^ j • u k
    let g (k : Space3) := w k ^ i • R u k
    have hw : Measurable w := measurable_const.add (measurable_const.mul measurable_norm)
    have hw₀ (k : Space3) : 0 ≤ w k := zero_le_one.trans (hw₁ k)
    have hgMeas : AEStronglyMeasurable g volume :=
      (hw.pow_const i).aestronglyMeasurable.smul (Lp.aestronglyMeasurable (R u))
    have hMajor : MemLp (M • f) 2 volume := hu.const_smul M
    have hDom : ∀ᵐ k ∂volume, ‖g k‖ ≤ ‖(M • f) k‖ := by
      filter_upwards [hR u] with k hk
      simp only [f, g, hk, Pi.smul_apply, norm_smul, norm_mul, Real.norm_of_nonneg hM,
        Real.norm_of_nonneg (pow_nonneg (hw₀ k) _)]
      calc
        _ ≤ w k ^ (j + 1) * (‖d k‖ * ‖u k‖) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hw₁ k) hij)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (w k * ‖d k‖) * (w k ^ j * ‖u k‖) := by
          rw [pow_succ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hdM k)
          (mul_nonneg (pow_nonneg (hw₀ k) _) (norm_nonneg _))
    refine ⟨hMajor.mono hgMeas hDom, ?_⟩
    change lpNorm g 2 volume ≤ M * lpNorm f 2 volume
    calc
      _ ≤ lpNorm (M • f) 2 volume := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact ENNReal.toReal_mono hMajor.eLpNorm_ne_top (eLpNorm_mono_ae hgMeas hDom)
      _ = _ := by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hM]
  refine ⟨P, Q, hP, hQ, ?_, ?_⟩
  · intro u v
    apply integral_congr_ae
    filter_upwards [hP u, hQ v] with k hku hkv
    simp only [hku, hkv, Function.comp_apply, map_mul]
    ring
  · intro R hR
    rcases Set.mem_insert_iff.mp hR with hEq | hEq
    · subst R
      exact hGraph hP h
    · have hRQ : R = Q := Set.mem_singleton_iff.mp hEq
      subst R
      exact hGraph hQ hConj

end QG.Scalar.Fields
