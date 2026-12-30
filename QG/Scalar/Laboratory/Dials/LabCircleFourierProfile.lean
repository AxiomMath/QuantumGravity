import QG.Scalar.Laboratory.Dials.LabCircleLiftDerivative
import QG.Scalar.Laboratory.Dials.LabCircleWeight
import QG.Scalar.Laboratory.Controls.LabVectorFourier

/-! The truly translated clock packet as a Hilbert-valued circle profile. -/

noncomputable section
open AddCircle Filter MeasureTheory Set
open scoped Interval Topology
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step Frequency ω)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

open private clockFrequencyIndex from QG.Scalar.Laboratory.Dials.LabCircleWeight

local instance : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

def labCircleProfile {C : Circle D S ε y g t} (P : Trajectory C)
    (v : ℝ → x.H.E) (a z : ℝ) : x.H.E :=
  C.ψ (-1+(z-a/S)) • P.U (z-a/S) a (v (z-a/S))

theorem labCircleProfile_continuous {C : Circle D S ε y g t} (P : Trajectory C)
    {v : ℝ → x.H.E} (hv : Continuous v) : Continuous (labCircleProfile P v).uncurry := by
  have h : Continuous (fun q : ℝ × ℝ => (q.1, q.2-q.1/S)) := by fun_prop
  exact ((C.pulse.1 0).continuous.comp (by fun_prop)).smul
    ((labCircle_fibreColumn_continuous P hv).comp h)

private theorem labCircleProfile_zero {C : Circle D S ε y g t} (P : Trajectory C)
    (v : ℝ → x.H.E) {a z : ℝ} (hz : z ∉ Ioo (a/S-C.Δ) (a/S+C.Δ)) :
    labCircleProfile P v a z = 0 := by
  have he : C.ψ (-1+(z-a/S)) = 0 := by
    by_contra hn
    have h := C.pulse.2.1 (subset_closure hn)
    exact hz ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [labCircleProfile, he]

private theorem labCircleProfile_support {C : Circle D S ε y g t} (_P : Trajectory C)
    (hS : 0 < S) {a : ℝ} (ha : a ∈ Icc (-S) (4*S)) :
    -8 < a/S-C.Δ ∧ a/S+C.Δ < 8 := by
  have hlo : -1 ≤ a/S := (le_div_iff₀ hS).mpr (by linarith [ha.1])
  have hhi : a/S ≤ 4 := (div_le_iff₀ hS).mpr ha.2
  exact ⟨by linarith [C.narrow.2.1], by linarith [C.narrow.2.1]⟩

/-- The offset integral is the original Haar-normalized Fourier coefficient
on the physical circle, with its pulse-weight factor unaltered. -/
theorem labCircleLiftColumn_eq_fourierCoeffOn {C : Circle D S ε y g t} (P : Trajectory C)
    (hS : 0 < S) {a : ℝ} (ha : a ∈ Icc (-S) (4*S)) {r : ℕ} (k : Frequency r)
    (v : ℝ → x.H.E) (K : ℝ → Op x.H) :
    labCircleLiftColumn C k a (fun θ => K (a/S+θ) (P.U θ a (v θ))) =
      (4 / C.weight r) • fourierCoeffOn (show (-8 : ℝ) < 8 by norm_num)
        (fun z => K z (labCircleProfile P v a z)) (clockFrequencyIndex k) := by
  let F (z : ℝ) := cis (-ω k*z) • K z (labCircleProfile P v a z)
  have hFourier (z : ℝ) : fourier (-(clockFrequencyIndex k))
      (z : AddCircle ((8 : ℝ) - (-8))) = cis (-ω k*z) := by
    rw [fourier_coe_apply, cis, ω]
    congr 1
    simp only [clockFrequencyIndex, Int.cast_neg, Int.cast_sub, Int.cast_natCast]
    push_cast
    ring
  have hSmall : a/S-C.Δ ≤ a/S+C.Δ := by linarith [C.narrow.1]
  have hSupport := labCircleProfile_support P hS ha
  have hZero (z : ℝ) (hz : z ∉ Ioc (a/S-C.Δ) (a/S+C.Δ)) : F z = 0 := by
    simp [F, labCircleProfile_zero P v (fun h => hz (Ioo_subset_Ioc_self h))]
  have hIntegral :
      (∫ θ in (-C.Δ)..C.Δ, labCirclePhase C (ω k) a θ • K (a/S+θ) (P.U θ a (v θ))) =
        ∫ z in (-8 : ℝ)..8, F z := by
    calc
      _ = ∫ θ in (-C.Δ)..C.Δ, F (a/S+θ) := by
        apply intervalIntegral.integral_congr
        intro θ _
        have he : a/S+θ-a/S = θ := by ring
        simp only [F, labCircleProfile, labCirclePhase, he, mul_smul, map_smul]
      _ = ∫ z in (a/S-C.Δ)..(a/S+C.Δ), F z := by
        rw [intervalIntegral.integral_comp_add_left, sub_eq_add_neg]
      _ = _ := by
        rw [intervalIntegral.integral_of_le hSmall,
          intervalIntegral.integral_of_le (by norm_num : (-8 : ℝ) ≤ 8),
          setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        exact fun z hz => hZero z (fun hz' => hz ⟨hSupport.1.trans hz'.1, hz'.2.trans hSupport.2.le⟩)
  rw [labCircleLiftColumn, hIntegral, fourierCoeffOn_eq_integral]
  simp_rw [hFourier]
  rw [smul_smul]
  congr 1
  norm_num
  ring

end QG.Scalar.Laboratory
