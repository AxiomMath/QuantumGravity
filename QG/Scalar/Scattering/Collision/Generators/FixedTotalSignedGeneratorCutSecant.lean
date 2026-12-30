import QG.Scalar.Scattering.Collision.Mixed.WeightedSignedDuhamel
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedPerturbedEvolution

/-! Finite signed generator secants and the exact decreasing occupation weights. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Interval Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private exponential_intertwining_duhamel continuous_exp_time
  from QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel
open private signedDuHamel_reverse_mem from QG.Scalar.Scattering.Collision.Mixed.WeightedSignedDuhamel

variable {P : Four} {hP : P ∈ futureCone}

local notation "H" => fixedTotalOccupationSumHilbert P hP
local notation "Fibre" => FixedTotalOccupationSum P hP

local instance : NormedSpace ℝ (Op H) := NormedSpace.restrictScalars ℝ ℂ _
local instance : ContinuousSMul ℝ (Op H) :=
  ⟨show Continuous (fun p : ℝ × Op H => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private theorem weightDecode_weightCut (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) (u : Fibre) :
    fixedTotalWeightDecode β hβ (fixedTotalWeightCut β hβ N u) =
      fixedTotalOccupationCut N u := by
  ext n
  rw [fixedTotalWeightDecode_apply, fixedTotalWeightCut_apply, fixedTotalOccupationCut_apply]
  split_ifs with hn
  · rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      show -β * (n : ℝ) + β*n = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
  · exact smul_zero _

/-- The signed finite-cut generator acts from the incoming weight to
the outgoing weight on the original screened occupation space. -/
def fixedTotalSignedWeightedGeneratorCut (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (N : ℕ) (T : Op H) : Op H :=
  (fixedTotalWeightCut β hβ N).comp ((Complex.I • T).comp (fixedTotalWeightDecode α hα))

theorem fixedTotalSignedWeightedGeneratorCut_decode
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (N : ℕ) (T : Op H)
    (hT : ∀ u : Fibre, fixedTotalOccupationCut N (T u) = T u) (u : Fibre) :
    fixedTotalWeightDecode β hβ (fixedTotalSignedWeightedGeneratorCut α β hα hβ N T u) =
      (Complex.I • T) (fixedTotalWeightDecode α hα u) := by
  change fixedTotalWeightDecode β hβ (fixedTotalWeightCut β hβ N
    (Complex.I • T (fixedTotalWeightDecode α hα u))) = _
  rw [weightDecode_weightCut, map_smul, hT]
  rfl

theorem fixedTotalSignedWeightedGeneratorCut_slope_decode
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (N : ℕ) (T : ℝ → Op H)
    (hT : ∀ y (u : Fibre), fixedTotalOccupationCut N (T y u) = T y u)
    (x y : ℝ) (u : Fibre) :
    fixedTotalWeightDecode β hβ
      (slope (fun z => fixedTotalSignedWeightedGeneratorCut α β hα hβ N (T z)) x y u) =
      slope (fun z => Complex.I • T z) x y (fixedTotalWeightDecode α hα u) := by
  rw [slope_def_module, slope_def_module]
  change fixedTotalWeightDecode β hβ ((↑((y-x)⁻¹) : ℂ) •
    (fixedTotalSignedWeightedGeneratorCut α β hα hβ N (T y) u -
      fixedTotalSignedWeightedGeneratorCut α β hα hβ N (T x) u)) =
    (↑((y-x)⁻¹) : ℂ) • ((Complex.I • T y) (fixedTotalWeightDecode α hα u) -
      (Complex.I • T x) (fixedTotalWeightDecode α hα u))
  rw [map_smul, map_sub, fixedTotalSignedWeightedGeneratorCut_decode α β hα hβ N _ (hT y),
    fixedTotalSignedWeightedGeneratorCut_decode α β hα hβ N _ (hT x)]

private theorem weighted_signed_duhamel_cut_on_interval
    {d₀ d₁ d₂ d₃ : Op H} (hd₃ : Function.Injective d₃)
    (X Y : Op H) (t : ℝ) (u : Fibre) (L R : ℝ → Op H) (B : Op H) (a b : Fibre)
    (hL : ∀ s ∈ uIcc 0 t, ∀ v, d₃ (L s v) = exp (s • X) (d₂ v))
    (hR : ∀ s ∈ uIcc 0 t, ∀ v, d₁ (R s v) = exp (s • Y) (d₀ v))
    (hB : ∀ v, d₂ (B v) = (Y-X) (d₁ v))
    (ha : d₃ a = exp (t • X) (d₀ u)) (hb : d₃ b = exp (t • Y) (d₀ u))
    (hI : IntervalIntegrable (fun s => L (t-s) (B (R s u))) volume 0 t) :
    b-a = ∫ s in 0..t, L (t-s) (B (R s u)) := by
  apply hd₃
  rw [map_sub, hb, ha, ← d₃.intervalIntegral_comp_comm hI]
  have he := exponential_intertwining_duhamel X Y (1 : Op H) t
  simp only [one_mul, mul_one] at he
  have hIc : IntervalIntegrable (fun s : ℝ => exp ((t-s) • X) * (Y-X) * exp (s • Y)) volume 0 t :=
    ((((continuous_exp_time X).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_exp_time Y)).intervalIntegrable 0 t
  have he' := congrArg (fun A : Op H => A (d₀ u)) he
  let ed : Op H →L[ℂ] Fibre := ContinuousLinearMap.apply ℂ Fibre (d₀ u)
  change (exp (t • Y) - exp (t • X)) (d₀ u) = ∫ s in 0..t, d₃ (L (t-s) (B (R s u)))
  rw [← show (∫ s in 0..t, ed (exp ((t-s) • X) * (Y-X) * exp (s • Y))) =
      (exp (t • Y) - exp (t • X)) (d₀ u) by
    rw [ed.intervalIntegral_comp_comm hIc]
    exact he'.symm]
  apply intervalIntegral.integral_congr
  intro s hs
  change _ = d₃ (L (t-s) (B (R s u)))
  rw [hL (t-s) (signedDuHamel_reverse_mem hs), hB, hR s hs]
  rfl

/-- An exact finite-cut signed Duhamel slope with the two group links
and the generator secant represented at their actual occupation weights. -/
theorem fixedTotalSignedWeightedGroup_cut_slope
    (α γ β η : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (N : ℕ) (T : ℝ → Op H) (hT : ∀ y (u : Fibre), fixedTotalOccupationCut N (T y u) = T y u)
    (L R : ℝ → Op H) (F : ℝ → Fibre) (x y t : ℝ) (u : Fibre)
    (hL : ∀ s ∈ uIcc 0 t, ∀ v, fixedTotalWeightDecode η hη (L s v) =
      exp (s • (Complex.I • T x)) (fixedTotalWeightDecode β hβ v))
    (hR : ∀ s ∈ uIcc 0 t, ∀ v, fixedTotalWeightDecode γ hγ (R s v) =
      exp (s • (Complex.I • T y)) (fixedTotalWeightDecode α hα v))
    (hF : ∀ z, fixedTotalWeightDecode η hη (F z) =
      exp (t • (Complex.I • T z)) (fixedTotalWeightDecode α hα u))
    (hI : IntervalIntegrable (fun s => L (t-s)
      ((fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T y) -
        fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T x)) (R s u))) volume 0 t) :
    slope F x y = ∫ s in 0..t, L (t-s)
      (slope (fun z => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T z)) x y (R s u)) := by
  let B (z : ℝ) := fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T z)
  let d := (y-x)⁻¹
  have he : (fun s => L (t-s) (slope B x y (R s u))) =
      fun s => (d : ℂ) • L (t-s) ((B y - B x) (R s u)) := by
    funext s
    rw [slope_def_module]
    change L (t-s) ((d : ℂ) • ((B y - B x) (R s u))) = _
    rw [map_smul]
  have hB (v : Fibre) : fixedTotalWeightDecode β hβ ((B y - B x) v) =
      (Complex.I • T y - Complex.I • T x) (fixedTotalWeightDecode γ hγ v) := by
    rw [sub_apply, map_sub, sub_apply]
    rw [fixedTotalSignedWeightedGeneratorCut_decode γ β hγ hβ N _ (hT y),
      fixedTotalSignedWeightedGeneratorCut_decode γ β hγ hβ N _ (hT x)]
  have h := weighted_signed_duhamel_cut_on_interval (fixedTotalWeightDecode_injective η hη)
    (Complex.I • T x) (Complex.I • T y) t u L R (B y-B x) (F x) (F y)
    hL hR hB (hF x) (hF y) hI
  change slope F x y = ∫ s in 0..t, L (t-s) (slope B x y (R s u))
  rw [he, intervalIntegral.integral_smul, slope_def_module, h]
  rfl

end QG.Scalar.Scattering
