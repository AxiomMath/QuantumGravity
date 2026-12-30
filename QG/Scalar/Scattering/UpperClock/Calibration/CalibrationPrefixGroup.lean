import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourGroupLimit
import QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction
import QG.Scalar.Scattering.Gram
import QG.Canonical.CellFrame
import Mathlib.Analysis.Calculus.MeanValue

/-! Strong and spectral limits of the consistent bounded prefixes of
one colour of the particle calibration. -/

noncomputable section

open Filter NormedSpace Set
open scoped Topology

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition Canonical BoundedInteraction
open private exponential_hasDerivAt from QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction

variable {H : Hilbert}

local instance : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

private theorem exponentialGroup_intertwines {P A B : Op H} (h : SemiconjBy P A B)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) (v : H.E) :
    P ((Group.exponentialGroup A hA).U t v) = (Group.exponentialGroup B hB).U t (P v) := by
  exact DFunLike.congr_fun ((h.smul_right Complex.I).smul_right t).exp_right.eq v

private theorem exponentialGroup_sub_le (A : Op H) (hA : IsSelfAdjoint A) (t : ℝ) (v : H.E) :
    ‖(Group.exponentialGroup A hA).U t v - v‖ ≤ |t| * ‖A v‖ := by
  let W := Group.exponentialGroup A hA
  have hDer (s : ℝ) : HasDerivAt (fun u => W.U u v) (Complex.I • W.U s (A v)) s := by
    have hComm := exponentialGroup_intertwines (Commute.refl A) hA hA s v
    rw [← hComm]
    exact exponential_hasDerivAt A v s
  have hBound (s : ℝ) : ‖deriv (fun u => W.U u v) s‖ ≤ ‖A v‖ := by
    rw [(hDer s).deriv, norm_smul, Complex.norm_I, one_mul, (W.U s).norm_map]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
    (fun s _ => (hDer s).differentiableAt) (fun s _ => hBound s)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ (0 : ℝ)) (mem_univ t)
  simpa only [W.zero, sub_zero, Real.norm_eq_abs, mul_comm] using h

variable {c : Constants} (x : Realized c)

private theorem exponentialGroup_decaysOnFree (A : Op x.H) (hA : IsSelfAdjoint A)
    (hd : CellFrame.decaysOnFree x A) (t : ℝ) :
    CellFrame.decaysOnFree x (unitaryOp ((Group.exponentialGroup A hA).U t) - 1) := by
  intro out v
  apply squeeze_zero_norm (fun s => exponentialGroup_sub_le A hA t (x.F.free s v))
  simpa only [norm_zero, mul_zero] using (hd out v).norm.const_mul |t|

private theorem prefixGroup_decaysOnFree (P : ℕ → Op x.H) (W : ℕ → ℝ → Unitary x.H x.H)
    (V : ℝ → Unitary x.H x.H)
    (hp : ∀ m, P m * P m = P m)
    (hl : ∀ v : x.H.E, Tendsto (fun m => P m v) atTop (𝓝 v))
    (hf : ∀ m t, Commute (P m) (x.F.free t : Op x.H))
    (hr : ∀ m t v, P m v = v → V t v = W m t v)
    (hd : ∀ m t, CellFrame.decaysOnFree x (unitaryOp (W m t) - 1)) (t : ℝ) :
    CellFrame.decaysOnFree x (unitaryOp (V t) - 1) := by
  intro out v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := ((Metric.tendsto_nhds.mp (hl v)) (ε / 4) (by positivity)).exists
  rw [dist_comm, dist_eq_norm] at hm
  have hFix (s : ℝ) : P m (x.F.free s (P m v)) = x.F.free s (P m v) := by
    have h := DFunLike.congr_fun (hf m s).eq (P m v)
    change P m (x.F.free s (P m v)) = x.F.free s (P m (P m v)) at h
    rw [h, show P m (P m v) = P m v from DFunLike.congr_fun (hp m) v]
  let T : Op x.H := unitaryOp (V t) - 1
  have hTail (s : ℝ) : ‖T (x.F.free s (v - P m v))‖ ≤ 2 * ‖v - P m v‖ := by
    change ‖V t (x.F.free s (v - P m v)) - x.F.free s (v - P m v)‖ ≤ _
    refine (norm_sub_le _ _).trans_eq ?_
    rw [(V t).norm_map, free_norm s, two_mul]
  filter_upwards [(Metric.tendsto_nhds.mp (hd m t out (P m v))) (ε / 2) (by positivity)]
    with s hs
  rw [dist_zero_right] at hs ⊢
  change ‖T (x.F.free s v)‖ < ε
  have he : T (x.F.free s (P m v)) = (unitaryOp (W m t) - 1) (x.F.free s (P m v)) := by
    change V t (x.F.free s (P m v)) - x.F.free s (P m v) =
      W m t (x.F.free s (P m v)) - x.F.free s (P m v)
    rw [hr _ _ _ (hFix s)]
  calc
    ‖T (x.F.free s v)‖ =
        ‖T (x.F.free s (v - P m v)) + T (x.F.free s (P m v))‖ := by
      rw [← map_add, ← map_add, sub_add_cancel]
    _ ≤ ‖T (x.F.free s (v - P m v))‖ + ‖T (x.F.free s (P m v))‖ := norm_add_le _ _
    _ < ε := by
      rw [he]
      linarith [hTail s]

/-- The unitary groups of compatible bounded prefixes assemble into a
positive-sign Stone group. On each prefix both the orbit and the graph
are exact, and both free ends follow from decay on the prefixes. -/
theorem exists_prefixGroup (P A : ℕ → Op x.H) (hs : ∀ m, IsSelfAdjoint (A m))
    (hp : ∀ m, P m * P m = P m) (hps : ∀ m, IsSelfAdjoint (P m))
    (hl : ∀ v : x.H.E, Tendsto (fun m => P m v) atTop (𝓝 v))
    (hc : ∀ m n, m ≤ n → P m * A n = A m * P m)
    (hf : ∀ m t, Commute (P m) (x.F.free t : Op x.H))
    (hd : ∀ m, CellFrame.decaysOnFree x (A m)) :
    ∃ (V : ℝ → Unitary x.H x.H) (H : Spectrum x.H),
      (∀ s t v, V s (V t v) = V (s+t) v) ∧
      (∀ v, Continuous fun t => V t v) ∧
      (∀ t v, V t v = H.bounded (wave t) v) ∧
      (∀ m t v, P m v = v → V t v = (Group.exponentialGroup (A m) (hs m)).U t v) ∧
      (∀ m v w, P m v = v → (Graph H.operator v w ↔ A m v = w)) ∧
      ∀ t, CellFrame.decaysOnFree x (unitaryOp (V t) - 1) := by
  let W (m : ℕ) := Group.exponentialGroup (A m) (hs m)
  have hReduce (m : ℕ) (t : ℝ) (v : x.H.E) : P m ((W m).U t v) = (W m).U t (P m v) :=
    exponentialGroup_intertwines (hc m m le_rfl) (hs m) (hs m) t v
  have hRestrict (m n : ℕ) (hm : m ≤ n) (t : ℝ) (v : x.H.E) :
      (W n).U t (P m v) = (W m).U t (P m v) := by
    have h : SemiconjBy (P m) (A m) (A n) := by
      change P m * A m = A n * P m
      simpa only [star_mul, (hps m).star_eq, (hs m).star_eq, (hs n).star_eq] using
        (congrArg star (hc m n hm)).symm
    exact (exponentialGroup_intertwines h (hs m) (hs n) t v).symm.trans (hReduce m t v)
  obtain ⟨V, G, hAdd, hCont, hStone, hOrbit, hGraph⟩ :=
    Fields.wickVertexDyadic_colourGroupLimit P (fun m => (W m).U) hp hl
      (fun m => (W m).add) (fun m => (W m).continuous) hReduce hRestrict
  refine ⟨V, G, hAdd, hCont, hStone, hOrbit, ?_, ?_⟩
  · intro m v w hv
    rw [hGraph m v w hv]
    have hDer : HasDerivAt (fun t => (W m).U t v) (Complex.I • A m v) 0 := by
      simpa only [W, Group.exponentialGroup_apply, zero_smul, exp_zero, one_apply_eq_self] using
        exponential_hasDerivAt (A m) v 0
    constructor
    · intro h
      exact (smul_right_injective x.H.E Complex.I_ne_zero) (hDer.unique h)
    · rintro rfl
      exact hDer
  · exact prefixGroup_decaysOnFree x P (fun m => (W m).U) V hp hl hf hOrbit
      (fun m => exponentialGroup_decaysOnFree x (A m) (hs m) (hd m))

end QG.Scalar.Scattering.ParticleCalibration
