import QG.Scalar.Geometry.Dirichlet.HamiltonianBranch
import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Geometry.Flow.ScaleInterpolation

/-! Joint continuity of solved families in every weighted phase norm. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel Boson Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

variable {c : Constants}

/-- Uniform bounds at all weighted orders lift continuity of the initial
order-two data to joint parameter and time continuity on the solved interval. -/
theorem HamiltonianBranch.family_continuous (H : HamiltonianBranch c)
    {P : Type*} [TopologicalSpace P] {S : Set P} {z : P → Amp} {u : P → ℝ → Amp}
    {r T : ℝ} {L : ℕ → ℝ} (hr : r ≤ H.radius) (hs : ∀ p ∈ S, SmoothEnergy (z p))
    (hz : ContinuousOn (coordinates 2 ∘ z) S)
    (hu : ∀ p ∈ S, solves r H.gradient.grad (z p) (u p) T)
    (hb : ∀ p ∈ S, ∀ t, |t| ≤ T → ∀ m, xNorm m (u p t) ≤ L m) (m : ℕ) :
    ContinuousOn (fun p : P × ℝ => coordinates m (u p.1 p.2)) (S ×ˢ Icc (-T) T) := by
  intro p₀ hp₀
  let l := 𝓝[S ×ˢ Icc (-T) T] p₀
  let f (p : P × ℝ) := coordinates m (u p.1 p.2)
  let g (p : P × ℝ) := coordinates m (u p₀.1 p.2)
  let d (p : P × ℝ) := dist (coordinates 2 (z p.1)) (coordinates 2 (z p₀.1))
  change Tendsto f l (𝓝 (f p₀))
  have hp : p₀.1 ∈ S := hp₀.1
  have ht₀ : |p₀.2| ≤ T := abs_le.mpr hp₀.2
  have hfst : Tendsto Prod.fst l (𝓝[S] p₀.1) :=
    continuous_fst.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h.1)
  have hsnd : Tendsto Prod.snd l (𝓝 p₀.2) :=
    continuous_snd.continuousAt.continuousWithinAt
  have hd : Tendsto d l (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ((hz p₀.1 hp).tendsto.comp hfst)
  have hg : Tendsto g l (𝓝 (f p₀)) :=
    (solves_coordinates_hasDerivAt (hu p₀.1 hp) m p₀.2 hp₀.2).continuousAt.tendsto.comp hsnd
  obtain ⟨K, hK, hstable⟩ := H.stable
  have hL (n : ℕ) : 0 ≤ L n := (xNorm_nonneg _ _).trans (hb p₀.1 hp p₀.2 ht₀ n)
  let B := Real.sqrt (Fintype.card Component)
  let C := 2 * B * Real.exp (K * L 3 * T)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg zero_le_two hB) (Real.exp_pos _).le
  have hweak (p : P × ℝ) (hps : p.1 ∈ S) (ht : |p.2| ≤ T) :
      normAmp (u p.1 p.2 - u p₀.1 p.2) ≤ C * d p := by
    have hX := x_sub (hs p.1 hps 2) (hs p₀.1 hp 2)
    have hinit : normAmp (z p.1 - z p₀.1) ≤ B * d p := by
      refine (amplitude_norm_of_X hX).2.trans ?_
      simpa only [B, d, dist_eq_norm, coordinates_sub (hs p.1 hps 2) (hs p₀.1 hp 2)] using
        xNorm_le_coordinates hX
    calc
      _ ≤ 2 * normAmp (z p.1 - z p₀.1) * Real.exp (K * L 3 * |p.2|) :=
        hstable hr (hu p.1 hps) (hu p₀.1 hp) (fun t ht' => hb p₀.1 hp t ht' 3) p.2 ht
      _ ≤ 2 * (B * d p) * Real.exp (K * L 3 * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinit zero_le_two)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (mul_nonneg hK.le (hL 3))))
          (Real.exp_pos _).le (mul_nonneg zero_le_two (mul_nonneg hB dist_nonneg))
      _ = _ := by dsimp only [C]; ring
  let F (p : P × ℝ) := (C * d p) ^ 3 * (2 * L (4 * m))
  have hF : Tendsto F l (𝓝 0) := by
    simpa only [F, mul_zero, zero_pow (by decide : 3 ≠ 0), zero_mul] using
      ((hd.const_mul C).pow 3).mul_const (2 * L (4 * m))
  have hfour : ∀ᶠ p in l, dist (f p) (g p) ^ 4 ≤ F p := by
    filter_upwards [self_mem_nhdsWithin] with p hmem
    have hps : p.1 ∈ S := hmem.1
    have ht : |p.2| ≤ T := abs_le.mpr hmem.2
    have hSp := ((hu p.1 hps).2 p.2 hmem.2).2.1
    have hS₀ := ((hu p₀.1 hp).2 p.2 hmem.2).2.1
    have hdiff : SmoothEnergy (u p.1 p.2 - u p₀.1 p.2) := fun n => x_sub (hSp n) (hS₀ n)
    have hhigh : xNorm (4 * m) (u p.1 p.2 - u p₀.1 p.2) ≤ 2 * L (4 * m) := by
      rw [two_mul]
      exact (xNorm_sub_le_add (hSp _) (hS₀ _)).trans
        (add_le_add (hb p.1 hps p.2 ht _) (hb p₀.1 hp p.2 ht _))
    have hm : dist (f p) (g p) ≤ xNorm m (u p.1 p.2 - u p₀.1 p.2) := by
      dsimp only [f, g]
      rw [dist_eq_norm, ← coordinates_sub (hSp m) (hS₀ m)]
      exact coordinates_norm_le_xNorm (hdiff m)
    calc
      _ ≤ xNorm m (u p.1 p.2 - u p₀.1 p.2) ^ 4 := pow_le_pow_left₀ dist_nonneg hm 4
      _ ≤ normAmp (u p.1 p.2 - u p₀.1 p.2) ^ 3 * xNorm (4 * m) (u p.1 p.2 - u p₀.1 p.2) :=
        xNorm_interp_four hdiff
      _ ≤ F p := mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hweak p hps ht) 3)
        hhigh (xNorm_nonneg _ _) (pow_nonneg (mul_nonneg hC dist_nonneg) _)
  have hclose : Tendsto (fun p => dist (f p) (g p)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hfour, hF.eventually (gt_mem_nhds (pow_pos hε 4))] with p hp₄ hpF
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le (by decide : 4 ≠ 0)).mp (hp₄.trans_lt hpF)
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hupper : Tendsto (fun p => dist (f p) (g p) + dist (g p) (f p₀)) l (𝓝 0) := by
    simpa only [zero_add] using hclose.add (tendsto_iff_dist_tendsto_zero.mp hg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun p => dist_triangle (f p) (g p) (f p₀))

end QG.Scalar.Geometry
