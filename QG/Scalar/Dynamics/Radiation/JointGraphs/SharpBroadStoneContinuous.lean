import QG.Scalar.Fields.Newton.Cubic.NewtonCubicStone
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! Continuous ordinary Stone columns on the common joint energy core. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A compact family of ordinary labels has a common joint-core graph
price, and its columns act continuously on paths continuous at every order. -/
theorem broad_stone_continuous {H : Hilbert} (S : Sectors H) (c : Constants)
    {I : Set ℝ} (hI : IsCompact I) {f : ℝ → Amp}
    (hf : ∀ s ∈ I, Amplitude (f s))
    (hw : ∀ s ∈ I, ∀ m, Amplitude (weightAmp (labelWeight m) (f s)))
    (hc : ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (f s))) I) :
    let J := S.jointEnergy c.hbar 1
    ∃ R : ℝ → Module.End ℂ (movingEnergyCore J),
      (∀ s ∈ I, ∃ X : Spectrum H, Stone X (fun t => S.displacement (t • f s)) ∧
        ∀ v, Graph X.operator v.1 (R s v).1) ∧
      (∀ m, ∃ C ≥ (0:ℝ), ∀ s ∈ I, movingCoreBound (R s) m (m+1) C) ∧
      ∀ v : ℝ → movingEnergyCore J, (∀ m, ContinuousOn (fun s => movingCorePower J m (v s)) I) →
        ∀ m, ContinuousOn (fun s => movingCorePower J m (R s (v s))) I := by
  classical
  intro J
  obtain ⟨K,hK,hSelect⟩ := newton_joint_stone S c
  choose X R₀ hStone hGraph hPrice using fun s : I => hSelect (hf s s.2) (hw s s.2)
  let R (s : ℝ) : Module.End ℂ (movingEnergyCore J) := if hs : s ∈ I then R₀ ⟨s,hs⟩ else 0
  have hR (s : ℝ) (hs : s ∈ I) : R s = R₀ ⟨s,hs⟩ := dite_eq_left hs
  let W (m : ℕ) (s : ℝ) := weightAmp (labelWeight m) (f s)
  have hUniform (m : ℕ) : ∃ C ≥ (0:ℝ), ∀ s ∈ I, movingCoreBound (R s) m (m+1) C := by
    obtain ⟨M,hM⟩ := hI.exists_bound_of_continuousOn (hc (m+1))
    refine ⟨K m * max 0 M, mul_nonneg (hK m) (le_max_left _ _), ?_⟩
    intro s hs u
    rw [hR s hs]
    have hNorm : normAmp (W (m+1) s) ≤ max 0 M := by
      rw [← ampLp_norm (hw s hs (m+1))]
      exact (hM s hs).trans (le_max_right _ _)
    exact (hPrice ⟨s,hs⟩ m u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNorm (hK m)) (norm_nonneg _))
  have hDifference (m : ℕ) (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I)
      (u : movingEnergyCore J) :
      ‖movingCorePower J m (R s u - R t u)‖ ≤
        (K m * dist (ampLp (W (m+1) s)) (ampLp (W (m+1) t))) * ‖movingCorePower J (m+1) u‖ := by
    let a := f s - f t
    have ha : Amplitude a := amplitude_sub (hf s hs) (hf t ht)
    have haw (n : ℕ) : Amplitude (weightAmp (labelWeight n) a) := by
      simpa only [a, weightAmp_sub] using amplitude_sub (hw s hs n) (hw t ht n)
    obtain ⟨Y,T,hY,hT,hTPrice⟩ := hSelect ha haw
    have hStoneSum : Stone (X ⟨s,hs⟩) (fun r => S.displacement (r • (a + f t))) := by
      simpa only [a, sub_add_cancel] using hStone ⟨s,hs⟩
    have hSum := ordinary_graph_add S ha (hf t ht) hY (hStone ⟨t,ht⟩)
      hStoneSum (hT u) (hGraph ⟨t,ht⟩ u)
    have hEq : R s u - R t u = T u := by
      apply Subtype.ext
      rw [hR s hs, hR t ht, Submodule.coe_sub, graphUnique (hGraph ⟨s,hs⟩ u) hSum,
        add_sub_cancel_right]
    have hNorm : dist (ampLp (W (m+1) s)) (ampLp (W (m+1) t)) =
        normAmp (weightAmp (labelWeight (m+1)) a) := by
      change _ = normAmp (weightAmp (labelWeight (m+1)) (f s-f t))
      rw [dist_eq_norm, ← ampLp_sub (hw s hs (m+1)) (hw t ht (m+1)),
        ampLp_norm (amplitude_sub (hw s hs (m+1)) (hw t ht (m+1))), weightAmp_sub]
    rw [hEq, hNorm]
    exact hTPrice m u
  refine ⟨R, ?_, hUniform, ?_⟩
  · intro s hs
    refine ⟨X ⟨s,hs⟩, hStone ⟨s,hs⟩, ?_⟩
    rw [hR s hs]
    exact hGraph ⟨s,hs⟩
  · intro v hv m
    obtain ⟨C,hC,hBound⟩ := hUniform m
    let P := movingCorePower J m
    let P₁ := movingCorePower J (m+1)
    let out (s : ℝ) := P (R s (v s))
    change ContinuousOn out I
    apply Metric.continuousOn_iff.mpr
    intro t ht ε hε
    let A := K m * ‖P₁ (v t)‖
    have hA : 0 ≤ A := mul_nonneg (hK m) (norm_nonneg _)
    let rate (s : ℝ) :=
      C * dist (P₁ (v s)) (P₁ (v t)) + A * dist (ampLp (W (m+1) s)) (ampLp (W (m+1) t))
    have hRate : ContinuousOn rate I := by
      have hInput : ContinuousOn (fun s => dist (P₁ (v s)) (P₁ (v t))) I := by
        simpa only [dist_eq_norm, Pi.sub_apply] using
          ((hv (m+1)).sub (continuousOn_const (c := P₁ (v t)))).norm
      have hLabel : ContinuousOn
          (fun s => dist (ampLp (W (m+1) s)) (ampLp (W (m+1) t))) I := by
        simpa only [dist_eq_norm, Pi.sub_apply] using
          ((hc (m+1)).sub (continuousOn_const (c := ampLp (W (m+1) t)))).norm
      exact ((continuousOn_const (c := C)).mul hInput).add
        ((continuousOn_const (c := A)).mul hLabel)
    have hRate₀ : rate t = 0 := by simp only [rate, dist_self, mul_zero, add_zero]
    obtain ⟨δ,hδ,hSmall⟩ := Metric.continuousOn_iff.mp hRate t ht ε hε
    refine ⟨δ,hδ,?_⟩
    intro s hs hst
    have hDist : dist (out s) (out t) ≤ rate s := by
      have hSplit : out s - out t =
          P (R s (v s-v t)) + P (R s (v t) - R t (v t)) := by
        simp only [out, map_sub]
        abel
      rw [dist_eq_norm, hSplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have hColumn := hBound s hs (v s-v t)
        simpa only [map_sub, dist_eq_norm, P₁, P] using hColumn
      · have hColumn := hDifference m s hs t ht (v t)
        simpa only [A, P, P₁, mul_assoc, mul_left_comm, mul_comm] using hColumn
    have hNear := hSmall s hs hst
    rw [hRate₀, Real.dist_eq, sub_zero,
      abs_of_nonneg (add_nonneg (mul_nonneg hC dist_nonneg) (mul_nonneg hA dist_nonneg))] at hNear
    exact hDist.trans_lt hNear

end QG.Scalar.Dynamics.Radiation
