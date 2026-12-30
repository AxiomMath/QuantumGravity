import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyGroupSeries
import QG.Boson.PhaseGroup.Limit
import QG.Boson.Ordinary

/-! Strong limits of signed finite energy-cut groups for one finite colour prefix. -/

noncomputable section

open Filter NormedSpace
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private exponentialGroup exponentialAction_add exponentialAction_zero from QG.Scalar.Fields.Operators.PlateauFit

variable {H : Hilbert}

private theorem wickVertexDyadic_groupIterate_limit
    (W : ℕ → ℝ → Unitary H H)
    (hLaw : ∀ n s t (v : H.E), W n s (W n t v) = W n (s+t) v)
    (hZero : ∀ n (v : H.E), W n 0 v = v)
    (t : ℝ) (V : Unitary H H) (hV : ∀ v : H.E, Tendsto (fun n => W n t v) atTop (𝓝 (V v)))
    (k : ℕ) : ∃ U : Unitary H H, ∀ v : H.E, Tendsto (fun n => W n ((k : ℝ)*t) v) atTop (𝓝 (U v)) := by
  induction k with
  | zero =>
    refine ⟨LinearIsometryEquiv.refl ℂ H.E, fun v => tendsto_const_nhds.congr fun n => ?_⟩
    simpa using (hZero n v).symm
  | succ k ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨U.trans V, fun v => (unitary_tendsto_apply hV (hU v)).congr fun n => ?_⟩
    rw [hLaw, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Finite-transfer self-adjoint compressions with a linear norm bound
have a strongly continuous group as the strong limit of their signed
bounded exponentials. On a fixed clip the Stone derivative is the
stabilized generator action on the next clip. -/
theorem wickVertexDyadic_energyGroup (P B : ℕ → Op H)
    (hP : ∀ j (v : H.E), P j (P j v) = P j v)
    (hPLim : ∀ v : H.E, Tendsto (fun j => P j v) atTop (𝓝 v))
    (hSelf : ∀ n, IsSelfAdjoint (B n))
    (hOut : ∀ j n (u : H.E), P j u = u → P (j+1) (B n u) = B n u)
    (hExact : ∀ j n, j+1 ≤ n → ∀ (u : H.E), P j u = u → B n u = B (j+1) u)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ n, ‖B n‖ ≤ K * ((n : ℝ)+1)) :
    let W (n : ℕ) := exponentialGroup (B n) (hSelf n)
    ∃ V : ℝ → Unitary H H,
      (∀ t (u : H.E), Tendsto (fun n => W n t u) atTop (𝓝 (V t u))) ∧
      (∀ s t (u : H.E), V s (V t u) = V (s+t) u) ∧
      (∀ u : H.E, Continuous fun t => V t u) ∧
      ∀ j (u : H.E), P j u = u → HasDerivAt (fun t => V t u) (Complex.I • B (j+1) u) 0 := by
  intro W
  let x (p : ℕ × H.E) := P p.1 p.2
  have hTotal : Total x := (totalSpan x).mpr (by
    apply Dense.mono Submodule.subset_span
    intro v
    apply mem_closure_of_tendsto (hPLim v)
    exact Eventually.of_forall fun j => ⟨(j,v), rfl⟩)
  have hLaw (n : ℕ) (s t : ℝ) (v : H.E) : W n s (W n t v) = W n (s+t) v :=
    exponentialAction_add (B n) s t v
  have hZero (n : ℕ) (v : H.E) : W n 0 v = v := exponentialAction_zero (B n) v
  have hInv (n : ℕ) (t : ℝ) (v : H.E) : (W n t).symm v = W n (-t) v := by
    apply (W n t).injective
    rw [LinearIsometryEquiv.apply_symm_apply, hLaw, add_neg_cancel, hZero]
  have hSmall (t : ℝ) (ht : |t| * (2*K) < 1) :
      ∃ U : Unitary H H, ∀ v : H.E, Tendsto (fun n => W n t v) atTop (𝓝 (U v)) := by
    refine unitary_limit hTotal (fun n => W n t) ?_ ?_
    · rintro ⟨j,v⟩
      exact (wickVertexDyadic_energyGroup_local P B hSelf hOut hExact hK hBound (hP j v) ht).cauchySeq
    · rintro ⟨j,v⟩
      simpa only [hInv] using
        (wickVertexDyadic_energyGroup_local P B hSelf hOut hExact hK hBound (hP j v)
          (t := -t) (by rwa [abs_neg])).cauchySeq
  have hAll (t : ℝ) : ∃ U : Unitary H H, ∀ v : H.E, Tendsto (fun n => W n t v) atTop (𝓝 (U v)) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (|t| * (2*K))
    have hk₀ : (0 : ℝ) < k := (mul_nonneg (abs_nonneg t) (by positivity)).trans_lt hk
    have hTime : |t / k| * (2*K) < 1 := by
      rw [abs_div, abs_of_pos hk₀, div_mul_eq_mul_div, div_lt_iff₀ hk₀, one_mul]
      exact hk
    obtain ⟨U, hU⟩ := hSmall (t/k) hTime
    simpa only [mul_div_cancel₀ t hk₀.ne', mul_div_assoc, mul_comm (k : ℝ) t] using
      wickVertexDyadic_groupIterate_limit W hLaw hZero (t/k) U hU k
  choose V hV using hAll
  have hVL (s t : ℝ) (v : H.E) : V s (V t v) = V (s+t) v :=
    tendsto_nhds_unique ((unitary_tendsto_apply (hV s) (hV t v)).congr fun n => hLaw n s t v)
      (hV (s+t) v)
  have hV₀ (v : H.E) : V 0 v = v :=
    tendsto_nhds_unique (hV 0 v) (tendsto_const_nhds.congr fun n => (hZero n v).symm)
  have hDer (j : ℕ) (u : H.E) (hu : P j u = u) :
      HasDerivAt (fun t => V t u) (Complex.I • B (j+1) u) 0 :=
    wickVertexDyadic_energyGroup_deriv P B hSelf hOut hExact hK hBound hu (fun t => V t u) (hV₀ u)
      (fun t => hV t u)
  have hCont₀ (v : H.E) : ContinuousAt (fun t => V t v) 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨j, hj⟩ := ((hPLim v).eventually (Metric.ball_mem_nhds v (show 0 < ε/3 by positivity))).exists
    let u := P j v
    have hu : dist u v < ε/3 := hj
    obtain ⟨δ, hδ, hC⟩ := Metric.continuousAt_iff.mp (hDer j u (hP j v)).continuousAt (ε/3) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hv := hC hs
    rw [hV₀] at hv ⊢
    calc
      _ ≤ dist (V s v) (V s u) + (dist (V s u) u + dist u v) := dist_triangle4 .. |>.trans_eq (add_assoc ..)
      _ < ε := by rw [(V s).isometry.dist_eq, dist_comm v u]; linarith
  refine ⟨V, hV, hVL, fun v => continuous_iff_continuousAt.mpr fun t => ?_, hDer⟩
  have hTime : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 t)).sub_const t
  have hLocal : Tendsto (fun s : ℝ => V (s-t) v) (𝓝 t) (𝓝 (V 0 v)) := (hCont₀ v).tendsto.comp hTime
  have hShift : Tendsto (fun s : ℝ => V s v) (𝓝 t) (𝓝 (V t (V 0 v))) :=
    (((V t).continuous.tendsto (V 0 v)).comp hLocal).congr fun s => by
      change V t (V (s-t) v) = V s v
      rw [hVL, show t + (s-t) = s by ring]
  simpa only [ContinuousAt, hV₀] using hShift

end QG.Scalar.Fields
