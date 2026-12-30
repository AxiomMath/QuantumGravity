import QG.Scalar.Geometry.Spacetime.SmoothLocalFlow

/-! Smooth dependence for given radial trajectories from a fixed-radius slice. -/

noncomputable section
open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- A continuous family of solutions of a smooth radius equation inherits
the regularity of its initial values at the fixed radius. Including the
parameter and radius in the state gives an autonomous equation. -/
theorem contDiffAt_of_radial_ivp {u : X × ℝ → V} {f : X × ℝ × V → V}
    {z : X × ℝ} {O : Set (X × ℝ × V)} {n : ℕ}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hz : (z.1, z.2, u z) ∈ O)
    (hu : ContinuousAt u z) (hSlice : ContDiffAt ℝ n (fun p => u (p, z.2)) z.1)
    (hEq : ∀ᶠ p in 𝓝 z, HasDerivAt (fun r => u (p.1, r)) (f (p.1, p.2, u p)) p.2) :
    ContDiffAt ℝ n u z := by
  let state (p : X × ℝ) : X × ℝ × V := (p.1, p.2, u p)
  let field (b : X × ℝ × V) : X × ℝ × V := (0, 1, f b)
  have hField : ContDiffOn ℝ ∞ field O := contDiffOn_const.prodMk (contDiffOn_const.prodMk hf)
  have hState : ContinuousAt state z := continuousAt_fst.prodMk (continuousAt_snd.prodMk hu)
  obtain ⟨K, U, hU, hLip⟩ := ((hField.contDiffAt (hO.mem_nhds hz)).of_le (by simp :
    (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, Φ, hΦ, hInit, hFlow⟩ := exists_smooth_local_flow hO hField hz
  let start (p : X × ℝ) : (X × ℝ × V) × ℝ := (state (p.1, z.2), p.2 - z.2)
  let compare (p : X × ℝ) := Φ (start p)
  have hStart : ContDiffAt ℝ n start z :=
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk (hSlice.comp z contDiffAt_fst))).prodMk
      (contDiffAt_snd.sub contDiffAt_const)
  have hStartZ : start z ∈ ball (state z) ρ ×ˢ Ioo (-ρ) ρ :=
    ⟨mem_ball_self hρ, by simpa [start] using And.intro (neg_lt_zero.mpr hρ) hρ⟩
  have hCompare : ContDiffAt ℝ n compare z :=
    ((hΦ.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hStartZ)).of_le (by simp)).comp z hStart
  have hAt : compare z = state z := by
    simp only [compare, start, sub_self]
    exact hInit (state z) (mem_ball_self hρ)
  have hStay : ∀ᶠ p in 𝓝 z, state p ∈ U ∧ compare p ∈ U :=
    (hState.tendsto.eventually hU).and (hCompare.continuousAt.tendsto.eventually (hAt.symm ▸ hU))
  have hStartNear : ∀ᶠ p in 𝓝 z, start p ∈ ball (state z) ρ ×ˢ Ioo (-ρ) ρ :=
    hStart.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hStartZ)
  obtain ⟨ε, hε, hNear⟩ := eventually_nhds_iff_ball.mp ((hEq.and hStay).and hStartNear)
  have rect (p : X × ℝ) (hp : p ∈ ball z ε) {r : ℝ}
      (hr : r ∈ Ioo (z.2 - ε) (z.2 + ε)) : (p.1, r) ∈ ball z ε := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
    exact ⟨hp.1, show r ∈ ball z.2 ε from (Real.ball_eq_Ioo z.2 ε).symm ▸ hr⟩
  have hEqNear : state =ᶠ[𝓝 z] compare := by
    filter_upwards [ball_mem_nhds z hε] with p hp
    have hP : p.2 ∈ Ioo (z.2 - ε) (z.2 + ε) := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
      exact Real.ball_eq_Ioo z.2 ε ▸ hp.2
    have hZ : z.2 ∈ Ioo (z.2 - ε) (z.2 + ε) := by
      exact Real.ball_eq_Ioo z.2 ε ▸ mem_ball_self hε
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ => field) (s := fun _ => U)
      (f := fun r => state (p.1, r)) (g := fun r => compare (p.1, r))
      (fun _ _ => hLip) hZ ?_ ?_ ?_ hP
    · intro r hr
      obtain ⟨⟨hDer, hIn, _⟩, _⟩ := hNear (p.1, r) (rect p hp hr)
      exact ⟨(hasDerivAt_const r p.1).prodMk ((hasDerivAt_id r).prodMk hDer), hIn⟩
    · intro r hr
      obtain ⟨⟨_, _, hIn⟩, hStartR⟩ := hNear (p.1, r) (rect p hp hr)
      have hd := (hFlow _ hStartR.1 _ hStartR.2).2
      refine ⟨?_, hIn⟩
      simpa only [compare, start, id, one_smul, Function.comp_def] using
        hd.scomp r ((hasDerivAt_id r).sub_const z.2)
    · exact (hInit _ (hNear _ (rect p hp hZ)).2.1).symm.trans (by simp [compare, start])
  exact hCompare.snd.snd.congr_of_eventuallyEq (hEqNear.mono fun _ h => congrArg (fun b => b.2.2) h)

end QG.Scalar.Geometry
