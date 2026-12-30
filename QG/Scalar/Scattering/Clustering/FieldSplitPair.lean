import QG.Scalar.Scattering.Clustering.FieldSplitSector

/-! The sector limits give Fock weak convergence and independently late
two-end convergence on the finite occupation support of a split output. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {u v : ℝ → x.H.E}

private theorem split_inner_sum (z w : x.H.E) {N : ℕ}
    (hN : ∀ n, N < n → x.F.wave n w =ᵐ[volume] 0) :
    ⟪z, w⟫_ℂ = ∑ n ∈ Finset.range (N + 1), sectorInner (x.F.wave n z) (x.F.wave n w) := by
  rw [← (x.F.inner z w).tsum_eq, tsum_eq_sum (s := Finset.range (N + 1))]
  intro n hn
  have hn' : N < n := by
    simp only [Finset.mem_range] at hn
    omega
  rw [Boson.sectorInner_congr EventuallyEq.rfl (hN n hn')]
  simp [sectorInner]

/-- The split output converges weakly against every Fock vector at either
signed end. -/
theorem SplitOutput.weak (hu : SplitOutput x u) (out : Bool) (z : x.H.E) :
    Tendsto (fun t => ⟪z, u t⟫_ℂ) (times out) (𝓝 0) := by
  obtain ⟨N, hN, hf⟩ := hu
  choose f hcoeff hrep using hf
  have hsum : Tendsto
      (fun t => ∑ n ∈ Finset.range (N + 1), sectorInner (x.F.wave n z) (splitSector c t (f n)))
      (times out) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (N + 1)) (fun n _ =>
        splitSector_weak c (hcoeff n) out (x.F.valid n z).1)
  refine hsum.congr fun t => ?_
  rw [split_inner_sum z (u t) (fun n hn => hN n hn t)]
  exact Finset.sum_congr rfl fun n _ =>
    (Boson.sectorInner_congr EventuallyEq.rfl (hrep n t)).symm

/-- Opposite split outputs have a vanishing inner product as their incoming
and outgoing dates diverge independently. -/
theorem SplitOutput.pair (hu : SplitOutput x u) (hv : SplitOutput x v) :
    Tendsto (fun t : ℝ × ℝ => ⟪v t.2, u t.1⟫_ℂ) (atBot ×ˢ atTop) (𝓝 0) := by
  obtain ⟨N, hN, hf⟩ := hu
  obtain ⟨_, _, hg⟩ := hv
  choose f hfcoeff hfrep using hf
  choose g hgcoeff hgrep using hg
  have hsum : Tendsto (fun t : ℝ × ℝ => ∑ n ∈ Finset.range (N + 1),
      sectorInner (splitSector c t.2 (g n)) (splitSector c t.1 (f n)))
      (atBot ×ˢ atTop) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (N + 1)) (fun n _ =>
        splitSector_pair c (hfcoeff n) (hgcoeff n))
  refine hsum.congr fun t => ?_
  rw [split_inner_sum (v t.2) (u t.1) (fun n hn => hN n hn t.1)]
  exact Finset.sum_congr rfl fun n _ =>
    (Boson.sectorInner_congr (hgrep n t.2) (hfrep n t.1)).symm

end QG.Scalar.Scattering
