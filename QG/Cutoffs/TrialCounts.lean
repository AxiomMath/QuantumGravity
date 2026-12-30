import QG.Cutoffs.LevelMatching
import QG.Cutoffs.LevelGrid

/-! The permanent trials of the chosen bands also identify the
phase on the count rectangles. Their unnormalized projections
converge to unit vectors, uniformly in the admissible level. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel QG.Approximation

private theorem projectDistance {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar}
    (hs : D.simple) (v : H.E) :
    dist D.S.vacuum (groundProjection D v) ≤ dist D.S.vacuum v := by
  have hp : groundProjection D D.S.vacuum = D.S.vacuum := by
    rw [lineProjection hs,D.S.normalized,one_smul]
  calc
    _ = ‖groundProjection D (D.S.vacuum - v)‖ := by rw [map_sub,hp,dist_eq_norm]
    _ ≤ _ := by
      rw [lineProjection hs,norm_smul,vacuumNorm,mul_one,dist_eq_norm]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [vacuumNorm,one_mul])

variable {c : Constants} {P : WeightedAxes} {L : Bands} {t : Counts → Demand}
    {m : ℕ → ℕ} (b : TestedSeries c P L t m)

theorem trialCost {a : Site} (ha : InBox a ((counts a).index+1)) {l : Level}
    (hl : allowedAt b.series.threshold a l) :
    dist (b.data.regulator.law a l).dyn.S.vacuum
      (refVector (p := b.plan) (L.permanent c).ref a) ≤ (t (counts a)).ε := by
  obtain ⟨x,hx,_,h⟩ := benchmarkLevels b ha
  obtain ⟨y,z,hy,hz,hr⟩ := (h l hl).products.ground (P.basis a) [] (Nat.zero_le _)
    (by simp [Oscillator.BoundedProduct])
  change (b.data.regulator.law a l).dyn.S.vacuum = y at hy
  change x.vacuum = z at hz
  have hv : refVector (p := b.plan) (L.permanent c).ref a = x.vacuum :=
    (L.vector c a).trans hx.vacuum.symm
  erw [dist_eq_norm,hy,hv,hz]
  exact hr.norm

/-- The hypothesis on the primary tolerance concerns only the
distance to the permanent trial. The comparison between levels
of the series itself also holds for bounded primary requests. -/
theorem trialCounts {C : Continuum c.hbar} {U : Placement b.data.regulator C}
    (ht : Tendsto (fun A => (t A).ε) countTail (𝓝 0))
    (hf : FullFit b.data.regulator C U) (g s : ℕ) :
    let A := levelArray b.data.regulator g s
    let V := fun i : A.grid.Index => U (site i.setting)
    let v := fun i : A.grid.Index => refVector (p := b.plan) (L.permanent c).ref (site i.setting)
    let y := fun i => groundProjection (A.osc i).dyn (v i)
    Tendsto (fun i => V i (v i)) A.grid.tail (𝓝 C.D.S.vacuum) ∧
    Tendsto (fun i => V i (y i)) A.grid.tail (𝓝 C.D.S.vacuum) ∧
    Tendsto (fun i => ‖y i‖) A.grid.tail (𝓝 1) := by
  intro A V v y
  have hm : Tendsto (fun i : A.grid.Index => i.setting) A.grid.tail
      (Setting.removal g s b.series.threshold) := tendsto_comap_iff.mpr tendsto_comap
  obtain ⟨hs,_,hl,_⟩ := (allLevelsOfFit hf g s).simultaneous
  have hv : Tendsto (fun i => V i (A.osc i).dyn.S.vacuum) A.grid.tail (𝓝 C.D.S.vacuum) :=
    hl.grounds
  have hd : Tendsto (fun i => dist (A.osc i).dyn.S.vacuum (v i)) A.grid.tail (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (ht.comp (countsLimit.comp hm))
    filter_upwards [hm.eventually assignedEventually] with i hi
    exact trialCost b hi i.eligible
  have hp : Tendsto (fun i => V i (y i)) A.grid.tail (𝓝 C.D.S.vacuum) := by
    apply hv.congr_dist
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd
    filter_upwards [hs] with i hi
    exact ((V i).isometry.dist_eq _ _).trans_le (projectDistance hi _)
  refine ⟨hv.congr_dist (hd.congr fun i => ((V i).isometry.dist_eq _ _).symm),hp,?_⟩
  have hy := hp.norm
  rw [vacuumNorm] at hy
  exact hy.congr fun i => (V i).norm_map (y i)

end QG.Cutoffs
