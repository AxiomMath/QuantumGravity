import QG.Scalar.Geometry.Radial.Mesh.RadialMomentumStability
import QG.Scalar.Geometry.Dirichlet.SpatialTT

/-! The completed longitudinal coercivity estimate for smooth physical
Dirichlet potentials and its application to radial constraint differences. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (units)

open private exists_cutoff_of_memLp from QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff
open private radialLongitudinal_memLp from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumStability

private theorem physical_vectorGradient_mem (Y : Vector3)
    (hy : ∀ j (m : ℕ), ContDiff ℝ m (Y j))
    (hy₆ : ∀ j, MemLp (Y j) 6 volume)
    (hy₂ : ∀ j i, MemLp (partialD (Y j) i) 2 volume) :
    spatialTensorL2 (fun x => Matrix.of fun i j => partialD (Y j) i x)
      (fun i j => hy₂ j i) ∈ gradientSpace := by
  choose g hg _ using fun j => exists_cutoff_of_memLp 1 (Y j) (hy j) (Or.inr (hy₆ j))
    (fun l h₀ h₁ => by
      obtain ⟨i,l,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h₀)
      have ht : l.length = 0 := by simp only [List.length_cons] at h₁; omega
      rw [List.length_eq_zero_iff.mp ht]
      exact hy₂ j i)
  let G := spatialTensorL2 (fun x => Matrix.of fun i j => partialD (Y j) i x)
    (fun i j => hy₂ j i)
  have hG : Tendsto (fun n => vectorGradient (fun j => g j n)) atTop (𝓝 G) := by
    apply (PiLp.homeomorph 2 (fun _ : Axis × Axis => RealL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    rintro ⟨i,j⟩
    change Tendsto (fun n => (testD i (g j n)).toLp 2 volume) atTop
      (𝓝 ((hy₂ j i).toLp (partialD (Y j) i)))
    exact Dirichlet.tendsto_cutoffDerivative (a := [i]) (hy₂ j i)
      (hg j [i] (Or.inl (by simp)) (by simp))
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hG
    (.of_forall fun n => Submodule.le_topologicalClosure _ ⟨fun j => g j n, rfl⟩)

private theorem physical_longitudinalL2 (Y : Vector3)
    (hy₂ : ∀ j i, MemLp (partialD (Y j) i) 2 volume) :
    longitudinalL2 (spatialTensorL2 (fun x => Matrix.of fun i j => partialD (Y j) i x)
      (fun i j => hy₂ j i)) = spatialTensorL2 (radialLongitudinal Y)
        (radialLongitudinal_memLp hy₂) := by
  let G := spatialTensorL2 (fun x => Matrix.of fun i j => partialD (Y j) i x)
    (fun i j => hy₂ j i)
  have hG (i j : Axis) : ⇑(G (i,j)) =ᵐ[volume] partialD (Y j) i :=
    spatialTensorL2_ae (fun i j => hy₂ j i) i j
  apply PiLp.ext
  rintro ⟨i,j⟩
  change longitudinalL2 G (i,j) = _
  rw [longitudinalL2_apply]
  apply Lp.ext
  have ht : ⇑(∑ k : Axis, G (k,k)) =ᵐ[volume] ∑ k : Axis, partialD (Y k) k :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun k _ => hG k k)
  have h₁ := (Lp.coeFn_add (G (i,j)) (G (j,i))).trans ((hG i j).add (hG j i))
  have h₂ := (Lp.coeFn_smul (2 / 3 * kr i j) (∑ k : Axis, G (k,k))).trans
    (ht.const_smul (2 / 3 * kr i j))
  refine (Lp.coeFn_sub _ _).trans ((h₁.sub h₂).trans ?_)
  refine (Filter.EventuallyEq.of_eq ?_).trans
    (spatialTensorL2_ae (radialLongitudinal_memLp hy₂) i j).symm
  funext x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    radialLongitudinal, Matrix.of_apply]
  rw [add_comm]

private theorem spatialTensorL2_norm_sq {M : Metric3}
    (hM : ∀ i j, MemLp (fun x => M x i j) 2 volume) :
    ‖spatialTensorL2 M hM‖ ^ 2 = ∑ i, ∑ j, lpNorm (fun x => M x i j) 2 volume ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ‖(hM i j).toLp (fun x => M x i j)‖ ^ 2 = _
  rw [Lp.norm_toLp]
  rfl

/-- For a smooth Lebesgue L⁶ potential with Lebesgue L² gradient, the sum
of the nine squared gradient norms is bounded by the corresponding sum
for the trace-free longitudinal tensor. -/
theorem physical_longitudinal_gradient_sq_le (Y : Vector3)
    (hy : ∀ j (m : ℕ), ContDiff ℝ m (Y j))
    (hy₆ : ∀ j, MemLp (Y j) 6 volume)
    (hy₂ : ∀ j i, MemLp (partialD (Y j) i) 2 volume) :
    (∑ i, ∑ j, lpNorm (partialD (Y j) i) 2 volume ^ 2) ≤
      ∑ i, ∑ j, lpNorm (fun x => radialLongitudinal Y x i j) 2 volume ^ 2 := by
  have h := gradient_bound (physical_vectorGradient_mem Y hy hy₆ hy₂)
  rw [physical_longitudinalL2 Y hy₂] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hleft := spatialTensorL2_norm_sq
    (M := fun x => Matrix.of fun i j => partialD (Y j) i x) (fun i j => hy₂ j i)
  have hright := spatialTensorL2_norm_sq (radialLongitudinal_memLp hy₂)
  exact hleft ▸ hright ▸ hs

end QG.Scalar.Geometry
