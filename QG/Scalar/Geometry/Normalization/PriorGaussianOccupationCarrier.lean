import QG.Scalar.Geometry.Normalization.PriorGaussianProduct
import QG.Boson.Diagonal

/-! The carrier is preserved by every exact occupation projection. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel Boson

variable {H : Hilbert} {ħ : ℝ}

private theorem number_projection_coherent_mem_carrier (F : Fock H ħ)
    (C : Submodule ℂ RealFrameAmbient) (n : ℕ) {f : Amp}
    (hf : Amplitude f) (hC : ampLp f ∈ C) :
    F.number.P ({(n : ℝ)} : Set ℝ) (F.expVec f) ∈ fockCarrier F C := by
  let K := fockCarrier F C
  change _ ∈ K
  rw [← Submodule.orthogonal_orthogonal K]
  intro u hu
  have hExp (z : ℂ) : F.expVec (z • f) ∈ K := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨z • f, amplitude_smul z hf, by rw [ampLp_smul z hf]; exact C.smul_mem z hC, rfl⟩
  have hzero (z : ℂ) : ⟪u,F.expVec (z • f)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hu _ (hExp z), map_zero]
  have hs (z : ℂ) : HasSum
      (fun q => sectorInner (F.wave q u) (exponentialSector f q) * z ^ q) 0 := by
    rw [← hzero z]
    apply (F.inner u (F.expVec (z • f))).congr_fun
    intro q
    rw [sectorInner_congr EventuallyEq.rfl (F.exponential _ (amplitude_smul z hf) q),
      exponential_scale, sector_smul_right, mul_comm]
  have hc (q : ℕ) : sectorInner (F.wave q u) (exponentialSector f q) = 0 :=
    power_coeff_zero hs q
  let S : Set ℝ := {(n : ℝ)}
  let v := F.number.P S (F.expVec f)
  have hm : MeasurableSet S := measurableSet_singleton _
  have hz (q : ℕ) : sectorInner (F.wave q u) (F.wave q v) = 0 := by
    have he : F.wave q v =ᵐ[volume]
        if (q : ℝ) ∈ S then exponentialSector f q else 0 := by
      filter_upwards [F.count S hm q (F.expVec f), F.exponential _ hf q] with k hk hk'
      by_cases hh : (q : ℝ) ∈ S
      · simpa only [ite_eq_left hh, hk'] using hk
      · simpa only [ite_eq_right hh, Pi.zero_apply] using hk
    rw [sectorInner_congr EventuallyEq.rfl he]
    by_cases hh : (q : ℝ) ∈ S
    · rw [ite_eq_left hh, hc q]
    · simp [ite_eq_right hh, sectorInner]
  simpa only [hz, tsum_zero] using (F.inner u v).tsum_eq.symm

/-- The physical Fock number projection onto one occupation maps the closed
finite-mode Fock carrier to the same carrier. -/
theorem number_projection_mem_carrier (F : Fock H ħ)
    (C : Submodule ℂ RealFrameAmbient) (n : ℕ) {v : H.E} (hv : v ∈ fockCarrier F C) :
    F.number.P ({(n : ℝ)} : Set ℝ) v ∈ fockCarrier F C := by
  let T := F.number.P ({(n : ℝ)} : Set ℝ)
  let K := fockCarrier F C
  have hclosed : IsClosed (K.comap T.toLinearMap : Set H.E) :=
    (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  have hg : Submodule.span ℂ {y | ∃ f : Amp, Amplitude f ∧ ampLp f ∈ C ∧ y = F.expVec f} ≤
      K.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, hC, rfl⟩
    exact number_projection_coherent_mem_carrier F C n hf hC
  exact (Submodule.topologicalClosure_minimal _ hg hclosed) hv

end QG.Scalar.Geometry.PriorGaussian
