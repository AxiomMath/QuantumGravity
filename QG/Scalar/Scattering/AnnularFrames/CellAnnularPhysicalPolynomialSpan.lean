import QG.Scalar.Scattering.AnnularFrames.CellAnnularShellPolynomials
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedCutSymmetry

/-! Finite polynomial spans on the original physical Hilbert carrier. -/

noncomputable section

open Set MeasureTheory Filter MvPolynomial
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Recognition
open private ShellIndex ShellPolynomial ShellL2 from QG.Scalar.Scattering.AnnularFrames.CellAnnularShellPolynomials

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {c : Constants} (x : Realized c)

private def physicalSectors : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private def physicalShellCoordinate (n : ℕ) (s : Spins n) : x.H.E →L[ℂ] ShellL2 n :=
  ((physicalSectors x).coordinate ⟨n,s⟩).mkContinuous 1 (fun v => by
    have h := (physicalSectors x).coordinate_sum v
    have hs := h.summable.le_tsum ⟨n,s⟩ fun i _ => sq_nonneg ‖(physicalSectors x).coordinate i v‖
    rw [h.tsum_eq] at hs
    simpa only [one_mul, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs)

private theorem physicalShellCoordinate_ae (n : ℕ) (s : Spins n) (v : x.H.E) :
    physicalShellCoordinate x n s v =ᵐ[volume] fun k => x.F.wave n v k s :=
  (physicalSectors x).coordinate_ae ⟨n,s⟩ v

/-- The adjoint of the original physical shell coordinate, applied to the
scalar polynomial in one labelled spin component. -/
def physicalPolynomialSeed (n r : ℕ) (s : Spins n) : ShellPolynomial n →ₗ[ℂ] x.H.E :=
  (physicalShellCoordinate x n s).adjoint.toLinearMap.comp (shellPolynomialLp n r)

private theorem physicalPolynomialSeed_inner (n r : ℕ) (s : Spins n)
    (p : ShellPolynomial n) (v : x.H.E) :
    ⟪physicalPolynomialSeed x n r s p, v⟫_ℂ =
      ⟪shellPolynomialLp n r p, physicalShellCoordinate x n s v⟫_ℂ :=
  (physicalShellCoordinate x n s).adjoint_inner_left v _

private def occupationPolynomialSpan (n r D : ℕ) : Submodule ℂ x.H.E :=
  ⨆ s : Spins n, (restrictTotalDegree (ShellIndex n) ℂ D).map (physicalPolynomialSeed x n r s)

private instance (n r D : ℕ) : FiniteDimensional ℂ (occupationPolynomialSpan x n r D) := by
  unfold occupationPolynomialSpan
  infer_instance

/-- Take the finite sum over occupation, ball radius, spin and polynomial
degree bounded by one index. -/
def physicalPolynomialSpan (D : ℕ) : Submodule ℂ x.H.E :=
  ⨆ n : Fin (D+1), ⨆ r : Fin (D+1), occupationPolynomialSpan x n r D

theorem physicalPolynomialSpan_finite (D : ℕ) : FiniteDimensional ℂ (physicalPolynomialSpan x D) := by
  unfold physicalPolynomialSpan
  infer_instance

private theorem occupationPolynomialSpan_mono (n r : ℕ) {D E : ℕ} (h : D ≤ E) :
    occupationPolynomialSpan x n r D ≤ occupationPolynomialSpan x n r E := by
  apply iSup_mono
  intro s
  apply Submodule.map_mono
  intro p hp
  exact (mem_restrictTotalDegree (ShellIndex n) E p).mpr
    (((mem_restrictTotalDegree (ShellIndex n) D p).mp hp).trans h)

theorem physicalPolynomialSpan_mono : Monotone (physicalPolynomialSpan x) := by
  intro D E h
  apply iSup_le
  intro n
  apply iSup_le
  intro r
  let n' : Fin (E+1) := ⟨n, n.isLt.trans_le (Nat.succ_le_succ h)⟩
  let r' : Fin (E+1) := ⟨r, r.isLt.trans_le (Nat.succ_le_succ h)⟩
  exact (occupationPolynomialSpan_mono x n r h).trans
    ((le_iSup (fun v : Fin (E+1) => occupationPolynomialSpan x n' v E) r').trans
      (le_iSup (fun m : Fin (E+1) => ⨆ v : Fin (E+1), occupationPolynomialSpan x m v E) n'))

private theorem physicalPolynomialSeed_mem (n r D : ℕ)
    (hn : n ≤ D) (hr : r ≤ D) (s : Spins n) (p : ShellPolynomial n) (hp : p.totalDegree ≤ D) :
    physicalPolynomialSeed x n r s p ∈ physicalPolynomialSpan x D := by
  let n' : Fin (D+1) := ⟨n, Nat.lt_succ_of_le hn⟩
  let r' : Fin (D+1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have h : physicalPolynomialSeed x n r s p ∈ occupationPolynomialSpan x n r D :=
    (le_iSup (fun a : Spins n => (restrictTotalDegree (ShellIndex n) ℂ D).map
      (physicalPolynomialSeed x n r a)) s) ⟨p, (mem_restrictTotalDegree (ShellIndex n) D p).mpr hp, rfl⟩
  exact (le_iSup (fun m : Fin (D+1) => ⨆ z : Fin (D+1), occupationPolynomialSpan x m z D) n')
    ((le_iSup (fun z : Fin (D+1) => occupationPolynomialSpan x n' z D) r') h)

/-- The polynomial spaces exhaust a dense subspace of the original
physical Hilbert carrier in its Hilbert norm. -/
theorem physicalPolynomialSpan_dense : Dense (⋃ D, (physicalPolynomialSpan x D : Set x.H.E)) := by
  let S := ⨆ D, physicalPolynomialSpan x D
  have hperp : Sᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    change v = 0
    have hcoord (n : ℕ) (s : Spins n) : physicalShellCoordinate x n s v = 0 := by
      apply eq_zero_of_shellPolynomialLp_orthogonal n
      intro r p
      rw [← physicalPolynomialSeed_inner]
      let D := max (max n r) p.totalDegree
      have hm := physicalPolynomialSeed_mem x n r D
        ((le_max_left n r).trans (le_max_left _ _))
        ((le_max_right n r).trans (le_max_left _ _)) s p (le_max_right _ _)
      exact (Submodule.mem_orthogonal S v).mp hv _ ((le_iSup (physicalPolynomialSpan x) D) hm)
    apply wave_extensionality x.F
    intro n
    have hs (s : Spins n) : ∀ᵐ k ∂volume, x.F.wave n v k s = 0 := by
      have h := physicalShellCoordinate_ae x n s v
      rw [hcoord n s] at h
      filter_upwards [h, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Shell n)))]
        with k h₁ h₂
      exact h₁.symm.trans h₂
    have hzero : x.F.wave n 0 =ᵐ[volume] 0 := by
      change (physicalSectors x).wave n 0 =ᵐ[volume] 0
      simpa only [zero_smul] using (physicalSectors x).wave_smul n (0 : ℂ) (0 : x.H.E)
    filter_upwards [ae_all_iff.mpr hs, hzero] with k hk h₀
    funext s
    rw [hk s, h₀]
    rfl
  have hclosure : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hperp, Submodule.bot_orthogonal_eq_top]
  rw [← Submodule.coe_iSup_of_directed _ (physicalPolynomialSpan_mono x).directed_le]
  exact dense_iff_closure_eq.mpr (congrArg (fun T : Submodule ℂ x.H.E => (T : Set x.H.E)) hclosure)

/-- A single finite polynomial space approximates a prescribed compact
list to a common error in the original Hilbert norm. -/
theorem exists_physicalPolynomialSpan_approx (L : Set x.H.E) (hL : IsCompact L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D, ∀ u ∈ L, ∃ w ∈ physicalPolynomialSpan x D, ‖u - w‖ < ε := by
  let W (D : ℕ) := ⋃ w ∈ physicalPolynomialSpan x D, Metric.ball w ε
  have hWo (D : ℕ) : IsOpen (W D) := isOpen_iUnion fun w => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hcov : L ⊆ ⋃ D, W D := by
    intro u _
    obtain ⟨w, hd, hw⟩ := Metric.dense_iff.mp (physicalPolynomialSpan_dense x) u ε hε
    obtain ⟨D, hD⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨D, mem_iUnion₂.mpr ⟨w, hD, by simpa [Metric.mem_ball, dist_comm] using hd⟩⟩
  obtain ⟨J, hJ⟩ := hL.elim_finite_subcover W hWo hcov
  refine ⟨J.sup id, fun u hu => ?_⟩
  obtain ⟨D, hD, hw⟩ := mem_iUnion₂.mp (hJ hu)
  obtain ⟨w, hmem, hdist⟩ := mem_iUnion₂.mp hw
  exact ⟨w, physicalPolynomialSpan_mono x (Finset.le_sup hD) hmem, by rwa [Metric.mem_ball, dist_eq_norm] at hdist⟩

end QG.Scalar.Scattering.AnnularFrame
