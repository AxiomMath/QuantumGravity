import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalActiveFrame
import QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection

/-! Closed source spans of the physically cut finite test lists in an
original upper cell. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock

open private fittedRegion_measurable fittedRegion_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (R : Fit d V)

/-- The original fitted target restricted by the source mass, high
energy, cell, and occupation decisions. -/
def fittedSourceRegion (massFloor high : ℝ) (j n : ℕ) : Set (Shell n) :=
  {k | k ∈ fittedRegion d V R.region n ∧
    freeTotal c.hbar k ∈ massEvent (c := c) massFloor ∧
    high ≤ energy c k ∧ energy c k ∈ M.cell j ∧
    (n : ℝ) ∈ Icc 4 ((1 + M.edge (j+1)) ^ 12)}

private theorem fittedSourceRegion_measurable (massFloor high : ℝ) (j n : ℕ) :
    MeasurableSet (fittedSourceRegion R massFloor high j n) :=
  (fittedRegion_measurable d V R.region n).inter
    (((Boson.ShellObservable.charge c.hbar).measurable n (massEvent_measurable (c := c) massFloor)).inter
      ((measurableSet_le measurable_const (CellRegion.energy_measurable c n)).inter
        (((CellRegion.energy_measurable c n) measurableSet_Ico).inter (MeasurableSet.const _))))

private theorem fittedSourceRegion_perm (massFloor high : ℝ) (j n : ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ fittedSourceRegion R massFloor high j n ↔
      k ∈ fittedSourceRegion R massFloor high j n := by
  have h := (Boson.ShellObservable.charge c.hbar).perm n σ k
  change freeTotal c.hbar (k ∘ σ) = freeTotal c.hbar k at h
  have he : energy c (k ∘ σ) = energy c k := by rw [energy, h]; rfl
  simp only [fittedSourceRegion, mem_ofPred_eq, fittedRegion_perm d V R.region, h, he]

/-- The exact physical source cut in a single free upper cell. -/
def fittedSourceCut (massFloor high : ℝ) (j : ℕ) : Op x.H :=
  CellRegion.shellSetProjection x (fittedSourceRegion R massFloor high j)
    (fittedSourceRegion_measurable R massFloor high j) (fittedSourceRegion_perm R massFloor high j)

theorem fittedSourceCut_projection (massFloor high : ℝ) (j : ℕ) :
    IsProjection (fittedSourceCut R massFloor high j) :=
  CellRegion.shellSetProjection_projection x _ _ _

theorem fittedSourceCut_wave (massFloor high : ℝ) (j n : ℕ) (v : x.H.E) :
    x.F.wave n (fittedSourceCut R massFloor high j v) =ᵐ[volume]
      fun k => if k ∈ fittedSourceRegion R massFloor high j n then x.F.wave n v k else 0 :=
  CellRegion.shellSetProjection_wave x _ _ _ n v

private theorem upperFit_wave (n : ℕ) (v : x.H.E) :
    x.F.wave n (R.X v) =ᵐ[volume]
      fun k => if k ∈ fittedRegion d V R.region n then x.F.wave n v k else 0 := by
  filter_upwards [R.union n v, R.region.wave n v] with k hX hA
  rw [hX, hA]
  by_cases hr : freeReserve c V.blocks k <;> simp [fittedRegion, hr]

private theorem upperCell_wave (j n : ℕ) (v : x.H.E) :
    x.F.wave n (cellProjection x M j v) =ᵐ[volume]
      fun k => if energy c k ∈ M.cell j then x.F.wave n v k else 0 := by
  change x.F.wave n (x.F.energy.P (cellEvent c M j) v) =ᵐ[volume] _
  rw [x.F.totalEnergy _ (cellEvent_measurable c M j)]
  exact x.F.particles _ (measurable_fst (cellEvent_measurable c M j)) n v

private theorem upperGate_wave (high : ℝ) (n : ℕ) (v : x.H.E) :
    x.F.wave n (upperCut x high v) =ᵐ[volume]
      fun k => if high ≤ energy c k then x.F.wave n v k else 0 := by
  change x.F.wave n (x.F.energy.P (highEvent (c := c) high) v) =ᵐ[volume] _
  rw [x.F.totalEnergy _ (highEvent_measurable (c := c) high)]
  exact x.F.particles _ (measurable_fst (highEvent_measurable (c := c) high)) n v

private theorem massGate_wave (massFloor : ℝ) (n : ℕ) (v : x.H.E) :
    x.F.wave n (massCut x massFloor v) =ᵐ[volume]
      fun k => if freeTotal c.hbar k ∈ massEvent (c := c) massFloor then x.F.wave n v k else 0 :=
  x.F.particles _ (massEvent_measurable (c := c) massFloor) n v

private theorem mask_mul_sourceCut (massFloor high : ℝ) (j : ℕ) (T : Op x.H)
    (S : ∀ n, Set (Shell n))
    (hT : ∀ n v, x.F.wave n (T v) =ᵐ[volume] fun k => if k ∈ S n then x.F.wave n v k else 0)
    (hS : ∀ n, fittedSourceRegion R massFloor high j n ⊆ S n) :
    T * fittedSourceCut R massFloor high j = fittedSourceCut R massFloor high j := by
  apply ContinuousLinearMap.ext
  intro v
  let K := fittedSourceCut R massFloor high j
  change T (K v) = K v
  apply wave_extensionality x.F
  intro n
  filter_upwards [hT n (K v), fittedSourceCut_wave R massFloor high j n v] with k h₁ h₂
  change x.F.wave n (K v) k = _ at h₂
  rw [h₁]
  by_cases hk : k ∈ S n
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk, h₂, ite_eq_right (fun h => hk (hS n h))]

/-- Every vector in the exact original source mask is fixed by the
installed fitted target and by the four source support decisions. -/
theorem fittedSourceCut_fixed (massFloor high : ℝ) (j : ℕ) :
    let K := fittedSourceCut R massFloor high j
    R.X * K = K ∧ massCut x massFloor * K = K ∧ upperCut x high * K = K ∧
      cellProjection x M j * K = K ∧ countCut x M j * K = K := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mask_mul_sourceCut R massFloor high j R.X _ (upperFit_wave R) fun _ _ h => h.1
  · exact mask_mul_sourceCut R massFloor high j (massCut x massFloor) _
      (massGate_wave massFloor) fun _ _ h => h.2.1
  · exact mask_mul_sourceCut R massFloor high j (upperCut x high) _
      (upperGate_wave high) fun _ _ h => h.2.2.1
  · exact mask_mul_sourceCut R massFloor high j (cellProjection x M j) _
      (upperCell_wave j) fun _ _ h => h.2.2.2.1
  · exact mask_mul_sourceCut R massFloor high j (countCut x M j) _
      (fun n v => x.F.count _ measurableSet_Icc n v) fun _ _ h => h.2.2.2.2

private theorem fittedSourceCut_commutes_spatial (massFloor high : ℝ) (j : ℕ) (B : Set Space3)
    (hB : MeasurableSet B) :
    Commute (fittedSourceCut R massFloor high j) (x.F.charge.P (Prod.snd ⁻¹' B)) :=
  CellRegion.shellSetProjection_charge x _ _ _ (measurable_snd hB)

/-- Close the span of the finite, cut physical test list under all
measurable spatial windows. -/
def fittedSourceCellSpace (massFloor high : ℝ) (j : ℕ) {l : ℕ}
    (v : Fin l → x.H.E) : Submodule ℂ x.H.E :=
  (Submodule.span ℂ {w | ∃ a : Fin l, ∃ B : Set Space3, MeasurableSet B ∧
    w = x.F.charge.P (Prod.snd ⁻¹' B) (fittedSourceCut R massFloor high j (v a))}).topologicalClosure

private instance fittedSourceCellSpace_closed (massFloor high : ℝ) (j : ℕ) {l : ℕ}
    (v : Fin l → x.H.E) : IsClosed (fittedSourceCellSpace R massFloor high j v : Set x.H.E) :=
  Submodule.isClosed_topologicalClosure _

/-- The orthogonal source projection generated by the physical tests. -/
def fittedSourceCellProjection (massFloor high : ℝ) (j : ℕ) {l : ℕ}
    (v : Fin l → x.H.E) : Op x.H :=
  (fittedSourceCellSpace R massFloor high j v).starProjection

theorem fittedSourceCellProjection_isProjection (massFloor high : ℝ) (j : ℕ) {l : ℕ}
    (v : Fin l → x.H.E) : IsProjection (fittedSourceCellProjection R massFloor high j v) := by
  have h := isStarProjection_starProjection (U := fittedSourceCellSpace R massFloor high j v)
  exact ⟨h.2, h.1⟩

private theorem fittedSourceCellSpace_le_fixed (massFloor high : ℝ) (j : ℕ) {l : ℕ}
    (v : Fin l → x.H.E) :
    fittedSourceCellSpace R massFloor high j v ≤ (fittedSourceCut R massFloor high j - 1).ker := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, B, hB, rfl⟩
    let K := fittedSourceCut R massFloor high j
    let C := x.F.charge.P (Prod.snd ⁻¹' B)
    change K (C (K (v a))) - C (K (v a)) = 0
    rw [show K (C (K (v a))) = C (K (K (v a))) from
      DFunLike.congr_fun (fittedSourceCut_commutes_spatial R massFloor high j B hB).eq _,
      show K (K (v a)) = K (v a) from DFunLike.congr_fun
        (fittedSourceCut_projection R massFloor high j).2 (v a), sub_self]
  · exact ContinuousLinearMap.isClosed_ker _

theorem fittedSourceCellProjection_cut (massFloor high : ℝ) (j : ℕ) {l : ℕ} (v : Fin l → x.H.E) :
    fittedSourceCut R massFloor high j * fittedSourceCellProjection R massFloor high j v =
      fittedSourceCellProjection R massFloor high j v := by
  apply ContinuousLinearMap.ext
  intro u
  have hu := fittedSourceCellSpace_le_fixed R massFloor high j v
    ((fittedSourceCellSpace R massFloor high j v).starProjection_apply_mem u)
  change fittedSourceCut R massFloor high j (fittedSourceCellProjection R massFloor high j v u) -
    fittedSourceCellProjection R massFloor high j v u = 0 at hu
  exact sub_eq_zero.mp hu

/-- Exact two-sided subprojection of the installed fitted target, with
the physical mass, high, free cell and count laws for this packet. -/
theorem fittedSourceCellProjection_fixed (massFloor high : ℝ) (j : ℕ) {l : ℕ} (v : Fin l → x.H.E) :
    let Q := fittedSourceCellProjection R massFloor high j v
    R.X * Q = Q ∧ Q * R.X = Q ∧ massCut x massFloor * Q = Q ∧ upperCut x high * Q = Q ∧
      cellProjection x M j * Q = Q ∧ countCut x M j * Q = Q := by
  let Q := fittedSourceCellProjection R massFloor high j v
  let K := fittedSourceCut R massFloor high j
  have hK : K * Q = Q := fittedSourceCellProjection_cut R massFloor high j v
  have h (T : Op x.H) (hT : T * K = K) : T * Q = Q := by
    rw [← hK, ← mul_assoc, hT, hK]
  obtain ⟨hX, hm, hh, hc, hn⟩ := fittedSourceCut_fixed R massFloor high j
  have hXQ := h R.X hX
  have hQX := congrArg star hXQ
  rw [star_mul, R.projection.1.star_eq,
    (fittedSourceCellProjection_isProjection R massFloor high j v).1.star_eq] at hQX
  exact ⟨hXQ, hQX, h _ hm, h _ hh, h _ hc, h _ hn⟩

theorem fittedSourceCellSpace_window (massFloor high : ℝ) (j : ℕ) {l : ℕ}
    (v : Fin l → x.H.E) (a : Fin l) (B : Set Space3) (hB : MeasurableSet B) :
    x.F.charge.P (Prod.snd ⁻¹' B) (fittedSourceCut R massFloor high j (v a)) ∈
      fittedSourceCellSpace R massFloor high j v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, B, hB, rfl⟩)

private theorem fittedSourceCellSpace_spatial_invariant (massFloor high : ℝ) (j : ℕ) {l : ℕ}
    (v : Fin l → x.H.E) (B : Set Space3) (hB : MeasurableSet B) :
    ∀ u ∈ fittedSourceCellSpace R massFloor high j v,
      x.F.charge.P (Prod.snd ⁻¹' B) u ∈ fittedSourceCellSpace R massFloor high j v := by
  let F := fittedSourceCellSpace R massFloor high j v
  let C := x.F.charge.P (Prod.snd ⁻¹' B)
  let K := fittedSourceCut R massFloor high j
  have h : F ≤ F.comap C.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, D, hD, rfl⟩
      change C (x.F.charge.P (Prod.snd ⁻¹' D) (K (v a))) ∈ F
      have hBD : C * x.F.charge.P (Prod.snd ⁻¹' D) = x.F.charge.P (Prod.snd ⁻¹' (B ∩ D)) :=
        (x.F.charge.inter _ _ (measurable_snd hB) (measurable_snd hD)).symm
      rw [show C (x.F.charge.P (Prod.snd ⁻¹' D) (K (v a))) =
        x.F.charge.P (Prod.snd ⁻¹' (B ∩ D)) (K (v a)) from DFunLike.congr_fun hBD _]
      exact fittedSourceCellSpace_window R massFloor high j v a _ (hB.inter hD)
    · exact (fittedSourceCellSpace_closed R massFloor high j v).preimage C.continuous
  exact fun u hu => h hu

/-- Each spatial window reduces the closed span of the physically
localized test list. -/
theorem fittedSourceCellProjection_commutes_spatial (massFloor high : ℝ) (j : ℕ) {l : ℕ}
    (v : Fin l → x.H.E) (B : Set Space3) (hB : MeasurableSet B) :
    Commute (fittedSourceCellProjection R massFloor high j v) (x.F.charge.P (Prod.snd ⁻¹' B)) := by
  let U := fittedSourceCellSpace R massFloor high j v
  let Q := fittedSourceCellProjection R massFloor high j v
  let C := x.F.charge.P (Prod.snd ⁻¹' B)
  have hfix : Q * (C * Q) = C * Q := by
    apply ContinuousLinearMap.ext
    intro w
    exact U.starProjection_eq_self_iff.mpr
      (fittedSourceCellSpace_spatial_invariant R massFloor high j v B hB _
        (U.starProjection_apply_mem w))
  have hflip := congrArg star hfix
  rw [star_mul, star_mul, (x.F.charge.symm _ (measurable_snd hB)).star_eq,
    (fittedSourceCellProjection_isProjection R massFloor high j v).1.star_eq] at hflip
  change Q * C = C * Q
  rw [← hflip, mul_assoc, hfix]

/-- Finite tests approximate the original fully masked cut uniformly on
each supplied compact list. Spatial saturation keeps every net vector. -/
theorem exists_fittedSourceCellProjection_approx (massFloor high : ℝ) (j : ℕ)
    (L : Set x.H.E) (hL : IsCompact L) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ∃ v : Fin l → x.H.E, (∀ a, v a ∈ L) ∧
      ∀ u ∈ L, ‖fittedSourceCut R massFloor high j u -
        fittedSourceCellProjection R massFloor high j v u‖ < ε := by
  obtain ⟨net, hnetL, hnet, hcov⟩ := hL.finite_cover_balls hε
  let : Fintype net := hnet.fintype
  let e : Fin (Fintype.card net) ≃ net := (Fintype.equivFin net).symm
  let v (a : Fin (Fintype.card net)) : x.H.E := (e a).val
  refine ⟨_, v, fun a => hnetL (e a).property, ?_⟩
  intro u hu
  obtain ⟨w, hw, hd⟩ := mem_iUnion₂.mp (hcov hu)
  let a := e.symm ⟨w, hw⟩
  let K := fittedSourceCut R massFloor high j
  let S := fittedSourceCellSpace R massFloor high j v
  let Q := fittedSourceCellProjection R massFloor high j v
  have hKa : K (v a) ∈ S := by
    have h := fittedSourceCellSpace_window R massFloor high j v a univ MeasurableSet.univ
    simpa only [preimage_univ, x.F.charge.unit, one_apply_eq_self] using h
  have hQK : Q * K = Q := by
    have h := congrArg star (fittedSourceCellProjection_cut R massFloor high j v)
    rw [star_mul, (fittedSourceCut_projection R massFloor high j).1.star_eq,
      (fittedSourceCellProjection_isProjection R massFloor high j v).1.star_eq] at h
    exact h
  have hdist : ‖u - v a‖ < ε := by
    rw [← dist_eq_norm, show v a = w from congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)]
    exact Metric.mem_ball.mp hd
  change ‖K u - Q u‖ < ε
  rw [← show Q (K u) = Q u from DFunLike.congr_fun hQK u, ← dist_eq_norm]
  change dist (K u) (S.starProjection (K u)) < ε
  rw [S.dist_starProjection_eq_infDist]
  refine (Metric.infDist_le_dist_of_mem hKa).trans_lt ?_
  have hKn : ‖K‖ ≤ 1 := by
    have h := fittedSourceCut_projection R massFloor high j
    exact IsStarProjection.norm_le _ ⟨h.2, h.1⟩
  rw [dist_eq_norm, ← map_sub]
  calc
    ‖K (u - v a)‖ ≤ ‖K‖ * ‖u - v a‖ := K.le_opNorm _
    _ ≤ 1 * ‖u - v a‖ := mul_le_mul_of_nonneg_right hKn (norm_nonneg _)
    _ < ε := by rwa [one_mul]

end QG.Scalar.Scattering.AnnularFrame
