import QG.Scalar.Integration.Splitting.RegisteredColourClosure
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Integration.LocalTests.RegisteredHiddenBounds
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Spectral.Core

/-! The Stone action of the raw Newton rows on the finite-count filtration. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice CountEvolution)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private occupationBelow mem_occupationBelow from QG.Scalar.Scattering.PairComparison.PairEvolution
open private numberCut_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredHiddenBounds
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem broad_count_stone {c : Constants} (x : Realized c) (F : ℕ → Op x.H)
    (hSym : ∀ n m (u v : x.H.E), finiteCount x n u → finiteCount x m v →
      ⟪F n u, v⟫_ℂ = ⟪u, F m v⟫_ℂ)
    (hStep : ∀ n (v : x.H.E), finiteCount x n v →
      finiteCount x (n+1) (F n v) ∧ ‖F n v‖ ≤ 1*((n : ℝ)+1)*‖v‖) :
    ∃ (G : Spectrum x.H) (U : ℝ → Unitary x.H x.H),
      Stone G U ∧ CountEvolution x F U ∧
        ∀ n v, finiteCount x n v → Graph G.operator v (F n v) := by
  let M (n : ℕ) : Op x.H := x.F.number.P (Iic (n : ℝ))
  have hCount (n : ℕ) (v : x.H.E) : finiteCount x n (M n v) := by
    have hIdem : M n * M n = M n := by
      simpa only [M, inter_self] using
        (x.F.number.inter (Iic (n : ℝ)) (Iic (n : ℝ))
          measurableSet_Iic measurableSet_Iic).symm
    exact DFunLike.congr_fun hIdem v
  have hMNorm (n : ℕ) (v : x.H.E) : ‖M n v‖ ≤ ‖v‖ :=
    (fromSpectral x.F.number).toEvents.contract measurableSet_Iic v
  have hCompat {n m : ℕ} (hnm : n ≤ m) {v : x.H.E} (hv : finiteCount x n v) :
      F m v = F n v := by
    have hm := finiteCount_mono hnm hv
    let z := F m v - F n v
    have hz : finiteCount x (m+1) z := by
      apply (mem_occupationBelow (m+1) _).mp
      exact (occupationBelow x (m+1)).sub_mem
        ((mem_occupationBelow (m+1) _).mpr (hStep m v hm).1)
        ((mem_occupationBelow (m+1) _).mpr
          (finiteCount_mono (Nat.succ_le_succ hnm) (hStep n v hv).1))
    have hInner : ⟪z, z⟫_ℂ = 0 := by
      change ⟪F m v - F n v, z⟫_ℂ = 0
      rw [inner_sub_left, hSym m (m+1) v z hm hz,
        hSym n (m+1) v z hv hz, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hInner)
  let K (n : ℕ) := M n * F n * M n
  have hK {n m : ℕ} {v : x.H.E} (hnm : n + 1 ≤ m) (hv : finiteCount x n v) :
      K m v = F n v := by
    change M m (F m (M m v)) = F n v
    have hInput : M m v = v := finiteCount_mono (by omega : n ≤ m) hv
    rw [hInput, hCompat (by omega : n ≤ m) hv]
    exact finiteCount_mono hnm (hStep n v hv).1
  let A : FiniteCount.Action x.H :=
    { core := occupationBelow x
      mono := fun n m h u hu =>
        (mem_occupationBelow m u).mpr (finiteCount_mono h ((mem_occupationBelow n u).mp hu))
      dense := (dense_collisionCore x).mono (by
        rintro u ⟨n, _, _, hn⟩
        exact mem_iUnion.mpr ⟨n, (mem_occupationBelow n u).mpr hn⟩)
      compression := K
      selfAdjoint := by
        intro n
        apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        intro u v
        have hM : IsSelfAdjoint (M n) := x.F.number.symm _ measurableSet_Iic
        have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hM
        change ⟪M n (F n (M n u)), v⟫_ℂ = ⟪u, M n (F n (M n v))⟫_ℂ
        calc
          _ = ⟪F n (M n u), M n v⟫_ℂ := hs _ _
          _ = ⟪M n u, F n (M n v)⟫_ℂ := hSym n n _ _ (hCount n u) (hCount n v)
          _ = _ := hs _ _
      C := 1
      C_pos := one_pos
      norm_le := by
        intro n
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro v
        change ‖M n (F n (M n v))‖ ≤ (1 * ((n : ℝ) + 1)) * ‖v‖
        exact (hMNorm n _).trans (((hStep n (M n v) (hCount n v)).2).trans
          (mul_le_mul_of_nonneg_left (hMNorm n v) (by positivity)))
      propagate := by
        intro m n v hmv hv
        have hn := (mem_occupationBelow n v).mp hv
        exact (mem_occupationBelow (n+1) _).mpr (hK hmv hn ▸ (hStep n v hn).1)
      consistent := by
        intro m n v hmv hv
        have hn := (mem_occupationBelow n v).mp hv
        exact (hK hmv hn).trans (hK le_rfl hn).symm }
  obtain ⟨G, hG⟩ := stone_exists A.unitaryGroup A.unitaryGroup_add A.unitaryGroup_continuous
  have hGraph (n : ℕ) (v : x.H.E) (hv : finiteCount x n v) :
      Graph G.operator v (F n v) := by
    have hd := A.unitaryGroup_hasDerivAt_zero ((mem_occupationBelow n v).mpr hv)
    change HasDerivAt (fun t => A.unitaryGroup t v) (Complex.I • K (n+1) v) 0 at hd
    rw [hK le_rfl hv] at hd
    exact (hG.2 _ _).mp hd
  exact ⟨G, A.unitaryGroup, hG,
    ⟨A, fun n v => mem_occupationBelow n v, fun _ => rfl, fun _ => rfl⟩, hGraph⟩

private theorem broad_raw_count_input {c : Constants} {N : ℕ} {w : SplittingWindows N c}
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → Op completedHilbert}
    {keep : ℕ → Prop} [DecidablePred keep] {F : ℕ → Op completedHilbert}
    (hRow : NewtonColourAt w U B keep F) (n : ℕ) (v : completedHilbert.E) :
    F n ((base c).F.number.P (Iic (n : ℝ)) v) = F n v := by
  let M (n : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  apply tendsto_nhds_unique (hRow.strong n (M n v))
  refine (hRow.strong n v).congr fun k => ?_
  have hSum := hRow.window k (Nat.cast_nonneg k) n
  unfold NewtonColourWindowSum at hSum
  have hEval (u : completedHilbert.E) :=
    (ContinuousLinearMap.apply ℂ completedHilbert.E u).hasSum hSum
  refine (hEval v).unique ((hEval (M n v)).congr_fun fun i => ?_)
  by_cases hi : keep i
  · simp only [ite_eq_left hi, ContinuousLinearMap.apply_apply]
    let W := B i * w.datedShell completedSectors (U k) i * B i
    change W (M n v) = W (M n (M n v))
    rw [show M n (M n v) = M n v from numberCut_finiteCount c n v]
  · simp only [ite_eq_right hi, ContinuousLinearMap.apply_apply, zero_apply]

/-- The raw rows give a Stone group on all finite-count vectors.
Convergent raw columns also give the Stone graph on the uncut vector. -/
theorem broad_raw_stone {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a) (t b : Bool) (j : ℕ) :
    ∃ (G : Spectrum completedHilbert) (U : ℝ → Unitary completedHilbert completedHilbert),
      Stone G U ∧ CountEvolution (base c) (fun n => Y.A t b n j) U ∧
      (∀ n v, finiteCount (base c) n v → Graph G.operator v (Y.A t b n j v)) ∧
      ∀ v z, Tendsto (fun n => Y.A t b n j v) atTop (𝓝 z) → Graph G.operator v z := by
  let F (n : ℕ) : Op completedHilbert := Y.A t b n j
  let keep := newtonRawKeep Z.window.d b j
  obtain ⟨B, hRow⟩ : ∃ B : ℕ → Op completedHilbert, NewtonColourAt Z.window Y.U B keep F := by
    cases t
    · exact ⟨fun _ => 1, Y.unmasked b j⟩
    · exact ⟨Y.mask j, Y.masked b j⟩
  obtain ⟨G, U, hG, hEvolution, hGraph⟩ :=
    broad_count_stone (base c) F hRow.symmetric hRow.step
  refine ⟨G, U, hG, hEvolution, hGraph, ?_⟩
  intro v z hz
  apply graphLimit (G.real id measurable_id).isClosed (spectrum_Iic_tendsto (base c).F.number v) hz
  exact Eventually.of_forall fun n =>
    broad_raw_count_input hRow n v ▸ hGraph n _ (numberCut_finiteCount c n v)

end QG.Scalar.Dynamics.Radiation
