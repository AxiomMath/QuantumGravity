import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBlockWindows
import QG.Scalar.Scattering.RadialRegistration

/-! The local colour generator on the whole finite-count domain. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open private wickVertexDyadic_energyCuts_tendsto
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBlockWindows

set_option autoImplicit false

/-- Exact graph agreement on the two increasing windows and a uniform
finite-count price give the graph and diagonal strong limit on every
finite-count vector. -/
theorem newton_local_closure (c : Constants) (d : ℕ) (J : ℕ → ℝ) (i : Fin 2)
    {b : ℝ} (hb : 0 < b) (A : ℕ → ℕ → Op completedHilbert) (G : Spectrum completedHilbert)
    {C : ℝ} (hC : 0 ≤ C) :
    let Q := wickVertexDyadic_colourTailVacuum completedSectors d J i.val
    let P (j : ℕ) := (completedSectors.fock c.hbar).energy.P (Iic (b * ((j : ℝ) + 1)))
    (∀ M j u, Q M u = u → P j u = u → Graph G.operator u (A M (j + 1) u)) →
    (∀ M j n (v : completedHilbert.E), finiteCount (base c) n v →
      finiteCount (base c) (n + 1) (A M j v) ∧ ‖A M j v‖ ≤ C * ((n : ℝ) + 1) * ‖v‖) →
    ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ∃ y, Graph G.operator v y ∧ Tendsto (fun k => A k (k + 1) v) atTop (𝓝 y) ∧
        finiteCount (base c) (n + 1) y ∧ ‖y‖ ≤ C * ((n : ℝ) + 1) * ‖v‖ := by
  intro Q P hGraph hStep n v hv
  let E : Spectrum completedHilbert := (completedSectors.fock c.hbar).energy
  let B (k : ℕ) := relativeEntry_countBandNumber
    {p : Space3 | ‖p‖ ∈ wickVertexDyadic_colourTailRadii d J i.val k}
    ((wickVertexDyadic_colourTailRadii_measurable d J i.val k).preimage continuous_norm.measurable)
  let N : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let u (k : ℕ) := Q k (P k v)
  let price := C * ((n : ℝ) + 1)
  have hPQ (l k : ℕ) : Commute (P l) (Q k) :=
    shell_commute completedSectors (ShellObservable.charge c.hbar) (B k)
      (measurable_fst measurableSet_Iic) measurableSet_Iio
  have hNP (k : ℕ) : Commute N (P k) :=
    shell_commute completedSectors ShellObservable.number (ShellObservable.charge c.hbar)
      measurableSet_Iic (measurable_fst measurableSet_Iic)
  have hNQ (k : ℕ) : Commute N (Q k) :=
    shell_commute completedSectors ShellObservable.number (B k) measurableSet_Iic measurableSet_Iio
  have huCount (k : ℕ) : N (u k) = u k := by
    change (N * Q k) (P k v) = _
    rw [(hNQ k).eq]
    change Q k ((N * P k) v) = _
    rw [(hNP k).eq]
    exact congrArg (fun w => Q k (P k w)) (show N v = v from hv)
  have huGraph (k l : ℕ) (hkl : k ≤ l) : Graph G.operator (u k) (A l (l + 1) (u k)) := by
    refine hGraph l l _ ?_ ?_
    · exact DFunLike.congr_fun (wickVertexDyadic_colourTailVacuum_absorb
        completedSectors d J i.val hkl).1 (P k v)
    · have hLe : b * ((k : ℝ) + 1) ≤ b * ((l : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hkl) le_rfl) hb.le
      change (P l * Q k) (P k v) = _
      rw [(hPQ l k).eq]
      exact congrArg (Q k) (DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E hLe).1 v)
  have huLimit : Tendsto u atTop (𝓝 v) := by
    have hPLimit : Tendsto (fun k => P k v) atTop (𝓝 v) :=
      wickVertexDyadic_energyCuts_tendsto E hb v
    apply (wickVertexDyadic_colourTailVacuum_tendsto completedSectors d J i.val v).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (tendsto_iff_dist_tendsto_zero.mp hPLimit)
    change dist (Q k v) (Q k (P k v)) ≤ dist (P k v) v
    rw [dist_comm (Q k v), dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (fromSpectral ((B k).spectral completedSectors)).contract measurableSet_Iio _
  have hError (k l : ℕ) : dist (A l (l + 1) v) (A l (l + 1) (u k)) ≤ price * ‖v - u k‖ := by
    rw [dist_eq_norm, ← map_sub]
    apply (hStep l (l + 1) n (v - u k) ?_).2
    change N (v - u k) = v - u k
    rw [map_sub N, show N v = v from hv, huCount k]
  have hZero : Tendsto (fun k => price * ‖v - u k‖) atTop (𝓝 0) := by
    have hPrice : 0 ≤ price := mul_nonneg hC (by positivity)
    simpa only [Real.norm_of_nonneg hPrice, sub_self, norm_zero, mul_zero] using
      (((tendsto_const_nhds (x := v)).sub huLimit).norm.const_mul ‖price‖)
  have hCauchy : CauchySeq (fun l => A l (l + 1) v) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hZero.eventually_lt_const (half_pos hε))
    refine ⟨k, fun l hl m hm => ?_⟩
    have hSame := graphUnique (huGraph k l hl) (huGraph k m hm)
    calc
      _ ≤ dist (A l (l + 1) v) (A l (l + 1) (u k)) +
          dist (A l (l + 1) (u k)) (A m (m + 1) v) := dist_triangle _ _ _
      _ ≤ price * ‖v - u k‖ + price * ‖v - u k‖ := by
        refine add_le_add (hError k l) ?_
        rw [hSame, dist_comm]
        exact hError k m
      _ < ε := by linarith only [hk k le_rfl]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hOutput : Tendsto (fun k => A k (k + 1) (u k)) atTop (𝓝 y) :=
    hy.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => hError k k) hZero)
  refine ⟨y, graphLimit (G.real id measurable_id).isClosed huLimit hOutput
    (Eventually.of_forall fun k => huGraph k k le_rfl), hy, ?_, ?_⟩
  · let N₁ : Op completedHilbert := (base c).F.number.P (Iic ((n + 1 : ℕ) : ℝ))
    have hClosed : IsClosed {w | N₁ w = w} := isClosed_eq N₁.continuous continuous_id
    exact hClosed.mem_of_tendsto hy (Eventually.of_forall fun k => (hStep k (k + 1) n v hv).1)
  · exact le_of_tendsto hy.norm (Eventually.of_forall fun k => (hStep k (k + 1) n v hv).2)

end QG.Scalar.Laboratory
