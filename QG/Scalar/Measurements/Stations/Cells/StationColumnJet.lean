import QG.Scalar.Measurements.Stations.Cells.StationCellWaveJet
import QG.Scalar.Measurements.Stations.Cells.StationCellWavePull

/-! Characteristic jets of the two-component residual in sheared coordinates. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private wavePartial wavePartial_space wavePartial_smooth waveTime_smooth waveTime_eval
  waveTime_comm wavePartial_eventuallyZero waveOp_eq_partials
  from QG.Scalar.Measurements.Stations.Cells.StationCellWaveJet

set_option autoImplicit false

/-- The polar wave operator in the coordinates (s=t+x,x). -/
def stationColumnOp (A V : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (w : Fin 2 → ℝ × ℝ → ℝ) (i : Fin 2) (p : ℝ × ℝ) : ℝ :=
  stationCellWaveOp 0 (w i) p + ∑ j,
    (2 * (A i j p * deriv (fun x => w j (p.1,x)) p.2) + V i j p * w j p)

private theorem stationColumn_productJet {C u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hC : ∀ p ∈ tsupport u, ContDiffAt ℝ ∞ C p)
    {b : ℝ} {d : ℕ} {F : ℕ → ℝ → ℝ}
    (ht : ∀ k ≤ d, ∀ x, iteratedDeriv k (fun t => u (t,x)) b = F k x) :
    ContDiff ℝ ∞ (fun p => C p * u p) ∧
      ∀ k ≤ d, ∀ x, iteratedDeriv k (fun t => C (t,x) * u (t,x)) b =
        stationCellForce (fun m y => iteratedDeriv m (fun t => C (t,y)) b) F k x := by
  have hOff {p : ℝ × ℝ} (hp : p ∉ tsupport u) :
      (fun z => C z * u z) =ᶠ[𝓝 p] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with z hz
    change u z = 0 at hz
    simp only [hz, mul_zero, Pi.zero_apply]
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ tsupport u
    · exact (hC p hp).mul hu.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (hOff hp)
  · intro k hk x
    have hLine : ContDiff ℝ ∞ (fun t : ℝ => (t,x)) := contDiff_id.prodMk contDiff_const
    by_cases hp : (b,x) ∈ tsupport u
    · have hUs : ContDiffAt ℝ k (fun t => u (t,x)) b := (hu.comp hLine).contDiffAt.of_le (by simp)
      have hCs : ContDiffAt ℝ k (fun t => C (t,x)) b :=
        ((hC (b,x) hp).comp b hLine.contDiffAt).of_le (by simp)
      simp_rw [mul_comm (C _) (u _)]
      rw [iteratedDeriv_fun_mul hUs hCs, stationCellForce, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => by
        rw [ht m ((Nat.le_of_lt_succ m.isLt).trans hk), mul_assoc, mul_comm (F m x)]
    · have hSlice : (fun t : ℝ => C (t,x) * u (t,x)) =ᶠ[𝓝 b] 0 :=
        (hOff hp).comp_tendsto (hLine.continuous.tendsto b)
      have hJet := (hSlice.iteratedDeriv_eq k).trans iteratedDeriv_const_zero
      have hZero := (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto (hLine.continuous.tendsto b)
      have hF (m : Fin (k+1)) : F m x = 0 :=
        (ht m ((Nat.le_of_lt_succ m.isLt).trans hk) x).symm.trans
          ((hZero.iteratedDeriv_eq m).trans iteratedDeriv_const_zero)
      rw [hJet, stationCellForce]
      simp only [hF, mul_zero, Finset.sum_const_zero]

private theorem stationColumn_spaceJet {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (k : ℕ) (b x : ℝ) :
    iteratedDeriv k (fun t => wavePartial (0,1) u (t,x)) b =
      deriv (fun y => iteratedDeriv k (fun t => u (t,y)) b) x := by
  rw [← waveTime_eval (wavePartial_smooth hu _) k (b,x), waveTime_comm hu k,
    ← wavePartial_space ((waveTime_smooth hu k).differentiable (by simp) (b,x))]
  simp_rw [waveTime_eval hu k]

private theorem stationColumn_freeJet {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {b : ℝ} {d : ℕ} {F : ℕ → ℝ → ℝ}
    (ht : ∀ k ≤ d, ∀ x, iteratedDeriv k (fun t => w (t,x)) b = F k x)
    (k : ℕ) (hk : k < d) (x : ℝ) :
    iteratedDeriv k (fun t => stationCellWaveOp 0 w (t,x)) b =
      -(2 * deriv (F (k+1)) x + deriv (deriv (F k)) x) := by
  let Dt := wavePartial (1,0)
  let Dx := wavePartial (0,1)
  have hDt : ContDiff ℝ ∞ (Dt w) := wavePartial_smooth hw _
  have hDx : ContDiff ℝ ∞ (Dx w) := wavePartial_smooth hw _
  have hMixed : iteratedDeriv k (fun t => Dx (Dt w) (t,x)) b = deriv (F (k+1)) x := by
    rw [stationColumn_spaceJet hDt k b x]
    congr 1
    funext y
    rw [← waveTime_eval hDt k (b,y), ← Function.iterate_succ_apply,
      waveTime_eval hw (k+1) (b,y), ht (k+1) hk]
  have hSecond : iteratedDeriv k (fun t => Dx (Dx w) (t,x)) b = deriv (deriv (F k)) x := by
    rw [stationColumn_spaceJet hDx k b x]
    congr 1
    funext y
    exact (stationColumn_spaceJet hw k b y).trans
      (congrArg (fun g : ℝ → ℝ => deriv g y) (funext (ht k hk.le)))
  have hLine : ContDiff ℝ ∞ (fun t : ℝ => (t,x)) := contDiff_id.prodMk contDiff_const
  have hM : ContDiffAt ℝ k (fun t => 2 * Dx (Dt w) (t,x)) b := contDiffAt_const.mul
    (((wavePartial_smooth hDt (0,1)).comp hLine).contDiffAt.of_le (by simp))
  have hS : ContDiffAt ℝ k (fun t => Dx (Dx w) (t,x)) b :=
    ((wavePartial_smooth hDx (0,1)).comp hLine).contDiffAt.of_le (by simp)
  rw [waveOp_eq_partials hw]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  rw [iteratedDeriv_fun_neg, iteratedDeriv_fun_add hM hS, iteratedDeriv_const_mul_field,
    hMixed, hSecond]

/-- The characteristic jet recurrence annihilates the residual jets. Coefficient
regularity is needed only on the support of the component they multiply. -/
theorem stationColumnJet {A V : Fin 2 → Fin 2 → ℝ × ℝ → ℝ}
    {w : Fin 2 → ℝ × ℝ → ℝ} (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hA : ∀ i j, ∀ p ∈ tsupport (w j), ContDiffAt ℝ ∞ (A i j) p)
    (hV : ∀ i j, ∀ p ∈ tsupport (w j), ContDiffAt ℝ ∞ (V i j) p)
    {b : ℝ} {d : ℕ} {F : Fin 2 → ℕ → ℝ → ℝ}
    (ht : ∀ i, ∀ k ≤ d, ∀ x, iteratedDeriv k (fun t => w i (t,x)) b = F i k x)
    (he : ∀ i, ∀ k < d, ∀ x, 2 * deriv (F i (k+1)) x + deriv (deriv (F i k)) x =
      ∑ j, (2 * stationCellForce (fun m y => iteratedDeriv m (fun t => A i j (t,y)) b)
                  (fun m => deriv (F j m)) k x +
            stationCellForce (fun m y => iteratedDeriv m (fun t => V i j (t,y)) b)
                  (F j) k x)) :
    ∀ i, ContDiff ℝ ∞ (stationColumnOp A V w i) ∧
      ∀ k < d, ∀ x, iteratedDeriv k (fun t => stationColumnOp A V w i (t,x)) b = 0 := by
  intro i
  let Dx (j : Fin 2) := wavePartial (0,1) (w j)
  have hDxSupport (j : Fin 2) : tsupport (Dx j) ⊆ tsupport (w j) := by
    intro p hp
    by_contra hOff
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (wavePartial_eventuallyZero (notMem_tsupport_iff_eventuallyEq.mp hOff) _)) hp
  have hDxTrace (j : Fin 2) (k : ℕ) (hk : k ≤ d) (x : ℝ) :
      iteratedDeriv k (fun t => Dx j (t,x)) b = deriv (F j k) x := by
    rw [stationColumn_spaceJet (hw j)]
    simp_rw [ht j k hk]
  have hAProduct (j : Fin 2) := stationColumn_productJet (wavePartial_smooth (hw j) (0,1))
    (fun p hp => hA i j p (hDxSupport j hp)) (hDxTrace j)
  have hVProduct (j : Fin 2) := stationColumn_productJet (hw j) (hV i j) (ht j)
  let S (j : Fin 2) (p : ℝ × ℝ) := 2 * (A i j p * Dx j p) + V i j p * w j p
  have hSum (j : Fin 2) : ContDiff ℝ ∞ (S j) :=
    (contDiff_const.mul (hAProduct j).1).add (hVProduct j).1
  have hSumJet (j : Fin 2) (k : ℕ) (hk : k ≤ d) (x : ℝ) :
      iteratedDeriv k (fun t => S j (t,x)) b =
        2 * stationCellForce (fun m y => iteratedDeriv m (fun t => A i j (t,y)) b)
            (fun m => deriv (F j m)) k x +
          stationCellForce (fun m y => iteratedDeriv m (fun t => V i j (t,y)) b)
            (F j) k x := by
    have hLine : ContDiff ℝ ∞ (fun t : ℝ => (t,x)) := contDiff_id.prodMk contDiff_const
    have hAAt : ContDiffAt ℝ k (fun t => 2 * (A i j (t,x) * Dx j (t,x))) b :=
      contDiffAt_const.mul (((hAProduct j).1.comp hLine).contDiffAt.of_le (by simp))
    have hVAt : ContDiffAt ℝ k (fun t => V i j (t,x) * w j (t,x)) b :=
      ((hVProduct j).1.comp hLine).contDiffAt.of_le (by simp)
    unfold S
    rw [iteratedDeriv_fun_add hAAt hVAt, iteratedDeriv_const_mul_field,
      (hAProduct j).2 k hk x, (hVProduct j).2 k hk x]
  have hOp : stationColumnOp A V w i = fun p => stationCellWaveOp 0 (w i) p + ∑ j, S j p := by
    funext p
    unfold stationColumnOp S Dx
    simp_rw [wavePartial_space ((hw _).differentiable (by simp) p)]
  have hFree := (stationCellWaveOp_smooth (V := 0) (hw i) (fun _ _ => contDiffAt_const)).1
  rw [hOp]
  refine ⟨hFree.add (ContDiff.sum fun j _ => hSum j), ?_⟩
  intro k hk x
  have hLine : ContDiff ℝ ∞ (fun t : ℝ => (t,x)) := contDiff_id.prodMk contDiff_const
  have hFreeAt : ContDiffAt ℝ k (fun t => stationCellWaveOp 0 (w i) (t,x)) b :=
    (hFree.comp hLine).contDiffAt.of_le (by simp)
  have hSumAt (j : Fin 2) : ContDiffAt ℝ k (fun t => S j (t,x)) b :=
    ((hSum j).comp hLine).contDiffAt.of_le (by simp)
  rw [iteratedDeriv_fun_add hFreeAt (ContDiffAt.sum fun j _ => hSumAt j),
    iteratedDeriv_fun_sum (fun j _ => hSumAt j),
    stationColumn_freeJet (hw i) (ht i) k hk x]
  simp only [hSumJet _ k hk.le x, he i k hk x, neg_add_cancel]

end QG.Scalar.Measurements.Stations
