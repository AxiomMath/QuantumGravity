import QG.Cutoffs.Exponential

/-! Real derivatives in the final graph and in operator norm. The
derivative tests are the sums of longer undifferentiated products,
with continuity required only on compact sets. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Cutoffs
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {n : ℕ}
    {T : PartialOp H}

theorem continuousAlong {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Mixed n → Sample n → E} (hc : ∀ w K, IsCompact K → ContinuousOn (A w) K)
    (L : Terms n) (z : Sample n) (i : Fin n) :
    Continuous fun t => (L.map fun p => p.1 • A p.2 (along z i t)).sum := by
  have h (w : Mixed n) : Continuous fun t => A w (along z i t) := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    have hu := hc w _ ((isCompact_closedBall s 1).image (alongContinuous z i))
    exact (hu.comp (alongContinuous z i).continuousOn (Set.mapsTo_image _ _)).continuousAt
      (Metric.closedBall_mem_nhds _ one_pos)
  induction L with
  | nil => exact continuous_const
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ((h p.2).const_smul p.1).add ih

theorem Runs.graphDerivative {X Y : Values H} {v : H.E} (h : Runs D X v)
    (hw : HalfStep D) (ht : T.IsClosed) (hg : ∀ w z, Graph T (X n w z) (Y n w z))
    (hc : ∀ w K, IsCompact K → ContinuousOn (Y n w) K)
    (i : Fin n) (L : Terms n) (z : Sample n) (s : ℝ) :
    HasDerivAt (fun t => combine Y L (along z i t))
      (combine Y (expand hbar i L) (along z i s)) s :=
  closedDerivative ht (atIncrement (h.expandDerivative hw i L) z)
    (fun t => combineImages _ _ fun w => hg w (along z i t))
    (fun t => combineImages _ _ fun w => hg w (along z i t))
    (continuousAlong hc (expand hbar i L) z i) s

/-- Integration is in operator norm. Evaluation on every fixed input
identifies the primitive up to its value at zero. -/
theorem derivativeOfStrong {A B : ℝ → Op H} (hc : Continuous B)
    (hd : ∀ v s, HasDerivAt (fun t => A t v) (B s v) s) (t : ℝ) :
    HasDerivAt A (B t) t := by
  let F := fun s => A 0 + ∫ r in (0 : ℝ)..s, B r
  have dF (s : ℝ) : HasDerivAt F (B s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  have he : A = F := by
    funext s
    ext v
    let e := (ContinuousLinearMap.apply ℂ H.E v).restrictScalars ℝ
    have h (r : ℝ) : HasDerivAt (fun a => A a v - F a v) 0 r := by
      have hf : HasDerivAt (fun a => F a v) (B r v) r :=
        e.hasFDerivAt.comp_hasDerivAt r (dF r)
      simpa only [sub_self] using (hd v r).fun_sub hf
    have h0 := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
      (fun u => (h u).deriv) s 0
    exact sub_eq_zero.mp (by simpa [F] using h0)
  rw [he]
  exact dF t

theorem operatorDerivative {X Y : Products H} {B : Op H}
    (h : ∀ v, Runs D (atInput X v) (B v)) (hw : HalfStep D) (ht : T.IsClosed)
    (hg : ∀ w z v, Graph T (X n w z v) (Y n w z v))
    (hc : ∀ w K, IsCompact K → ContinuousOn (Y n w) K)
    (i : Fin n) (w : Pattern n) (d : List (Fin n)) (z : Sample n) (s : ℝ) :
    HasDerivAt (fun t => combineOp Y (derivatives hbar w d) (along z i t))
      (combineOp Y (derivatives hbar w (i::d)) (along z i s)) s := by
  let L := derivatives hbar w d
  apply derivativeOfStrong (B := fun t => combineOp Y (expand hbar i L) (along z i t))
    (continuousAlong hc _ z i)
  intro v r
  simp_rw [combineOp_apply]
  apply (h v).graphDerivative (Y := atInput Y v) hw ht (fun w z => hg w z v)
  intro t K hK
  exact (ContinuousLinearMap.apply ℂ H.E v).continuous.comp_continuousOn (hc t K hK)

end QG.Cutoffs
