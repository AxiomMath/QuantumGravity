import QG.Canonical.CellFrame
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCount
import QG.Scalar.Integration.LocalTests.RegisteredVisibleJoin
import QG.Scalar.Scattering.Gram

/-! Count preservation and free decay for operators acting on one band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    (T : Op completedHilbert)
    (hT : ∀ (v w : completedHilbert.E) (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w),
      ∃ hz : InRegion (base c) V (T w), T (join hV hv hw) = join hV hv hz)

include hT in
/-- The total count cut commutes with the joined action because each slice
only cuts the count remaining after its fixed outside count. -/
theorem band_count
    (hCount : ∀ (n : ℕ) (w : completedHilbert.E), InRegion (base c) V w →
      T ((base c).F.number.P (Iic (n : ℝ)) w) = (base c).F.number.P (Iic (n : ℝ)) (T w)) :
    ∀ (n : ℕ) (v : completedHilbert.E), finiteCount (base c) n v → finiteCount (base c) n (T v) := by
  intro n u hu
  let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  have hComm : P.comp T = T.comp P := by
    apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
    rintro _ ⟨v, w, hv, hw, rfl⟩
    obtain ⟨hz, he⟩ := hT v w hv hw
    let left (k : Fin (n+1)) :=
      inRegion_project hv ShellObservable.number (measurableSet_singleton (k.val : ℝ))
    let right {z : completedHilbert.E} (hz : InRegion (base c) V z) (k : Fin (n+1)) :=
      inRegion_project hz ShellObservable.number (S := Iic ((n-k.val : ℕ) : ℝ)) measurableSet_Iic
    let slice {z : completedHilbert.E} (hz : InRegion (base c) V z) (k : Fin (n+1)) :
        completedHilbert.E := join hV (left k) (right hz k)
    have hLeft : P (join hV hv hz) = ∑ k, slice hz k := join_count hV hv hz n
    have hRight : P (join hV hv hw) = ∑ k, slice hw k := join_count hV hv hw n
    change P (T (join hV hv hw)) = T (P (join hV hv hw))
    rw [he, hLeft, hRight, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨hzCut, hCut⟩ := hT _ _ (left k) (right hw k)
    change join hV (left k) (right hz k) = T (join hV (left k) (right hw k))
    rw [hCut]
    congr 1
    exact (hCount (n - k.val) w hw).symm
  change P u = u at hu
  change P (T u) = T u
  exact (DFunLike.congr_fun hComm u).trans (congrArg T hu)

include hT in
/-- Free decay on the band extends by the product norm and the density of
finite joined sums. The free phase preserves the approximation error. -/
theorem band_free
    (hDecay : ∀ (out : Bool) (w : completedHilbert.E), InRegion (base c) V w →
      Tendsto (fun t => T ((base c).F.free t w)) (times out) (𝓝 0)) :
    Canonical.CellFrame.decaysOnFree (base c) T := by
  intro out u
  change completedHilbert.E at u
  let free (t : ℝ) : Op completedHilbert := (base c).F.free t
  have hNorm (t : ℝ) (v : completedHilbert.E) : ‖free t v‖ = ‖v‖ := free_norm (x := base c) t v
  change Tendsto (fun t => T (free t u)) (times out) (𝓝 0)
  let s : Set completedHilbert.E := {z | ∃ (v w : completedHilbert.E)
    (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w), z = join hV hv hw}
  have hSpan (z : completedHilbert.E) (hz : z ∈ Submodule.span ℂ s) :
      Tendsto (fun t => T (free t z)) (times out) (𝓝 0) := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, w, hv, hw, rfl⟩ := hz
      refine squeeze_zero_norm (a := fun t => ‖v‖ * ‖T (free t w)‖) (fun t => ?_) ?_
      · have hvFree : InRegion (base c) Vᶜ (free t v) := inRegion_free hv t
        have hwFree : InRegion (base c) V (free t w) := inRegion_free hw t
        obtain ⟨hTw, he⟩ := hT _ _ hvFree hwFree
        have hSplit : free t (join hV hv hw) = join hV hvFree hwFree := join_free hV hv hw t
        calc
          ‖T (free t (join hV hv hw))‖ = ‖join hV hvFree hTw‖ :=
            congrArg norm ((congrArg T hSplit).trans he)
          _ = ‖free t v‖ * ‖T (free t w)‖ := join_norm hV hvFree hTw
          _ ≤ ‖v‖ * ‖T (free t w)‖ := by rw [hNorm]
      · have hwDecay : Tendsto (fun t => T (free t w)) (times out) (𝓝 0) := hDecay out w hw
        simpa only [norm_zero, mul_zero] using hwDecay.norm.const_mul ‖v‖
    | zero => simpa only [map_zero] using (tendsto_const_nhds (x := (0 : completedHilbert.E)))
    | add v w _ _ hv hw => simpa only [map_add, add_zero] using hv.add hw
    | smul z v _ hv => simpa only [map_smul, smul_zero] using hv.const_smul z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hPos : 0 < ‖T‖ + 1 := by positivity
  have hDense : Dense (Submodule.span ℂ s : Set completedHilbert.E) := join_dense (x := base c) hV
  obtain ⟨v, hv, hNear⟩ := Metric.mem_closure_iff.mp (hDense u)
    (ε / 2 / (‖T‖ + 1)) (div_pos (half_pos hε) hPos)
  have hDist : ‖u - v‖ ≤ ε / 2 / (‖T‖ + 1) := by
    simpa only [dist_eq_norm] using hNear.le
  filter_upwards [Metric.tendsto_nhds.mp (hSpan v hv) (ε / 2) (half_pos hε)] with t ht
  have hErr : ‖T (free t u) - T (free t v)‖ ≤ ε / 2 := by
    rw [← map_sub, ← map_sub]
    refine (T.le_opNorm _).trans ?_
    rw [hNorm]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
      ((le_div_iff₀' hPos).mp hDist)
  rw [dist_zero_right] at ht ⊢
  have hTriangle := norm_sub_le_norm_sub_add_norm_sub (T (free t u))
    (T (free t v)) (0 : completedHilbert.E)
  simp only [sub_zero] at hTriangle
  exact hTriangle.trans_lt ((add_lt_add_of_le_of_lt hErr ht).trans_eq (add_halves ε))

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
