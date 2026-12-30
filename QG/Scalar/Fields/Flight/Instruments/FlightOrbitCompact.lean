import QG.Scalar.Fields.Flight.Instruments.FlightCompactOperators
import QG.Scalar.Fields.Flight.Instruments.FlightConvexStep
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Topology.Algebra.Order.Floor

/-! A compact set of ordinary reached columns before the settings are
chosen. Picard errors are estimated using the closed convex hull of
the previous applied columns. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1200000

private def orbitError (B M : ℝ) (n : ℕ) (t : ℝ) :=
  B * ((M*t)^n / (n.factorial:ℝ))

private theorem orbitError_deriv (B M : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (orbitError B M (n+1)) (M * orbitError B M n s) s := by
  have h := ((((hasDerivAt_id' s).const_mul M).pow (n+1)).div_const
    ((n+1).factorial:ℝ)).const_mul B
  unfold orbitError
  convert h using 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- Normalized time runs from zero to one. Only the strong image of
a compact set under the family of generators enters the estimate. -/
theorem FlightCompactOperators.orbits {Y : Hilbert} {D : Set (Op Y)}
    (hD : FlightCompactOperators D) {V : Set Y.E} (hV : IsCompact V) :
    ∃ W : Set Y.E, IsCompact W ∧ ∀ (f : ℝ → Y.E) (A : ℝ → Op Y), f 0 ∈ V →
      (∀ s ∈ Icc (0:ℝ) 1, A s ∈ D ∧ ‖f s‖ = ‖f 0‖ ∧ HasDerivAt f (A s (f s)) s) →
      ∀ t ∈ Icc (0:ℝ) 1, f t ∈ W := by
  obtain ⟨M,hM,hBound⟩ := hD.1
  obtain ⟨B₀,hB₀⟩ := hV.isBounded.exists_norm_le
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  let path (f : ℝ → Y.E) (A : ℝ → Op Y) := f 0 ∈ V ∧
    ∀ s ∈ Icc (0:ℝ) 1, A s ∈ D ∧ ‖f s‖ = ‖f 0‖ ∧ HasDerivAt f (A s (f s)) s
  have hApprox (n : ℕ) : ∃ Z : Set Y.E, IsCompact Z ∧
      ∀ f A, path f A → ∀ t ∈ Icc (0:ℝ) 1, ∃ z ∈ Z, ‖f t - z‖ ≤ orbitError B M n t := by
    induction n with
    | zero =>
      refine ⟨{0},isCompact_singleton,fun f A hf t ht => ⟨0,mem_singleton _,?_⟩⟩
      simpa only [orbitError,sub_zero,(hf.2 t ht).2.1,pow_zero,Nat.factorial_zero,
        Nat.cast_one,div_one,mul_one] using (hB₀ (f 0) hf.1).trans (le_max_left B₀ 0)
    | succ n ih =>
      obtain ⟨Z,hZ,hNear⟩ := ih
      obtain ⟨W,hW,hImage⟩ := hD.image hZ
      let U := closure (convexHull ℝ W)
      have hU : IsCompact U := isCompact_iff_totallyBounded_isComplete.mpr
        ⟨hW.totallyBounded.convexHull.closure,isClosed_closure.isComplete⟩
      let L (z : Y.E × ℝ × Y.E) := z.1 + z.2.1 • z.2.2
      refine ⟨L '' (V ×ˢ (Icc (0:ℝ) 1 ×ˢ U)),
        (hV.prod (isCompact_Icc.prod hU)).image (by unfold L; fun_prop),?_⟩
      intro f A hf t ht
      have hs : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
      have he (s : ℝ) (hs' : s ∈ Icc 0 t) :
          ∃ y ∈ U, ‖A s (f s) - y‖ ≤ M * orbitError B M n s := by
        obtain ⟨z,hz,hClose⟩ := hNear f A hf s (hs hs')
        have hA := (hf.2 s (hs hs')).1
        refine ⟨A s z,subset_closure (subset_convexHull ℝ W (hImage _ hA z hz)),?_⟩
        rw [← map_sub]
        exact ((A s).le_of_opNorm_le (hBound _ hA) _).trans
          (mul_le_mul_of_nonneg_left hClose hM)
      have hZero : orbitError B M (n+1) 0 = 0 := by simp [orbitError]
      have hNonneg : 0 ≤ orbitError B M (n+1) t := by
        have := ht.1
        dsimp only [orbitError]
        positivity
      obtain ⟨y,hy,hEstimate⟩ :=
        flight_convex_step (Y := Y) hU (convex_convexHull ℝ W).closure ht.1 hZero hNonneg
          (fun s hs' => (hf.2 s (hs hs')).2.2) (fun s _ => orbitError_deriv B M n s) he
      exact ⟨_,⟨(f 0,t,y),⟨hf.1,ht,hy⟩,rfl⟩,by simpa only [L,← sub_sub] using hEstimate⟩
  let S := {u | ∃ f A, path f A ∧ ∃ t ∈ Icc (0:ℝ) 1, f t = u}
  have hTotal : TotallyBounded S := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    have hLim : Tendsto (fun n => orbitError B M n 1) atTop (𝓝 0) := by
      simpa only [orbitError,mul_one,mul_zero] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop M).const_mul B
    obtain ⟨n,hn⟩ := (hLim.eventually_lt_const (half_pos hε)).exists
    obtain ⟨Z,hZ,hNear⟩ := hApprox n
    obtain ⟨E,_,hE,hCover⟩ := hZ.finite_cover_balls (half_pos hε)
    refine ⟨E,hE,?_⟩
    rintro _ ⟨f,A,hf,t,ht,rfl⟩
    obtain ⟨z,hz,hClose⟩ := hNear f A hf t ht
    have hMono : orbitError B M n t ≤ orbitError B M n 1 := by
      have := ht.1
      unfold orbitError
      gcongr
      exact ht.2
    obtain ⟨v,hv,hzv⟩ : ∃ v ∈ E, dist z v < ε/2 := by
      simpa only [mem_iUnion, Metric.mem_ball, exists_prop] using hCover hz
    refine mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,Metric.mem_ball.mpr ?_⟩⟩
    exact (dist_triangle (f t) z v).trans_lt
      ((add_lt_add (by rw [dist_eq_norm]; exact (hClose.trans hMono).trans_lt hn) hzv).trans_eq
        (add_halves ε))
  exact ⟨closure S,isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hTotal.closure,isClosed_closure.isComplete⟩,fun f A hv ha t ht =>
      subset_closure ⟨f,A,⟨hv,ha⟩,t,ht,rfl⟩⟩

end QG.Scalar.Fields
