import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAngular
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshAngularJets

/-! Ambient jet bounds for the spherical divergence and its iterated Laplacian. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Geometry QG.Scalar.Laboratory MeasureTheory
open Barriers (modes)
open scoped ContDiff

open private flightFrameTimeDiv_smooth from QG.Scalar.Fields.Flight.Time.FlightFrameTimeAngular
open private coordinate_smooth crossMatrix_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
open private angularLaplace_iterate_smooth from QG.Scalar.Measurements.NullFaces.Flux.FaceParseval
open private angularLaplace_jet_bound angularPartial_jet_bound angularPartial_smooth
  from QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshAngularJets

set_option autoImplicit false
set_option maxHeartbeats 2000000

private def TimeDivJet (N n : ℕ) (F : (Axis → Function3) → Function3) : Prop :=
  (∀ {v : Axis → Function3}, (∀ i, ContDiff ℝ ∞ (v i)) → ContDiff ℝ ∞ (F v)) ∧
  ∃ C ≥ (0 : ℝ), ∀ {v : Axis → Function3}, (∀ i, ContDiff ℝ ∞ (v i)) →
    ∀ {x : Space3}, ‖x‖ = 1 → ∀ {M : ℝ}, 0 ≤ M →
      (∀ i, ∀ k ≤ N, ‖iteratedFDeriv ℝ k (v i) x‖ ≤ M) →
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (F v) x‖ ≤ C * M

private theorem timeDivJet_component (N : ℕ) (i : Axis) :
    TimeDivJet N N (fun v => v i) := by
  refine ⟨fun hv => hv i, 1, zero_le_one, ?_⟩
  intro v hv x hx M hM hJet k hk
  simpa only [one_mul] using hJet i k hk

private theorem timeDivJet_mono {N n m : ℕ} {F : (Axis → Function3) → Function3}
    (hF : TimeDivJet N n F) (hm : m ≤ n) : TimeDivJet N m F := by
  obtain ⟨C, hC, hBound⟩ := hF.2
  refine ⟨hF.1, C, hC, ?_⟩
  intro v hv x hx M hM hJet k hk
  exact hBound hv hx hM hJet k (hk.trans hm)

private theorem timeDivJet_sub {N n : ℕ} {F G : (Axis → Function3) → Function3}
    (hF : TimeDivJet N n F) (hG : TimeDivJet N n G) :
    TimeDivJet N n (fun v x => F v x - G v x) := by
  obtain ⟨A, hA, hBoundF⟩ := hF.2
  obtain ⟨B, hB, hBoundG⟩ := hG.2
  refine ⟨fun hv => (hF.1 hv).sub (hG.1 hv), A + B, add_nonneg hA hB, ?_⟩
  intro v hv x hx M hM hJet k hk
  change ‖iteratedFDeriv ℝ k (F v - G v) x‖ ≤ (A + B) * M
  rw [iteratedFDeriv_sub_apply ((hF.1 hv).contDiffAt.of_le (by simp))
    ((hG.1 hv).contDiffAt.of_le (by simp)), add_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (hBoundF hv hx hM hJet k hk) (hBoundG hv hx hM hJet k hk))

private theorem timeDivJet_sum {ι : Type*} [Fintype ι] {N n : ℕ}
    {F : ι → (Axis → Function3) → Function3} (hF : ∀ i, TimeDivJet N n (F i)) :
    TimeDivJet N n (fun v x => ∑ i, F i v x) := by
  choose C hC hBound using fun i => (hF i).2
  refine ⟨fun hv => ContDiff.sum fun i _ => (hF i).1 hv, ∑ i, C i,
    Finset.sum_nonneg fun i _ => hC i, ?_⟩
  intro v hv x hx M hM hJet k hk
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((hF i).1 hv).contDiffAt.of_le (by simp)),
    Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hBound i hv hx hM hJet k hk)

private theorem timeDivJet_mul {N n : ℕ} {F : (Axis → Function3) → Function3}
    {g : Function3} (hg : ContDiff ℝ ∞ g) (hF : TimeDivJet N n F) :
    TimeDivJet N n (fun v x => g x * F v x) := by
  have hCoefficient (i : ℕ) : ∃ K ≥ (0 : ℝ), ∀ x : Space3, ‖x‖ = 1 →
      ‖iteratedFDeriv ℝ i g x‖ ≤ K := by
    have hc := (hg.continuous_iteratedFDeriv (m := i) (by simp)).norm
    obtain ⟨K, hK⟩ := ((isCompact_sphere (0 : Space3) 1).image hc).bddAbove
    exact ⟨max K 0, le_max_right _ _, fun x hx =>
      (hK ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩).trans (le_max_left _ _)⟩
  choose K hK hCoeff using hCoefficient
  let B (k : ℕ) := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * K i
  have hB (k : ℕ) : 0 ≤ B k :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hK i)
  let D := ∑ k ∈ Finset.range (n+1), B k
  obtain ⟨C, hC, hBound⟩ := hF.2
  refine ⟨fun hv => hg.mul (hF.1 hv), D * C,
    mul_nonneg (Finset.sum_nonneg fun k _ => hB k) hC, ?_⟩
  intro v hv x hx M hM hJet k hk
  refine (norm_iteratedFDeriv_mul_le hg (hF.1 hv) x (by simp : (k : ℕ∞ω) ≤ ∞)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * K i * (C * M) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hCoeff i x hx) (Nat.cast_nonneg _))
        (hBound hv hx hM hJet (k-i) ((Nat.sub_le k i).trans hk))
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hK i))
    _ = B k * (C * M) := (Finset.sum_mul _ _ _).symm
    _ ≤ D * (C * M) :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := B) (fun j _ => hB j)
          (Finset.mem_range.mpr (by omega))) (mul_nonneg hC hM)
    _ = (D * C) * M := (mul_assoc _ _ _).symm

private theorem timeDivJet_partial {N n : ℕ} {F : (Axis → Function3) → Function3}
    (hF : TimeDivJet N (n+1) F) (i : Axis) :
    TimeDivJet N n (fun v => partialD (F v) i) := by
  obtain ⟨C, hC, hBound⟩ := hF.2
  refine ⟨fun hv => angularPartial_smooth (hF.1 hv) i, C, hC, ?_⟩
  intro v hv x hx M hM hJet k hk
  exact (angularPartial_jet_bound (hF.1 hv) i k x).trans
    (hBound hv hx hM hJet (k+1) (Nat.succ_le_succ hk))

private theorem flightFrameTimeDiv_jet_bound : TimeDivJet 15 14 flightFrameTimeDiv := by
  let w (j : Axis) (v : Axis → Function3) (x : Space3) :=
    ∑ i : Axis, v i x * crossMatrix x i j
  have hw (j : Axis) : TimeDivJet 15 15 (w j) := by
    have h := timeDivJet_sum fun i : Axis =>
      timeDivJet_mul (crossMatrix_smooth i j) (timeDivJet_component 15 i)
    simpa only [w, mul_comm] using h
  have hPartial (i j : Axis) : TimeDivJet 15 14 (fun v => partialD (w i v) j) :=
    timeDivJet_partial (hw i) j
  have hSpherePartial (i : Axis) :
      TimeDivJet 15 14 (fun v => fun x => flatFaceSpherePartial (w i v) i x) :=
    timeDivJet_sub (hPartial i i)
      (timeDivJet_mul (coordinate_smooth i)
        (timeDivJet_sum fun j => timeDivJet_mul (coordinate_smooth j) (hPartial i j)))
  have hNormal (i : Axis) : TimeDivJet 15 14 (fun v x => x i * w i v x) :=
    timeDivJet_mul (coordinate_smooth i) (timeDivJet_mono (hw i) (by decide))
  exact timeDivJet_sub (timeDivJet_sum hSpherePartial)
    (timeDivJet_mul (g := fun _ => 2) contDiff_const (timeDivJet_sum hNormal))

private theorem timeDivLaplaceIterateBound (p n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Function3}, ContDiff ℝ ∞ f → ∀ {x : Space3}, ‖x‖ = 1 →
      ∀ {M : ℝ}, 0 ≤ M → (∀ i ≤ n+2*p, ‖iteratedFDeriv ℝ i f x‖ ≤ M) →
        ‖iteratedFDeriv ℝ n ((angularLaplace^[p]) f) x‖ ≤ C * M := by
  induction p generalizing n with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro f hf x hx M hM hJet
    simpa only [Function.iterate_zero, id_eq, one_mul] using hJet n (by simp)
  | succ p ih =>
    obtain ⟨A, hA, hOp⟩ := angularLaplace_jet_bound n
    choose C hC hIter using ih
    let B := ∑ i ∈ Finset.range (n+3), C i
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hC i
    refine ⟨A * B, mul_nonneg hA hB, ?_⟩
    intro f hf x hx M hM hJet
    have hBound (i : ℕ) (hi : i ≤ n+2) :
        ‖iteratedFDeriv ℝ i ((angularLaplace^[p]) f) x‖ ≤ (B * M) * (1 : ℝ) ^ (i+0) := by
      have hCB : C i ≤ B :=
        Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_range.mpr (by omega))
      simpa only [one_pow, mul_one] using
        (hIter i hf hx hM (fun j hj => hJet j (by omega))).trans
          (mul_le_mul_of_nonneg_right hCB hM)
    have hStep := hOp (angularLaplace_iterate_smooth hf p) hx (S := 1) (B := B * M)
      le_rfl (mul_nonneg hB hM) 0 hBound
    rw [Function.iterate_succ_apply']
    simpa only [one_pow, mul_one, mul_assoc] using hStep

theorem flight_frame_time_div_jets :
    ∃ C ≥ (0:ℝ), ∀ {v : Axis → Function3}, (∀ i, ContDiff ℝ ∞ (v i)) →
    ∀ {x : Space3}, ‖x‖ = 1 → ∀ {M : ℝ}, 0 ≤ M →
    (∀ i, ∀ k ≤ 15, ‖iteratedFDeriv ℝ k (v i) x‖ ≤ M) →
    ‖(angularLaplace^[7]) (flightFrameTimeDiv v) x‖ ≤ C * M := by
  obtain ⟨C, hC, hDiv⟩ := flightFrameTimeDiv_jet_bound.2
  obtain ⟨B, hB, hIter⟩ := timeDivLaplaceIterateBound 7 0
  refine ⟨B * C, mul_nonneg hB hC, ?_⟩
  intro v hv x hx M hM hJet
  have h := hIter (flightFrameTimeDiv_smooth hv) hx (mul_nonneg hC hM)
    (fun k hk => hDiv hv hx hM hJet k (by omega))
  simpa only [norm_iteratedFDeriv_zero, mul_assoc] using h

end QG.Scalar.Fields
