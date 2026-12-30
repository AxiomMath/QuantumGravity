import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryGeometry

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
namespace FittedCartesianSymmetry

open QG.Scalar.Binding
open private spectatorOutgoing spectatorOutgoing_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private realMate from QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetry

def MomentumMateLaw {o i : ℕ} (c : Constants)
    (K : Spins o → Spins i → Shell o × Shell i → ℂ) : Prop :=
  ∀ k l, (freeTotal c.hbar k).2 = (freeTotal c.hbar l).2 →
    ∀ a b, K a b (-k,-l) = conj (K a b (k,l))

private abbrev N : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.neg ℝ

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable (hInv : PreservesAnnulus V N)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ a b, Measurable (K a b)) (hC : ∀ a b z, ‖K a b z‖ ≤ C)
variable (hK : ∀ a b {z}, K a b z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

include hInv in
theorem changedLegInput_mate_ae (s d j : ℕ) (v : x.H.E) :
    ∀ᵐ z ∂(spectatorMeasure V s d).prod (volume : Measure (Shell j)), ∀ i,
      trialAnnularFockChangedLegInput x.F hV s d j (x.θ.boundary.symmetry.mate v)
          (carrierMotion N s d j z) i =
        conj (trialAnnularFockChangedLegInput x.F hV s d j v z i) := by
  let S := x.θ.boundary.symmetry
  let h := (carrierMotion_preserving hV hInv s d j).quasiMeasurePreserving
  filter_upwards [h.ae (changedLegInput_ae x.F hV s d j (S.mate v)),
    changedLegInput_ae x.F hV s d j v,
    h.ae (shellTuple_pull_ae hV s d j (vacancyFock_wave_mate x.F S v (s+j+d)))]
    with z hz hv hs i
  rw [hz i, hv i]
  unfold inputWave
  rw [carrierMotion_active hInv z]
  split_ifs with ha
  · have hw := congrFun (hs ((carrierMotion_active hInv z).mpr ha)) (spinTuple z.1 i)
    rw [shellTuple_motion] at hw ⊢
    change x.F.wave _ (S.mate v) (-(shellTuple z)) (spinTuple z.1 i) =
      conj (x.F.wave _ v (-(-(shellTuple z))) (spinTuple z.1 i)) at hw
    change (Real.sqrt _ : ℂ) * x.F.wave _ (S.mate v) (-(shellTuple z)) (spinTuple z.1 i) = _
    rw [hw, neg_neg, map_mul, Complex.conj_ofReal]
  · exact (map_zero _).symm

include hInv in
private theorem row_input_mate_ae (hk : MomentumMateLaw c K) (s d : ℕ) (v : x.H.E) :
    ∀ᵐ y ∂rowMeasure c V s d m, ∀ a,
      totalRow (c := c) (V := V) hR hmK hC hK s d
        (trialAnnularFockChangedLegInput x.F hV s d (n+2) (x.θ.boundary.symmetry.mate v))
        (rowOut c (outputMotion N s d m y)) a =
      conj (totalRow (c := c) (V := V) hR hmK hC hK s d
          (trialAnnularFockChangedLegInput x.F hV s d (n+2) v) (rowOut c y) a) := by
  let A := trialAnnularFockChangedLegInput x.F hV s d (n+2)
  let v' := A (x.θ.boundary.symmetry.mate v)
  let he := outputMotion_preserving c hV hInv s d m
  filter_upwards [row_ae hR hmK hC hK s d (A v),
    he.quasiMeasurePreserving.ae (row_ae hR hmK hC hK s d v'),
    incoming_ae c s d m n (changedLegInput_mate_ae x hV hInv s d (n+2) v)] with y hy hy' hIn a
  rw [hy' a, hy a, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← integral_conj,
    ← (incomingMotion_preserving N n).integral_comp (incomingMotion N n).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hIn] with z hz
  change K a b ((rowOut c (outputMotion N s d m y)).2,
    (rowIn c (outputMotion N s d m y) (incomingMotion N n z)).2) *
      v' (rowIn c (outputMotion N s d m y) (incomingMotion N n z)) b = _
  rw [rowOut_motion, rowIn_motion]
  change K a b (-(rowOut c y).2, -(rowIn c y z).2) *
    v' (carrierMotion N s d (n+2) (rowIn c y z)) b = _
  rw [hk _ _ (row_on_conservation s d m n y z), hz b, map_mul]

include hInv in
set_option maxHeartbeats 1500000 in
theorem cartesianSlice_mate (hk : MomentumMateLaw c K) (s d : ℕ) (r : ℝ) :
    Function.Commute (trialAnnularFockSlice x.F hV (m+2) (n+2) s d r
      (trialCartesianAnnularRow hV c hR hmK hC hK 0 s d)) x.θ.boundary.symmetry.mate := by
  let S := x.θ.boundary.symmetry
  let O := trialAnnularFockChangedLegInput x.F hV s d (m+2)
  let I := trialAnnularFockChangedLegInput x.F hV s d (n+2)
  let T := totalRow (c := c) (V := V) hR hmK hC hK s d
  rw [cartesianSlice_eq]
  apply FittedRoundedSymmetry.commute_real_smul (realMate S)
  intro v
  apply ext_inner_left ℂ
  intro w
  obtain ⟨w, rfl⟩ : ∃ w₀, S.mate w₀ = w := ⟨S.mate w, S.involutive w⟩
  change ⟪S.mate w, O.adjoint (T (I (S.mate v)))⟫_ℂ =
    ⟪S.mate w, S.mate (O.adjoint (T (I v)))⟫_ℂ
  rw [S.anti, O.adjoint_inner_right, O.adjoint_inner_right, L2.inner_def, L2.inner_def]
  let e := spectatorOutgoing c (S := Spectator s d) (m := m+1)
  have h := spectatorOutgoing_preserving c (spectatorMeasure V s d) (m := m+1)
  have hM := outputMotion_preserving c hV hInv s d m
  rw [← h.integral_comp e.measurableEmbedding, ← h.integral_comp e.measurableEmbedding,
    ← integral_conj, ← hM.integral_comp (outputMotion N s d m).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [row_input_mate_ae x hV hInv hR hmK hC hK hk s d v,
    h.quasiMeasurePreserving.ae (changedLegInput_mate_ae x hV hInv s d (m+2) w)] with y hy hz
  change ⟪O (S.mate w) (rowOut c (outputMotion N s d m y)),
    T (I (S.mate v)) (rowOut c (outputMotion N s d m y))⟫_ℂ =
      conj ⟪O w (rowOut c y), T (I v) (rowOut c y)⟫_ℂ
  rw [PiLp.inner_apply, PiLp.inner_apply, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h₁ : T (I (S.mate v)) (rowOut c (outputMotion N s d m y)) a =
      conj (T (I v) (rowOut c y) a) := hy a
  have h₂ : O (S.mate w) (carrierMotion N s d (m+2) (rowOut c y)) a =
      conj (O w (rowOut c y) a) := hz a
  rw [RCLike.inner_apply, RCLike.inner_apply, h₁, rowOut_motion, h₂]
  simp only [map_mul]

variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)

include hInv in
theorem trialCartesianFockSeries_mate (hk : MomentumMateLaw c K) :
    Function.Commute (trialCartesianFockSeries x.F hV c hR hmK hC hK hr hL 0)
      x.θ.boundary.symmetry.mate := by
  let Q := (realMate x.θ.boundary.symmetry).toLinearIsometry.toContinuousLinearMap
  let T := trialCartesianAnnularRow hV c hR hmK hC hK 0
  let hT := trialCartesianAnnularRow_bound hV c hR hmK hC hK 0
  let hC₀ := trialCartesianSpinPrice_nonneg m n R C
  intro v
  change trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v) =
    Q (trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT v)
  refine HasSum.unique (trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v)) ?_
  apply ((trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT v).mapL Q).congr_fun
  intro z
  by_cases hz : (z.1 : ℝ) ≤ L*r^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz]
    exact cartesianSlice_mate x hV hInv hR hmK hC hK hk z.1 z.2 r v
  · simp only [trialAnnularCutSlice, ite_eq_right hz, zero_apply, map_zero]

end FittedCartesianSymmetry
end QG.Scalar.Scattering
