import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryInput

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
namespace FittedCartesianSymmetry

open QG.Scalar.Binding Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private spectatorIncoming_preserving spectatorOutgoing spectatorOutgoing_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound trialUnchangedEnergy_measurable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

abbrev RowOutput (s d m : ℕ) := (Spectator s d × Space3) × Shell (m+1)

abbrev rowMeasure (c : Constants) (V : Set Space3) (s d m : ℕ) : Measure (RowOutput s d m) :=
  ((spectatorMeasure V s d).prod (trialSpatialMeasure c)).prod volume

abbrev rowOut (c : Constants) {s d m : ℕ} (y : RowOutput s d m) :
    Spectator s d × Shell (m+2) := (y.1.1, atSpatial c y.1.2 y.2)

abbrev rowIn (c : Constants) {s d m n : ℕ} (y : RowOutput s d m) (z : Shell n × Space3) :
    Spectator s d × Shell (n+2) := (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2))

abbrev incomingMeasure (n : ℕ) := (volume : Measure (Shell n)).prod (volume : Measure Space3)

theorem incoming_ae {V : Set Space3} (c : Constants) (s d m n : ℕ)
    {P : Spectator s d × Shell (n+2) → Prop}
    (h : ∀ᵐ z ∂(spectatorMeasure V s d).prod volume, P z) :
    ∀ᵐ y ∂rowMeasure c V s d m, ∀ᵐ z ∂incomingMeasure n, P (rowIn c y z) := by
  have he := (spectatorIncoming_preserving c (spectatorMeasure V s d) (n := n)).quasiMeasurePreserving.ae h
  exact (quasiMeasurePreserving_fst (ν := (volume : Measure (Shell (m+1))))).ae (ae_ae_of_ae_prod he)

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ a b, Measurable (K a b)) (hC : ∀ a b z, ‖K a b z‖ ≤ C)
variable (hK : ∀ a b {z}, K a b z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

theorem row_ae (s d : ℕ) (u : TrialActiveSpinL2 (spectatorMeasure V s d) (n+2)) :
    ∀ᵐ y ∂rowMeasure c V s d m, ∀ a,
      totalRow (c := c) (V := V) hR hmK hC hK s d u (rowOut c y) a =
        ∑ b, ∫ z, K a b ((rowOut c y).2,(rowIn c y z).2) * u (rowIn c y z) b
          ∂incomingMeasure n := by
  apply ae_all_iff.mpr
  intro a
  filter_upwards [spatialTrialActiveSpinRow_ae_eq c (spectatorMeasure V s d)
    (trialUnchangedEnergy_measurable s d) hR hmK hC hK 0 u a] with y hy
  simpa only [zero_mul, neg_zero, show cis 0 = 1 by simp [cis], one_mul] using hy

private theorem weight_append {p q : ℕ} (i : Spins p) (j : Spins q) :
    RowSign.weight (Fin.append i j) = RowSign.weight i * RowSign.weight j := by
  simp only [RowSign.weight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private theorem weight_conj {j : ℕ} (i : Spins j) :
    conj (RowSign.weight i) = RowSign.weight i := by
  simp only [RowSign.weight, map_prod]
  apply Finset.prod_congr rfl
  intro k _
  split <;> simp

def spectatorSign {s d : ℕ} (z : Spectator s d) : ℂ :=
  RowSign.weight z.2 * RowSign.weight z.1.1.2

private theorem changedLegInput_sign_ae (s d j : ℕ) (v : x.H.E) :
    ∀ᵐ z ∂(spectatorMeasure V s d).prod (volume : Measure (Shell j)), ∀ i,
      trialAnnularFockChangedLegInput x.F hV s d j (x.θ.boundary.symmetry.sign v) z i =
        (spectatorSign z.1 * RowSign.weight i) * trialAnnularFockChangedLegInput x.F hV s d j v z i := by
  let S := x.θ.boundary.symmetry
  filter_upwards [changedLegInput_ae x.F hV s d j (S.sign v), changedLegInput_ae x.F hV s d j v,
    shellTuple_pull_ae hV s d j (RowSign.wave_sign S (s+j+d) v)] with z hz hv hs i
  rw [hz i, hv i]
  unfold inputWave
  split_ifs with h
  · rw [hs h (spinTuple z.1 i)]
    simp only [spinTuple, weight_append, spectatorSign]
    ring
  · rw [mul_zero]

def ScalarSignLaw {o i : ℕ} (c : Constants)
    (K : Spins o → Spins i → Shell o × Shell i → ℂ) : Prop :=
  ∀ k l, (freeTotal c.hbar k).2 = (freeTotal c.hbar l).2 →
    ∀ a b, K a b (k,l) * RowSign.weight b = RowSign.weight a * K a b (k,l)

theorem row_on_conservation (s d m n : ℕ) (y : RowOutput s d m) (z : Shell n × Space3) :
    (freeTotal c.hbar (rowOut c y).2).2 = (freeTotal c.hbar (rowIn c y z).2).2 := by
  have ht {j : ℕ} (P : Space3) (q : Shell j) :
      (freeTotal c.hbar (atSpatial c P q)).2 = P := by
    have h := total_atSpatial c P q
    simpa only [Boson.freeTotal_space, total, Prod.snd_sum,
      nullVec, Pi.smul_apply, Finset.smul_sum] using h
  exact (ht _ _).trans (ht _ _).symm

set_option maxHeartbeats 1000000 in
private theorem row_input_sign_ae (hs : ScalarSignLaw c K) (s d : ℕ) (v : x.H.E) :
    ∀ᵐ y ∂rowMeasure c V s d m, ∀ a,
      totalRow (c := c) (V := V) hR hmK hC hK s d
        (trialAnnularFockChangedLegInput x.F hV s d (n+2) (x.θ.boundary.symmetry.sign v))
        (rowOut c y) a =
      (spectatorSign y.1.1 * RowSign.weight a) *
        totalRow (c := c) (V := V) hR hmK hC hK s d
          (trialAnnularFockChangedLegInput x.F hV s d (n+2) v) (rowOut c y) a := by
  let A := trialAnnularFockChangedLegInput x.F hV s d (n+2)
  filter_upwards [row_ae hR hmK hC hK s d (A v),
    row_ae hR hmK hC hK s d (A (x.θ.boundary.symmetry.sign v)),
    incoming_ae c s d m n (changedLegInput_sign_ae x hV s d (n+2) v)] with y hy hy' hIn a
  rw [hy' a, hy a, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hIn] with z hz
  rw [hz b]
  have he := hs _ _ (row_on_conservation s d m n y z) a b
  dsimp only [rowIn, rowOut] at he ⊢
  have hh := congrArg (fun z₀ => spectatorSign y.1.1 * z₀ * A v (rowIn c y z) b) he
  simpa only [A, mul_assoc, mul_left_comm, mul_comm] using hh

set_option maxHeartbeats 1500000 in
theorem cartesianSlice_sign (hs : ScalarSignLaw c K) (s d : ℕ) (r : ℝ) :
    Commute (trialAnnularFockSlice x.F hV (m+2) (n+2) s d r
      (trialCartesianAnnularRow hV c hR hmK hC hK 0 s d)) (unitaryOp x.θ.boundary.symmetry.sign) := by
  let S := x.θ.boundary.symmetry
  let O := trialAnnularFockChangedLegInput x.F hV s d (m+2)
  let I := trialAnnularFockChangedLegInput x.F hV s d (n+2)
  let T := totalRow (c := c) (V := V) hR hmK hC hK s d
  rw [cartesianSlice_eq]
  apply Commute.smul_left
  ext v : 1
  apply ext_inner_left ℂ
  intro w
  change ⟪w, O.adjoint (T (I (S.sign v)))⟫_ℂ = ⟪w, S.sign (O.adjoint (T (I v)))⟫_ℂ
  have he := S.sign.inner_map_map (S.sign w) (O.adjoint (T (I v)))
  rw [RowSign.involutive S w] at he
  rw [he, O.adjoint_inner_right, O.adjoint_inner_right, L2.inner_def, L2.inner_def]
  let e := spectatorOutgoing c (S := Spectator s d) (m := m+1)
  have h := spectatorOutgoing_preserving c (spectatorMeasure V s d) (m := m+1)
  rw [← h.integral_comp e.measurableEmbedding, ← h.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [row_input_sign_ae x hV hR hmK hC hK hs s d v,
    h.quasiMeasurePreserving.ae (changedLegInput_sign_ae x hV s d (m+2) w)] with y hy hz
  change ⟪O w (rowOut c y), T (I (S.sign v)) (rowOut c y)⟫_ℂ =
    ⟪O (S.sign w) (rowOut c y), T (I v) (rowOut c y)⟫_ℂ
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  have h₁ : T (I (S.sign v)) (rowOut c y) a =
      (spectatorSign y.1.1 * RowSign.weight a) * T (I v) (rowOut c y) a := hy a
  have h₂ : O (S.sign w) (rowOut c y) a =
      (spectatorSign y.1.1 * RowSign.weight a) * O w (rowOut c y) a := hz a
  rw [h₁, h₂]
  simp only [map_mul, spectatorSign, weight_conj]
  ring

variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)

theorem trialCartesianFockSeries_sign (hs : ScalarSignLaw c K) :
    Commute (trialCartesianFockSeries x.F hV c hR hmK hC hK hr hL 0)
      (unitaryOp x.θ.boundary.symmetry.sign) := by
  let Q := unitaryOp x.θ.boundary.symmetry.sign
  let T := trialCartesianAnnularRow hV c hR hmK hC hK 0
  let hT := trialCartesianAnnularRow_bound hV c hR hmK hC hK 0
  let hC₀ := trialCartesianSpinPrice_nonneg m n R C
  ext v : 1
  change trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v) =
    Q (trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT v)
  refine HasSum.unique (trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v)) ?_
  apply ((trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT v).mapL Q).congr_fun
  intro z
  by_cases hz : (z.1 : ℝ) ≤ L*r^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz]
    exact DFunLike.congr_fun (cartesianSlice_sign x hV hR hmK hC hK hs z.1 z.2 r).eq v
  · simp only [trialAnnularCutSlice, ite_eq_right hz, zero_apply, map_zero]

end FittedCartesianSymmetry
end QG.Scalar.Scattering
