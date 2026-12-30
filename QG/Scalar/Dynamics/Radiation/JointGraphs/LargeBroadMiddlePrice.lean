import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadMiddleFinite
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGlobalPrice

/-! Polynomial bounds for the selected middle rows on finite count sectors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice ramp profile_spec profile_edges)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_count middle_energy middle_project)
open private visibleProjection_star from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private radialDyad_pos radialDyad_one_le radialDyad_tendsto
  from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

private theorem projection_contract {P : Op completedHilbert} (hP : IsStarProjection P)
    (u : completedHilbert.E) : ‖P u‖ ≤ ‖u‖ :=
  (P.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) (hP.norm_le _))

/-- The finite shell prefix bounds the unmasked middle difference uniformly
over the finite count cutoff and input vector. -/
theorem broad_middle_operator_price {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c cube 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a) (stage : ℕ → ℕ),
      ∀ᶠ j : ℕ in atTop,
        (∀ v : completedHilbert.E,
          let z := middle c visible stage j v
          ∑ t ∈ Finset.Icc (j - 7) (j + 4),
            outerVisibleCarrierProjection completedSectors c visible t stage z = z) →
        ∀ b n (v : completedHilbert.E), finiteCount (base c) n v →
          ‖middleRow c visible stage (Y.K b) (Y.A false b) j n v‖ ≤ (r j)^28 * ‖v‖ := by
  filter_upwards [broad_shell_operator_price cube c (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2] with j₀ hShell
  intro W η Z visible Ec δ a Y stage
  have hPrefix (b : Bool) := broad_middle_finite Y.windows visible stage b
    (Y.K b) (Y.A false b) (fun t _ => Y.common b t)
  filter_upwards [hShell Z.scheduled Z.start Y.windows, eventually_all.mpr hPrefix,
    eventually_ge_atTop (visible + 7), radialDyad_tendsto.eventually_ge_atTop (273 : ℝ)]
    with j hShell hPrefix hFirst hLarge
  intro hSelect b n v hv
  rw [hPrefix b hFirst hSelect (Y.unmasked b j) n v hv]
  let M := middle c visible stage j
  let I := Finset.Icc (j - 7) (j + 4)
  let P (t : ℕ) := outerVisibleCarrierProjection completedSectors c visible t stage
  let S := Z.window.datedShell completedSectors (Y.U (c.mass * (16 * r j)))
  let F (p : ℕ → Prop) [DecidablePred p] : Op completedHilbert :=
    ∑ i ∈ Finset.range (21 * j), if p i then S i else 0
  let T := ∑ t ∈ I, P t * F (newtonHiddenKeep Z.window.d b t) * P t
  let L := 21 * (j : ℝ) * (r j)^24
  have hL : 0 ≤ L := by dsimp only [L]; positivity [radialDyad_pos j]
  have hProj := middle_project c visible stage j
  have hM := projection_contract (P := M) ⟨hProj.2, hProj.1⟩
  have hP (t : ℕ) := projection_contract (visibleProjection_star c visible t stage)
  have hFinite (p : ℕ → Prop) [DecidablePred p] (u : completedHilbert.E) :
      ‖F p u‖ ≤ L * ‖u‖ := by
    dsimp only [F]
    rw [sum_apply]
    calc
      _ ≤ ∑ _i ∈ Finset.range (21 * j), (r j)^24 * ‖u‖ := by
        apply norm_sum_le_of_le
        intro i hi
        by_cases hp : p i
        · rw [ite_eq_left hp]
          exact (S i).le_of_opNorm_le (hShell i (Finset.mem_range.mp hi)) u
        · rw [ite_eq_right hp, zero_apply, norm_zero]
          positivity [radialDyad_pos j]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_mul, Nat.cast_ofNat]
        dsimp only [L]
        ring
  have hCard : (I.card : ℝ) ≤ 12 := by
    have h : I.card ≤ 12 := by dsimp only [I]; rw [Nat.card_Icc]; omega
    exact_mod_cast h
  have hVisible (u : completedHilbert.E) : ‖T u‖ ≤ 12 * (L * ‖u‖) := by
    dsimp only [T]
    rw [sum_apply]
    calc
      _ ≤ ∑ _t ∈ I, L * ‖u‖ := by
        apply norm_sum_le_of_le
        intro t _
        change ‖P t (F (newtonHiddenKeep Z.window.d b t) (P t u))‖ ≤ _
        exact (hP t _).trans ((hFinite _ _).trans (mul_le_mul_of_nonneg_left (hP t u) hL))
      _ = (I.card : ℝ) * (L * ‖u‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard (mul_nonneg hL (norm_nonneg u))
  have hj : (j : ℝ) ≤ r j := by
    have hNat : j ≤ (2 : ℕ)^j := by
      simpa only [Nat.choose_one_right] using Nat.choose_le_two_pow j 1
    change (j : ℝ) ≤ (2 : ℝ)^j
    exact_mod_cast hNat
  have hPrice : 13 * L ≤ (r j)^28 := calc
    _ = 273 * (j : ℝ) * (r j)^24 := by dsimp only [L]; ring
    _ ≤ 273 * r j * (r j)^24 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num))
        (by positivity [radialDyad_pos j])
    _ = 273 * (r j)^25 := by ring
    _ ≤ r j * (r j)^25 := mul_le_mul_of_nonneg_right hLarge (by positivity [radialDyad_pos j])
    _ = (r j)^26 := by ring
    _ ≤ _ := pow_le_pow_right₀ (radialDyad_one_le j) (by norm_num)
  change ‖M ((F (newtonRawKeep Z.window.d b j) - T) (M v))‖ ≤ _
  calc
    _ ≤ ‖F (newtonRawKeep Z.window.d b j) (M v)‖ + ‖T (M v)‖ :=
      (hM _).trans (norm_sub_le _ _)
    _ ≤ L * ‖M v‖ + 12 * (L * ‖M v‖) := add_le_add (hFinite _ _) (hVisible _)
    _ = (13 * L) * ‖M v‖ := by ring
    _ ≤ (r j)^28 * ‖M v‖ := mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hM v) (by positivity [radialDyad_pos j])

/-- The compressed raw-row correction adds at most one dyadic power to the
selected middle-row bound on every finite count sector. -/
theorem broad_middle_masked_operator_price {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c cube 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a) (stage : ℕ → ℕ),
      0 < δ → 0 < a → ∀ᶠ j : ℕ in atTop,
        (∀ v : completedHilbert.E,
          let z := middle c visible stage j v
          ∑ t ∈ Finset.Icc (j - 7) (j + 4),
            outerVisibleCarrierProjection completedSectors c visible t stage z = z) →
        ∀ b n (v : completedHilbert.E), finiteCount (base c) n v →
          ‖middleRow c visible stage (Y.K b) (Y.A true b) j n v‖ ≤ (r j)^29 * ‖v‖ := by
  filter_upwards [broad_middle_operator_price c cube, broad_global_operator_price c cube]
    with j₀ hRaw hGlobal
  intro W η Z visible Ec δ a Y stage hδ ha
  filter_upwards [hRaw Z Y stage, hGlobal Z Y hδ ha,
    radialDyad_tendsto.eventually_ge_atTop (2 : ℝ)] with j hRaw hGlobal hLarge
  intro hSelect b n v hv
  let M := middle c visible stage j
  let Q : Op completedHilbert := (base c).F.energy.P (Iic (c.mass * (16 * r j)))
  let D := Q * Y.A true b n j * Q - Q * Y.A false b n j * Q
  have hProj := middle_project c visible stage j
  have hM := projection_contract (P := M) ⟨hProj.2, hProj.1⟩
  have hQM : Q * M = M := ContinuousLinearMap.ext (middle_energy c visible stage j)
  have hMQ : M * Q = M := by
    have hMAdj : IsSelfAdjoint M := hProj.1
    have hQ : IsSelfAdjoint Q := (base c).F.energy.symm _ measurableSet_Iic
    simpa only [star_mul, hMAdj.star_eq, hQ.star_eq] using congrArg star hQM
  have hSandwich (A : Op completedHilbert) : M * (Q * A * Q) * M = M * A * M := calc
    _ = (M * Q) * A * (Q * M) := by simp only [mul_assoc]
    _ = _ := by rw [hMQ, hQM]
  have hCorrection : M * D * M = M * (Y.A true b n j - Y.A false b n j) * M := by
    simp only [D, mul_sub, sub_mul, hSandwich]
  have hRow :
      middleRow c visible stage (Y.K b) (Y.A true b) j n =
        middleRow c visible stage (Y.K b) (Y.A false b) j n + M * D * M := by
    rw [hCorrection]
    simp only [middleRow, M, mul_sub, sub_mul]
    abel
  have hD : ‖D (M v)‖ ≤ (r j)^28 * ‖M v‖ :=
    hGlobal b n (M v) (middle_count c visible stage j hv)
  have hBound : ‖M (D (M v))‖ ≤ (r j)^28 * ‖v‖ :=
    (hM _).trans (hD.trans (mul_le_mul_of_nonneg_left (hM v)
      (by positivity [radialDyad_pos j])))
  rw [hRow, add_apply]
  change ‖middleRow c visible stage (Y.K b) (Y.A false b) j n v + M (D (M v))‖ ≤ _
  calc
    _ ≤ ‖middleRow c visible stage (Y.K b) (Y.A false b) j n v‖ + ‖M (D (M v))‖ :=
      norm_add_le _ _
    _ ≤ (r j)^28 * ‖v‖ + (r j)^28 * ‖v‖ := add_le_add (hRaw hSelect b n v hv) hBound
    _ = 2 * (r j)^28 * ‖v‖ := by ring
    _ ≤ r j * (r j)^28 * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge
        (by positivity [radialDyad_pos j])) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
