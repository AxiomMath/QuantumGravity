import QG.Scalar.Fields.Probes.Moments.ResponseInitialActiveClock
import QG.Scalar.Fields.Probes.Moments.ResponseInitialInactiveProjection
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPlacement
import QG.Scalar.Integration.Experiments.RegisteredMarkedPlaced
import QG.Scalar.Dynamics.Einstein.MarkedWords.BankSeries

/-! The two active clock columns on the elementary marked carrier. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson QG.Recognition QG.Spectral

namespace QG.Scalar.Fields

open QG.Scalar.Binding QG.Scalar.Microscopic QG.Scalar.Integration
open RadialEmissionBank (factorUnitary physicalLevels physicalLevel_reads)
open MovingShiftGraph (HeadBand kineticBand)
open PhysicalClockFactor (Q block blocks image cosine sine)
open private active_band from QG.Scalar.Integration.Placement.RegisteredPlacedClock
open private reserve_norm from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPlacement
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    {T : PrivateBinding.Table S n}
    {O : RegisteredReserveInputs (.marked T)} (L : Marked.Opening O)
    (P : PrincipalFactors c)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "clock" => L.clock P
set_option quotPrecheck false in
local notation "b" => (PrivateBinding.bind T).map
local notation "V" => P.placement.map
local notation "old" => OccupiedColumn.Reserve.column (OccupiedReserve.marked T)
  O.analyse O.budget O.heads

private theorem marked_second_coverage (j : ℕ) (u : completedHilbert.E) :
    let s := ((clock).defect j).second u
    L.bank.source.level 0 (j, true) s + L.bank.source.level 0 (j, false) s = s := by
  let D := (clock).defect j
  let a := D.admitted u
  let s := D.reserve (D.root u)
  let A := L.bank.source.level 0 (j, true)
  let B := L.bank.source.level 0 (j, false)
  obtain ⟨_, _, hReserve, hAdmitted⟩ := L.heads P j
  have ha : A a = a := DFunLike.congr_fun hAdmitted u
  have hSupport := (BindingCompletion.head_laws D.source D.reserve D.sourceProjection
    (reserve_norm clock j)).1
  have hs : B s = s := by
    change L.bank.source.level 0 (j, false) s = s
    rw [hReserve]
    change D.reserve ((D.reserve.adjoint * D.reserve) (D.root u)) = D.reserve (D.root u)
    rw [D.reserveSource]
    exact DFunLike.congr_fun hSupport (D.root u)
  have hApart (d e : Bool) (hne : d ≠ e) :
      L.bank.source.level 0 (j, d) * L.bank.source.level 0 (j, e) = 0 :=
    L.bank.source.apart (i := (0, (j, d))) (j := (0, (j, e)))
      (fun h => hne (congrArg (Prod.snd ∘ Prod.snd) h))
  have hAs : A s = 0 := by
    have h : A (B s) = 0 := DFunLike.congr_fun (hApart true false (by decide)) s
    rwa [hs] at h
  have hBa : B a = 0 := by
    have h : B (A a) = 0 := DFunLike.congr_fun (hApart false true (by decide)) a
    rwa [ha] at h
  change A (a + s) + B (a + s) = a + s
  rw [map_add, map_add, ha, hs, hAs, hBa, add_zero, zero_add]

private theorem marked_old_active_series :
    ∃ K ≥ (0 : ℝ), ∀ (a : ℕ → completedHilbert.E) (R : ℝ), 0 ≤ R →
      (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖(old j).second (a j)‖)^2 ≤ R^2) →
      ∃ out : completedHilbert.E,
        HasSum (fun j => ((old j).second (a j) : completedHilbert.E)) out ∧
          RegisteredHead.Mixed c out (K * R) := by
  have hF : (X₀).F = completedSectors.fock c.hbar := rfl
  have hτ : τ ≤ 1 / 2 := S.width.2.trans (by norm_num)
  obtain ⟨C, hC, hGraph⟩ := response_old_occupied_column_mixed_price completedSectors hF
    (OccupiedReserve.marked T) O.analyse O.budget O.heads hτ
  obtain ⟨band, N, hBand, hFix, hOverlap⟩ := response_old_occupied_column_carrier
    completedSectors hF (OccupiedReserve.marked T) O.analyse O.budget O.heads
  refine ⟨2 * Real.sqrt N * C, by positivity, ?_⟩
  intro a R hR hSquare
  let t (j : ℕ) := (old j).second (a j)
  let weight (j : ℕ) := C * r j ^ (23/15 : ℝ)
  have hWeight (j : ℕ) : 1 ≤ weight j :=
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow (r_one_le j) (by norm_num))
  have hFinite (I : Finset ℕ) : ∑ j ∈ I, (weight j * ‖t j‖)^2 ≤ (C * R)^2 := by
    calc
      _ = C^2 * ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖t j‖)^2 := by
        simp only [weight, mul_assoc, mul_pow, Finset.mul_sum]
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hSquare I) (sq_nonneg _)
  obtain ⟨ht, z, m, hz, hm, hNorm⟩ := response_retained_moment_series completedSectors
    (hbar := c.hbar) (fun _ => responseOldColumnEnergy c) band hBand (Nat.cast_nonneg N)
    hOverlap t (fun j => hFix j (a j)) weight hWeight
    (summable_of_sum_le (fun j => sq_nonneg _) hFinite) (fun j => hGraph j (a j))
  have hTotal := Real.sqrt_le_sqrt
    (Real.tsum_le_of_sum_le (fun j => sq_nonneg (weight j * ‖t j‖)) hFinite)
  rw [Real.sqrt_sq (mul_nonneg (zero_le_one.trans hC) hR)] at hTotal
  refine ⟨∑' j, t j, ht.hasSum, z, m, hz, hm, hNorm.trans ?_⟩
  rw [mul_assoc (2 * Real.sqrt N) C R]
  exact mul_le_mul_of_nonneg_left hTotal (by positivity)

/-- The entire rotated active projection has both original mixed graph
bounds after undoing occupancy and emission. -/
theorem response_marked_active
    (band : HeadBand X₀ (fun j v => V (O.Q j v)) r)
    (radial : ∀ j v, (EmissionBanks.depthPatch X₀ (true, j) 0).reads v → V v = v)
    (hSeries : ResponseBankSeries L.bank) :
    ∃ K ≥ (0 : ℝ), ∀ v y : completedHilbert.E, Graph ((X₀).F.energy.power (23/15)) v y →
      let u := (b).symm ((V).symm v)
      let uClock := responseClockActive (blocks clock) u
      RegisteredHead.Mixed c
        ((factorUnitary L.bank).symm (O.occupied.map.symm (PhysicalClockFactor.unitary clock uClock)))
        (K * ‖y‖) := by
  let placed := (b).trans V
  let π j := (block clock j).activeProjection
  have hSource : HeadBand X₀ (fun j u => placed (Q clock j u)) r := by
    refine ⟨band.lower, band.upper, band.lower_pos, band.lower_le_upper, ?_⟩
    intro j u
    have hBind : b (O.Q j u) = O.Q j u :=
      RegisteredEmission.Reserve.binding_supported T (O.fixed j u) (O.scalar j u)
    change (X₀).F.energy.P (kineticBand c band.lower band.upper (r j))
      (V (b (O.Q j u))) = V (b (O.Q j u))
    rw [hBind]
    exact band.fixes j u
  have hRadial (j : ℕ) (u : completedHilbert.E) :
      placed ((physicalLevels L.sources true).level 0 j u) =
        (physicalLevels L.sources true).level 0 j u := by
    have hBind : b ((physicalLevels L.sources true).level 0 j u) =
        (physicalLevels L.sources true).level 0 j u :=
      RegisteredEmission.Reserve.binding_radial T L.sources true 0 j u
    change V (b ((physicalLevels L.sources true).level 0 j u)) = _
    rw [hBind]
    exact radial j _ (physicalLevel_reads L.sources true 0 j u)
  have hBand : HeadBand X₀ (fun j u => placed (π j u)) r :=
    active_band clock placed hSource hRadial
  obtain ⟨B, hB, hBudget⟩ := response_initial_placed_projection_square placed π
    (fun j => (block clock j).activeProjection_project) hBand.lower_pos hBand.fixes
    (q := 23/15) (by norm_num)
  obtain ⟨C, hC, hOld⟩ := marked_old_active_series (O := O)
  obtain ⟨D, hD, hBank⟩ := hSeries
  refine ⟨(C + D) * B, by positivity, ?_⟩
  intro v y hy u uClock
  let w (j : ℕ) : completedHilbert.E := (image clock j).adjoint u
  let a (j : ℕ) : completedHilbert.E := cosine clock j u - sine clock j (w j)
  let d (j : ℕ) : completedHilbert.E := sine clock j u + cosine clock j (w j)
  let t (j : ℕ) : completedHilbert.E := (old j).second (a j)
  let s (j : ℕ) : completedHilbert.E := ((clock).defect j).second (d j)
  let R := B * ‖y‖
  have hR : 0 ≤ R := mul_nonneg hB (norm_nonneg _)
  have ha (j : ℕ) : Q clock j (a j) = a j := by
    let M := block clock j
    change M.source (M.cosine u - M.sine (w j)) = _
    have hc : M.source (M.cosine u) = M.cosine u := DFunLike.congr_fun M.source_cosine u
    have hs : M.source (M.sine (w j)) = M.sine (w j) := DFunLike.congr_fun M.source_sine (w j)
    rw [map_sub, hc, hs]
  have hOcc (j : ℕ) : O.occupied.map.symm (a j) = t j :=
    (congrArg O.occupied.map.symm (ha j).symm).trans
      (OccupiedColumn.Reserve.inverse (OccupiedReserve.marked T) O.analyse O.budget O.heads
        O.actions O.covariance O.lateApart j (a j))
  have hNorm (j : ℕ) : ‖t j‖^2 + ‖s j‖^2 = ‖π j u‖^2 := by
    have ht : ‖t j‖ = ‖a j‖ :=
      (congrArg norm (hOcc j).symm).trans (O.occupied.map.symm.norm_map (a j))
    rw [ht]
    exact response_initial_active_clock_norm_sq clock j u
  have hSquare (I : Finset ℕ) :
      ∑ j ∈ I, (r j ^ (23/15 : ℝ))^2 * (‖t j‖^2 + ‖s j‖^2) ≤ R^2 := by
    simp only [hNorm]
    exact hBudget v y hy I
  have ht (I : Finset ℕ) : ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖t j‖)^2 ≤ R^2 := by
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans (hSquare I)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hs (I : Finset ℕ) : ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖s j‖)^2 ≤ R^2 := by
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans (hSquare I)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨outT, htSum, htMixed⟩ := hOld a R hR ht
  obtain ⟨outS, hsSum, hsMixed⟩ :=
    hBank s R hR (fun j => marked_second_coverage L P j (d j)) hs
  let Z : Unitary completedHilbert completedHilbert :=
    ((PhysicalClockFactor.unitary clock).trans O.occupied.map.symm).trans (factorUnitary L.bank).symm
  have hZ (j : ℕ) : Z (π j u) = t j + s j := by
    change (factorUnitary L.bank).symm (O.occupied.map.symm (PhysicalClockFactor.unitary clock
      (Q clock j u + image clock j (w j)))) = t j + s j
    rw [← hOcc]
    exact (PhysicalClockFactor.relative_columns clock j u (w j)).1
  have htSum' : HasSum t outT := htSum
  have hOut : Z uClock = outT + outS :=
    (((response_clock_active_sum (blocks clock) u).map Z Z.continuous).congr_fun
      (fun j => (hZ j).symm)).unique (htSum'.add hsSum)
  change RegisteredHead.Mixed c (Z uClock) _
  rw [hOut]
  have hMixed := htMixed.add hsMixed
  rwa [← add_mul, ← mul_assoc] at hMixed

end QG.Scalar.Fields
