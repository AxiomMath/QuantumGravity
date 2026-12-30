import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFar
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadDifference
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadShellPrice
import QG.Scalar.Fields.Newton.Profiles.NewtonColourCarrierPrice

/-! A finite carrier correction and its count-independent polynomial bound. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice ramp profile profile_spec profile_edges)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open private radialDyad_pos radialDyad_one_le radialDyad_tendsto
  from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- Only the retained shells in the first `21 * j` indices differ from
the same two-sided carrier cutoff on the entire middle energy window. -/
theorem broad_global_carrier_identity
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ (P : Op completedHilbert), NewtonColourMask c P →
      (∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        ((newtonColourExclusion c W Ec (r j)).value n k : ℂ) • completedSectors.wave n v k) →
      let D := c.mass * (16 * r j)
      let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
      let S := Z.window.datedShell completedSectors (Y.U D)
      ∀ b n (v : completedHilbert.E), finiteCount (base c) n v →
        let I := (Finset.range (21 * j)).filter (newtonRawKeep Z.window.d b j)
        (Q * Y.A true b n j * Q) v = (P * (Q * Y.A false b n j * Q) * P) v +
          (∑ i ∈ I, Y.mask j i * S i * Y.mask j i) v - P ((∑ i ∈ I, S i) (P v)) := by
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).comp radialDyad_tendsto
  filter_upwards [radialDyad_tendsto.eventually (broad_far_shell_op Y hδ ha),
    hGrow.eventually_ge_atTop (c.mass * 16)] with j hFar hLarge
  intro P hP hWave D Q S b n v hv I
  have hD : 0 ≤ D := mul_nonneg (mass_pos c).le (by positivity [radialDyad_pos j])
  have hCap : D ≤ (r j)^(201/200 : ℝ) := calc
    _ = (c.mass * 16) * r j := by dsimp only [D]; ring
    _ ≤ (r j)^(1/200 : ℝ) * r j := mul_le_mul_of_nonneg_right hLarge (radialDyad_pos j).le
    _ = (r j)^(1/200 : ℝ) * (r j)^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add (radialDyad_pos j)]; norm_num
  refine broad_newton_difference Y hD j b P hP I
    (fun i hi => (Finset.mem_filter.mp hi).2) n v hv ?_
  intro i hi hNot
  have hiLarge : 21 * j ≤ i := by
    by_contra! h
    exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hi⟩)
  have hRadius : (r j)^(102/100 : ℝ) ≤ r (Z.window.d + i) := calc
    _ ≤ (r j)^21 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (radialDyad_one_le j) (by norm_num)
    _ ≤ _ := by
      unfold r
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact DFunLike.congr_fun (hFar j P hP hWave hD hCap i hRadius) v

/-- The compressed masked and unmasked Newton rows differ on every
finite-count input by at most `(r j)^28` times the input norm. -/
theorem broad_global_operator_price {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c cube 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a), 0 < δ → 0 < a →
      ∀ᶠ j : ℕ in atTop, ∀ b n (v : completedHilbert.E), finiteCount (base c) n v →
        let Q : Op completedHilbert := (base c).F.energy.P (Iic (c.mass * (16 * r j)))
        ‖(Q * Y.A true b n j * Q - Q * Y.A false b n j * Q) v‖ ≤ (r j)^28 * ‖v‖ := by
  filter_upwards [broad_shell_operator_price cube c (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2] with j₀ hShell
  intro W η Z visible Ec δ a Y hδ ha
  filter_upwards [hShell Z.scheduled Z.start Y.windows, broad_global_carrier_identity Y hδ ha,
    radialDyad_tendsto.eventually_ge_atTop (16430 : ℝ)] with j hShell hIdentity hLarge
  intro b n v hv Q
  let D := c.mass * (16 * r j)
  let S := Z.window.datedShell completedSectors (Y.U D)
  let I := (Finset.range (21 * j)).filter (newtonRawKeep Z.window.d b j)
  let k := ⌊(16 * r j)^3⌋₊
  let A := Q * Y.A false b n j * Q
  let G := Q * Y.A true b n j * Q
  obtain ⟨P, hP, hWave⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W Ec (r j)) (newtonColourExclusion_isometry c W Ec (r j))
  let T := ∑ i ∈ I, Y.mask j i * S i * Y.mask j i
  let F := ∑ i ∈ I, S i
  have hExact : G v = (P * A * P) v + T v - P (F (P v)) :=
    hIdentity P hP hWave b n v hv
  have hCarrier : ‖(P * A * P - A) v‖ ≤ (4 * ((k : ℝ) + 1)) * ‖v‖ :=
    newton_colour_carrier_price c D P hP k (fun m => Y.A false b m j)
      (Y.unmasked b j).symmetric (Y.unmasked b j).step
      (newtonColourExclusion_count c W Ec (r j) P hWave) n v hv
  let L := (I.card : ℝ) * (r j)^24
  have hL : 0 ≤ L := by dsimp only [L]; positivity [radialDyad_pos j]
  have hApplied (i : ℕ) (hi : i ∈ I) (u : completedHilbert.E) :
      ‖S i u‖ ≤ (r j)^24 * ‖u‖ :=
    (S i).le_of_opNorm_le (hShell i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) u
  have hFinite (B : ℕ → Op completedHilbert) (u : completedHilbert.E)
      (hB : ∀ i ∈ I, ‖B i u‖ ≤ (r j)^24 * ‖u‖) :
      ‖(∑ i ∈ I, B i) u‖ ≤ L * ‖u‖ := by
    rw [sum_apply]
    calc
      _ ≤ ∑ _i ∈ I, (r j)^24 * ‖u‖ := norm_sum_le_of_le _ hB
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [L]; ring
  have hT : ‖T v‖ ≤ L * ‖v‖ := by
    apply hFinite
    intro i hi
    let B := Y.mask j i
    have hB := (Y.masks j i).contract
    change ‖B (S i (B v))‖ ≤ _
    exact (hB _).trans ((hApplied i hi (B v)).trans
      (mul_le_mul_of_nonneg_left (hB v) (by positivity [radialDyad_pos j])))
  have hF : ‖P (F (P v))‖ ≤ L * ‖v‖ :=
    (hP.contract _).trans ((hFinite S (P v) (fun i hi => hApplied i hi (P v))).trans
      (mul_le_mul_of_nonneg_left (hP.contract v) hL))
  have hCount : (k : ℝ) + 1 ≤ 4097 * (r j)^3 := by
    have hFloor : (k : ℝ) ≤ (16 * r j)^3 := Nat.floor_le (by positivity [radialDyad_pos j])
    have hOne : 1 ≤ (r j)^3 := one_le_pow₀ (radialDyad_one_le j)
    nlinarith only [hFloor, hOne]
  have hj : (j : ℝ) ≤ r j := by
    have hNat : j ≤ (2 : ℕ)^j := by
      simpa only [Nat.choose_one_right] using Nat.choose_le_two_pow j 1
    change (j : ℝ) ≤ (2 : ℝ)^j
    exact_mod_cast hNat
  have hCard : (I.card : ℝ) ≤ 21 * r j := by
    have hI : I.card ≤ 21 * j :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
    exact (by exact_mod_cast hI : (I.card : ℝ) ≤ 21 * (j : ℝ)).trans (by gcongr)
  have hBudget : 4 * ((k : ℝ) + 1) + 2 * L ≤ (r j)^28 := calc
    _ ≤ 4 * (4097 * (r j)^3) + 2 * ((21 * r j) * (r j)^24) :=
      add_le_add (mul_le_mul_of_nonneg_left hCount (by norm_num))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hCard (by positivity [radialDyad_pos j])) (by norm_num))
    _ ≤ 4 * (4097 * (r j)^25) + 2 * ((21 * r j) * (r j)^24) := by
      have hPow : (r j)^3 ≤ (r j)^25 :=
        pow_le_pow_right₀ (radialDyad_one_le j) (by norm_num)
      gcongr
    _ = 16430 * (r j)^25 := by ring
    _ ≤ r j * (r j)^25 := mul_le_mul_of_nonneg_right hLarge (by positivity [radialDyad_pos j])
    _ = (r j)^26 := by ring
    _ ≤ _ := pow_le_pow_right₀ (radialDyad_one_le j) (by norm_num)
  have hSplit : (G - A) v = (P * A * P - A) v + T v - P (F (P v)) := by
    simp only [sub_apply]
    rw [hExact]
    abel
  change ‖(G - A) v‖ ≤ _
  rw [hSplit]
  calc
    _ ≤ (‖(P * A * P - A) v‖ + ‖T v‖) + ‖P (F (P v))‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((4 * ((k : ℝ) + 1)) * ‖v‖ + L * ‖v‖) + L * ‖v‖ :=
      add_le_add (add_le_add hCarrier hT) hF
    _ = (4 * ((k : ℝ) + 1) + 2 * L) * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBudget (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
