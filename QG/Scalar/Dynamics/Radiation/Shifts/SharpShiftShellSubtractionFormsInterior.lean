import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsPosition
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsMiddle

/-! Both position placements, on the original physical energy windows. -/

noncomputable section

open MeasureTheory Set QG.Spectral
open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (band middle middle_energy middle_project)
open QG.Scalar.Integration.RegisteredNearby (nearTest nearTest_position)
open QG.Canonical.RadialDelay (Bump)

namespace QG.Scalar.Dynamics.Radiation

open private shellSubtractionWeight_borel from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
open private impulseActiveObservable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private active_total_cut_commute from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsAdditive
open private guard guard_count from QG.Scalar.Integration.LocalTests.RegisteredColourInterior
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private colourGuard_event from QG.Scalar.Fields.Newton.Profiles.NewtonColourPosition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1050000

/-- On the incident energy band, both position factors in the interior
commutator can be compressed to the single registered energy cutoff. -/
theorem shell_subtraction_power_position_pair {c : Constants} (visible : ℕ) (stage : ℕ → ℕ)
    (near T : ℕ → Op completedHilbert) (j : ℕ) {d : ℝ} (hd : 0 < d)
    (hScale : d / 4 ≤ 4 * (c.mass * r j)) {J : Set Space3} (hJ : MeasurableSet J) (b : ℝ) (m : ℕ) (x y : completedHilbert.E) :
    let E : Spectrum completedHilbert := (base c).F.energy
    E.P (Icc (d / 4) (4 * d)) x = x → E.P (Icc (d / 4) (4 * d)) y = y →
    let Q := E.P (Icc 0 (64 * (c.mass * r j)))
    let B := Q * near j * Q
    let P := guard c visible stage j
    let G := (impulseActiveEnergy completedSectors c.hbar hJ).bounded (shellSubtractionWeight b m)
    let A := interior c visible stage near T j
    let Z := difference c visible stage T j
    ⟪x, G (A y) - A (G y)⟫_ℂ =
      ⟪P x, G (B (Z (B (P y)))) - B (Z (B (G (P y))))⟫_ℂ := by
  intro E hx hy Q B P G A Z
  let U := 64 * (c.mass * r j)
  let M := middle c visible stage j
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hRadius : 0 < r j := by unfold r; positivity
  have hMself : IsSelfAdjoint M := (middle_project c visible stage j).1
  have hQself : IsSelfAdjoint Q := E.symm _ measurableSet_Icc
  have hMupper (z : completedHilbert.E) : E.P (Iic U) (M z) = M z :=
    boundedEnergy_mono (by dsimp only [U]; nlinarith only [mul_pos hMass hRadius])
      (middle_energy c visible stage j z)
  have hMlower (z : completedHilbert.E) : E.P (Ici 0) (M z) = M z := by
    have hSub : band c j ⊆ Ici (0 : ℝ) := fun _ hz =>
      (show 0 ≤ c.mass * (r j / 16) by positivity).trans hz.1
    have hComm := DFunLike.congr_fun
      (colourGuard_event c visible stage j (I := Ici 0) measurableSet_Ici).eq (E.P (band c j) z)
    change P (E.P (Ici 0) (E.P (band c j) z)) = E.P (Ici 0) (P (E.P (band c j) z)) at hComm
    have hMiddle : M z = P (E.P (band c j) z) := by
      change outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ))
        (E.P (band c j) z) = _
      rw [neg_div]
      rfl
    rw [hMiddle, ← hComm]
    exact congrArg P (outer_projection_of_subset E (I := band c j)
      measurableSet_Icc measurableSet_Ici hSub z)
  have hQM (z : completedHilbert.E) : Q (M z) = M z := by
    change E.P (Icc 0 U) (M z) = M z
    rw [← Ici_inter_Iic, E.inter _ _ measurableSet_Ici measurableSet_Iic]
    change E.P (Ici 0) (E.P (Iic U) (M z)) = M z
    rw [hMupper, hMlower]
  have hMQ (z : completedHilbert.E) : M (Q z) = M z := by
    have hQMOp : Q * M = M := ContinuousLinearMap.ext hQM
    have hMQOp : M * Q = M := by
      simpa only [star_mul, hMself.star_eq, hQself.star_eq] using congrArg star hQMOp
    exact DFunLike.congr_fun hMQOp z
  have hQZ (z : completedHilbert.E) : Q (Z z) = Z z := hQM _
  have hZQ (z : completedHilbert.E) : Z (Q z) = Z z := by
    change M (T j (M (Q z))) = M (T j (M z))
    rw [hMQ]
  have hSub : Icc (d / 4) (4 * d) ⊆ Icc 0 U :=
    Icc_subset_Icc (by positivity) (by dsimp only [U]; linarith only [hScale])
  have hFix (z : completedHilbert.E) (hz : E.P (Icc (d / 4) (4 * d)) z = z) : Q z = z := by
    have h := outer_projection_of_subset E measurableSet_Icc measurableSet_Icc hSub z
    rwa [hz] at h
  have hPfix (z : completedHilbert.E) (hz : Q z = z) : Q (P z) = P z := by
    have h := DFunLike.congr_fun
      (colourGuard_event c visible stage j (I := Icc 0 U) measurableSet_Icc).eq z
    change P (Q z) = Q (P z) at h
    rw [hz] at h
    exact h.symm
  let F := impulseActiveEnergy completedSectors c.hbar hJ
  have hf := shellSubtractionWeight_borel b m
  have hGfix (z : completedHilbert.E) (hz : Q z = z) : Q (G z) = G z := by
    have h := bounded_commutes_of_events F Q
      (fun _ hs => (active_total_cut_commute completedSectors c.hbar hJ hs
        (measurableSet_Icc (a := 0) (b := U))).symm) hf
    exact (DFunLike.congr_fun h.eq z).trans (congrArg G hz)
  obtain ⟨_, hPself, _, _⟩ := newton_colour_guard c visible stage j b
  have hPG : Function.Commute P G := by
    intro z
    have h := bounded_commutes_of_events F P (fun _ hs => shell_commute completedSectors
      (outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ)))
      (impulseActiveObservable c.hbar hJ) (measurableSet_singleton 1) hs) hf
    exact DFunLike.congr_fun h.eq z
  have hGself : G.adjoint = G := (boundedAdj F hf).trans
    (congrArg F.bounded (by ext z; exact Complex.conj_ofReal _))
  have hOnly (a b : completedHilbert.E) (ha : Q a = a) (hb : Q b = b) :
      ⟪a, near j (Z (near j b))⟫_ℂ = ⟪a, B (Z (B b))⟫_ℂ := by
    change _ = ⟪a, Q (near j (Q (Z (Q (near j (Q b))))))⟫_ℂ
    rw [hb, hZQ, hQZ, ← ContinuousLinearMap.adjoint_inner_left Q,
      show Q.adjoint = Q from hQself, ha]
  have hMove (a b : completedHilbert.E) (ha : Q a = a) (hb : Q b = b) :
      ⟪a, A b⟫_ℂ = ⟪P a, B (Z (B (P b)))⟫_ℂ := by
    change ⟪a, P (near j (Z (near j (P b))))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left P, show P.adjoint = P from hPself]
    exact hOnly (P a) (P b) (hPfix a ha) (hPfix b hb)
  have hLeft : ⟪x, G (A y)⟫_ℂ = ⟪P x, G (B (Z (B (P y))))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left G, hGself,
      hMove (G x) y (hGfix x (hFix x hx)) (hFix y hy), hPG x,
      ← ContinuousLinearMap.adjoint_inner_left G, hGself]
  have hRight : ⟪x, A (G y)⟫_ℂ = ⟪P x, B (Z (B (G (P y))))⟫_ℂ := by
    rw [hMove x (G y) (hFix x hx) (hGfix y (hFix y hy)), hPG y]
  rw [inner_sub_right, inner_sub_right, hLeft, hRight]

/-- Pay both nearby insertions with the actual narrow width times the
middle norm. The remaining form is the outside commutator of the middle
difference on the once-tested input. -/
theorem shell_subtraction_power_interior {c : Constants}
    {visible first j : ℕ} {stage : ℕ → ℕ} {T : ℕ → Op completedHilbert}
    (g : Bump) (dist : ℕ → ℝ) (hj : first ≤ j)
    {J : Set Space3} (hJ : MeasurableSet J) (hNear : nearBand c j ⊆ J)
    {w κ : ℝ} (hw : 0 < w) (hSmall : 4*w ≤ 1) (hκ : 0 ≤ κ)
    (b : ℝ) (m : ℕ)
    (hWidth : 24 * (m : ℝ) * w * 2^(m+1) ≤ 1)
    (hTransfer : NewtonPositionTransfer c j (nearTest c g dist j) w)
    (hPrice : 24*w*‖difference c visible stage T j‖ ≤ 1) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G := (impulseActiveEnergy completedSectors c.hbar hJ).bounded (shellSubtractionWeight b m)
    let near := nearTest c g dist
    let Z := difference c visible stage T j
    let A := interior c visible stage near T j
    (∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ‖G (Z v) - Z (G v)‖ ≤ κ * ‖G v‖) →
    ∀ n (x y : completedHilbert.E), finiteCount (base c) n y →
      E.P (Icc (c.mass*r j/4) (4*(c.mass*r j))) x = x →
      E.P (Icc (c.mass*r j/4) (4*(c.mass*r j))) y = y →
      ‖⟪x,G (A y) - A (G y)⟫_ℂ‖ ≤
        (4*κ + 3*((m : ℝ)*2^(m+1))) * (‖x‖ * ‖G y‖) := by
  intro E G near Z A hMid n x y hy hxBand hyBand
  let F := impulseActiveEnergy completedSectors c.hbar hJ
  let Q := E.P (Icc 0 (64 * (c.mass*r j)))
  let B := Q * near j * Q
  let P := guard c visible stage j
  let δ := 24 * (m : ℝ) * w * 2^(m+1)
  have hm : 0 < c.mass := reached_prefix_mass_pos
  have hr : 0 < r j := by unfold r; positivity
  have hD : 0 < c.mass*r j := mul_pos hm hr
  have hScale : c.mass*r j/4 ≤ 4*(c.mass*r j) := by linarith
  obtain ⟨hB, hCount⟩ := newton_colour_position_bound (nearTest_position c g dist first) hj
  obtain ⟨hP, _, hPCount, _⟩ := newton_colour_guard c visible stage j b
  have hPnorm (v : completedHilbert.E) : ‖P v‖ ≤ ‖v‖ :=
    (P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have hPG : Commute P G := bounded_commutes_of_events F P (fun _ hs =>
    shell_commute completedSectors
      (outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ)))
      (impulseActiveObservable c.hbar hJ) (measurableSet_singleton 1) hs)
    (shellSubtractionWeight_borel b m)
  have hG : ‖G (P y)‖ ≤ ‖G y‖ := by
    have he : P (G y) = G (P y) := DFunLike.congr_fun hPG.eq y
    rw [← he]
    exact hPnorm _
  have hCost := newton_colour_sandwich G B Z (P y)
    (show 0 ≤ δ by dsimp [δ]; positivity) hWidth hκ hB le_rfl
    (shell_subtraction_power_near_test g dist hj hJ hNear hw hSmall hTransfer b m)
    (hMid n _ (hCount n _ (hPCount n _ hy)))
  have hPaid : 4*κ + 3*δ*‖Z‖ ≤ 4*κ + 3*((m : ℝ)*2^(m+1)) := by
    apply add_le_add_right
    calc
      _ = (3*((m : ℝ)*2^(m+1))) * (24*w*‖Z‖) := by dsimp [δ]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hPrice
  rw [shell_subtraction_power_position_pair visible stage near T j hD hScale hJ b m x y hxBand hyBand]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hPnorm x) hCost (norm_nonneg _)
    (norm_nonneg _)).trans ?_)
  calc
    _ ≤ ‖x‖ * ((4*κ + 3*((m : ℝ)*2^(m+1))) * ‖G y‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hPaid hG (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
