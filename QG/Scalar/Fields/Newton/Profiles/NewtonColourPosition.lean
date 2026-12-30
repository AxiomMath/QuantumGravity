import QG.Scalar.Fields.Newton.Profiles.NewtonColourTransfer
import QG.Scalar.Integration.LocalTests.RegisteredMiddleCut
import QG.Scalar.Integration.LocalTests.RegisteredColourInterior

/-! The compressed position tests in the registered interior colour. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (Position interior difference)
open QG.Scalar.Integration.RegisteredSubtraction (band middle middle_energy middle_project)
open private guard guard_count from QG.Scalar.Integration.LocalTests.RegisteredColourInterior
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

set_option autoImplicit false

/-- The energy-compressed position test is a contraction and preserves every finite count. -/
theorem newton_colour_position_bound {c : Constants} {first j : ℕ}
    {near : ℕ → Op completedHilbert} (hNear : Position c first near) (hj : first ≤ j) :
    let Q : Op completedHilbert := (base c).F.energy.P (Icc 0 (64 * (c.mass * r j)))
    let B := Q * near j * Q
    ‖B‖ ≤ 1 ∧ ∀ (n : ℕ) (v : completedHilbert.E),
      finiteCount (base c) n v → finiteCount (base c) n (B v) := by
  intro Q B
  have hQ (v : completedHilbert.E) : ‖Q v‖ ≤ ‖v‖ :=
    (fromSpectral (base c).F.energy).toEvents.contract measurableSet_Icc v
  refine ⟨B.opNorm_le_bound zero_le_one ?_, ?_⟩
  · intro v
    rw [one_mul]
    exact (hQ _).trans ((hNear.contract j hj _).trans (hQ v))
  · intro n v hv
    exact outer_energy_project_finiteCount measurableSet_Icc
      (hNear.count j hj n _ (outer_energy_project_finiteCount measurableSet_Icc hv))

/-- The compressed position factor has the relative exponential commutator
bound at the registered transfer width and at any exponential clip. -/
theorem newton_colour_position_commutator {c : Constants} {first j : ℕ}
    {near : ℕ → Op completedHilbert} (hNear : Position c first near) (hj : first ≤ j)
    {w : ℝ} (hw : 0 < w) (hSmall : 24 * w ≤ 1) (D : ℝ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let Q := E.P (Icc 0 (64 * (c.mass * r j)))
    let B := Q * near j * Q
    (∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, ∀ y ∈ t, w ≤ |x - y|) → (E.P s).comp (B.comp (E.P t)) = 0) →
    ∀ v : completedHilbert.E, let G := E.bounded (closingColourExpSymbol D 1)
      ‖G (B v) - B (G v)‖ ≤ 24 * w * ‖G v‖ := by
  intro E Q B hTransfer v
  have hQ (z : completedHilbert.E) : Q (Q z) = Q z :=
    outer_projection_of_subset E measurableSet_Icc measurableSet_Icc Subset.rfl z
  have hB : Q.comp (B.comp Q) = B := by
    apply ContinuousLinearMap.ext
    intro z
    change Q (Q (near j (Q (Q z)))) = Q (near j (Q z))
    simp only [hQ]
  have hCap : 0 ≤ 64 * (c.mass * r j) := by
    have hm : 0 < c.mass := reached_prefix_mass_pos
    unfold r
    positivity
  exact newton_colour_transfer E B hCap hw (by linarith only [hSmall, hw])
    (newton_colour_position_bound hNear hj).1 hB hTransfer D v

private theorem colourGuard_event (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    Commute (guard c visible stage j) ((base c).F.energy.P I) := by
  rw [(base c).F.totalEnergy I hI]
  exact shell_commute completedSectors (outerSubtractionObservable c visible (r j)
    ((stage j : ℝ)^(-(3/4) : ℝ))) (ShellObservable.charge c.hbar)
    (measurableSet_singleton 1) (measurable_fst hI)

/-- The outer subtraction guard is a self-adjoint contraction that commutes
with the clipped exponential and preserves each finite count bound. -/
theorem newton_colour_guard (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ) (D : ℝ) :
    let P := guard c visible stage j
    let G : Op completedHilbert := (base c).F.energy.bounded (closingColourExpSymbol D 1)
    ‖P‖ ≤ 1 ∧ IsSelfAdjoint P ∧
      (∀ (n : ℕ) (v : completedHilbert.E), finiteCount (base c) n v →
        finiteCount (base c) n (P v)) ∧ Function.Commute P G := by
  intro P G
  let A := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
  have hEvent : P = (A.spectral completedSectors).P {1} := rfl
  refine ⟨P.opNorm_le_bound zero_le_one ?_, ?_, fun _ _ => guard_count c visible stage j, ?_⟩
  · intro v
    rw [hEvent, one_mul]
    exact (fromSpectral (A.spectral completedSectors)).toEvents.contract (measurableSet_singleton 1) v
  · rw [hEvent]
    exact (A.spectral completedSectors).symm _ (measurableSet_singleton 1)
  · intro v
    exact DFunLike.congr_fun (bounded_commutes_of_events (base c).F.energy P
      (fun _ hI => colourGuard_event c visible stage j hI)
      (closingColourExpSymbol_borel D zero_le_one)).eq v

/-- On the incident energy band, both position factors in the interior
commutator can be compressed to the single registered energy cutoff. -/
theorem newton_colour_position_pair {c : Constants} (visible : ℕ) (stage : ℕ → ℕ)
    (near T : ℕ → Op completedHilbert) (j : ℕ) {d : ℝ} (hd : 0 < d)
    (hScale : d / 4 ≤ 4 * (c.mass * r j)) (D : ℝ) (x y : completedHilbert.E) :
    let E : Spectrum completedHilbert := (base c).F.energy
    E.P (Icc (d / 4) (4 * d)) x = x → E.P (Icc (d / 4) (4 * d)) y = y →
    let Q := E.P (Icc 0 (64 * (c.mass * r j)))
    let B := Q * near j * Q
    let P := guard c visible stage j
    let G := E.bounded (closingColourExpSymbol D 1)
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
  have hGfix (z : completedHilbert.E) (hz : Q z = z) : Q (G z) = G z := by
    exact (wickVertexDyadic_event_multiplier E measurableSet_Icc
      (closingColourExpSymbol_borel D zero_le_one) z).trans (congrArg G hz)
  obtain ⟨_, hPself, _, hComm⟩ := newton_colour_guard c visible stage j D
  have hPG : Function.Commute P G := hComm
  have hGself : G.adjoint = G := (boundedAdj E (closingColourExpSymbol_borel D zero_le_one)).trans
    (congrArg E.bounded (by ext z; exact Complex.conj_ofReal _))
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

end QG.Scalar.Fields
