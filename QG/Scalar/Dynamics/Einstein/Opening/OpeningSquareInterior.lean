import QG.Scalar.Fields.Newton.Profiles.NewtonColourInterior
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquarePosition

/-! The capped full square in the two tested placements of the opening colour. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (Position interior difference)
open QG.Scalar.Integration.RegisteredSubtraction (band middle middle_energy middle_project)
open QG.Scalar.Integration.RegisteredNearby (nearTest nearTest_position)
open Canonical.RadialDelay (Bump)
open private guard from QG.Scalar.Integration.LocalTests.RegisteredColourInterior
open private colourGuard_event from QG.Scalar.Fields.Newton.Profiles.NewtonColourPosition
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- Strict square-energy transfer of the position test with the registered energy compression. -/
def OpeningSquarePositionTransfer (c : Constants) (j : ℕ)
    (near : Op completedHilbert) (w : ℝ) : Prop :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let Q := E.P (Icc 0 (64 * (c.mass * r j)))
  let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
  let B := Q * near * Q
  ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
    (∀ x ∈ s, ∀ y ∈ t, w ≤ |x - y|) → (Sq.P s).comp (B.comp (Sq.P t)) = 0

private theorem opening_square_clip (c : Constants) {D : ℝ} (hD : 0 ≤ D)
    (v : completedHilbert.E) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let Q := E.P (Icc 0 D)
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    Sq.P (Icc 0 (D^2)) (Q v) = Q v := by
  intro E Q Sq
  let S := relativeEntry_countSquareEnergy c.hbar
  apply completedSectors.ext
  intro n
  filter_upwards [S.spectral_event completedSectors (Icc 0 (D^2)) measurableSet_Icc n (Q v),
    energy_wave (base c) (E := Icc 0 D) measurableSet_Icc n v] with k hSq hQ
  change completedSectors.wave n (Q v) k = _ at hQ
  rw [hSq, hQ]
  by_cases hk : (freeTotal c.hbar k).1 ∈ Icc 0 D
  · have hE := hk.2
    rw [freeTotal_time] at hE
    have hLeg (i : Fin n) : 0 ≤ c.hbar * ‖k i‖ := mul_nonneg c.quantum.le (norm_nonneg _)
    have hSqMem : S.value n k ∈ Icc 0 (D^2) := by
      change (0 ≤ ∑ i : Fin n, (c.hbar * ‖k i‖)^2) ∧
        (∑ i : Fin n, (c.hbar * ‖k i‖)^2) ≤ D^2
      exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,
        (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hLeg i).trans
          ((sq_le_sq₀ (Finset.sum_nonneg fun i _ => hLeg i) hD).mpr hE)⟩
    simp only [ite_eq_left hk, ite_eq_left hSqMem]
  · simp only [ite_eq_right hk, ite_self]

/-- The square-exponential commutator of the compressed position test is
controlled by the transfer width times the exponent, uniformly in the cap. -/
theorem opening_square_position_commutator {c : Constants} {first j : ℕ}
    {near : ℕ → Op completedHilbert} (hNear : Position c first near) (hj : first ≤ j)
    {R θ w : ℝ} (hθ : 0 ≤ θ) (hw : 0 < w) (hSmall : 24 * θ * w ≤ 1)
    (hTransfer : OpeningSquarePositionTransfer c j (near j) w) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let Q := E.P (Icc 0 (64 * (c.mass * r j)))
    let B := Q * near j * Q
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    let G := Sq.bounded (closingColourExpSymbol R θ)
    ∀ v : completedHilbert.E, ‖G (B v) - B (G v)‖ ≤ 24 * θ * w * ‖G v‖ := by
  intro E Q B Sq G v
  rcases eq_or_lt_of_le hθ with hZero | hPos
  · have hG (u : completedHilbert.E) : G u = u := by
      change Sq.bounded (closingColourExpSymbol R θ) u = u
      rw [show closingColourExpSymbol R θ = 1 by
        funext x
        simp only [← hZero, closingColourExpSymbol, zero_mul, Real.exp_zero,
          Complex.ofReal_one, Pi.one_apply]]
      exact boundedOne Sq u
    rw [hG, hG, sub_self, norm_zero, ← hZero]
    simp
  let D := 64 * (c.mass * r j)
  have hD : 0 ≤ D := by
    have hMass : 0 < c.mass := reached_prefix_mass_pos
    dsimp only [D]
    unfold r
    positivity
  let f (x : ℝ) := θ * x
  have hf : Measurable f := measurable_const.mul measurable_id
  let F : Spectrum completedHilbert := (marginal Sq hf).spectral
  have hPre : f ⁻¹' Icc 0 (θ * D^2) = Icc 0 (D^2) := by
    ext x
    change (0 ≤ θ * x ∧ θ * x ≤ θ * D^2) ↔ (0 ≤ x ∧ x ≤ D^2)
    rw [mul_nonneg_iff_of_pos_left hPos, mul_le_mul_iff_right₀ hPos]
  let P := Sq.P (Icc 0 (D^2))
  have hF : F.P (Icc 0 (θ * D^2)) = P := by
    change Sq.P (f ⁻¹' Icc 0 (θ * D^2)) = P
    rw [hPre]
  have hPQ : P * Q = Q := ContinuousLinearMap.ext (opening_square_clip c hD)
  have hQP : Q * P = Q := by
    have hQs : star Q = Q := (E.symm _ measurableSet_Icc).star_eq
    have hPs : star P = P := (Sq.symm _ measurableSet_Icc).star_eq
    simpa only [star_mul, hQs, hPs] using congrArg star hPQ
  have hSupport : (F.P (Icc 0 (θ * D^2))).comp (B.comp (F.P (Icc 0 (θ * D^2)))) = B := by
    rw [hF]
    change P * ((Q * near j * Q) * P) = Q * near j * Q
    calc
      _ = (P * Q) * near j * (Q * P) := by noncomm_ring
      _ = _ := by rw [hPQ, hQP]
  have hSpread {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hSep : ∀ x ∈ s, ∀ y ∈ t, θ*w ≤ |x-y|) :
      (F.P s).comp (B.comp (F.P t)) = 0 := by
    change (Sq.P (f ⁻¹' s)).comp (B.comp (Sq.P (f ⁻¹' t))) = 0
    apply hTransfer (hf hs) (hf ht)
    intro x hx y hy
    have h := hSep (f x) hx (f y) hy
    dsimp only [f] at h
    rw [← mul_sub, abs_mul, abs_of_nonneg hθ] at h
    exact le_of_mul_le_mul_left h hPos
  have hG : F.bounded (closingColourExpSymbol (θ * R) 1) = G := by
    change (marginal Sq hf).spectral.bounded (closingColourExpSymbol (θ * R) 1) =
      Sq.bounded (closingColourExpSymbol R θ)
    rw [marginalBounded Sq hf (closingColourExpSymbol_borel _ zero_le_one)]
    congr 1
    funext x
    simp only [Function.comp_apply, f, closingColourExpSymbol, one_mul,
      mul_min_of_nonneg _ _ hθ]
  have hWidth : 2 * (θ*w) ≤ 1 := by
    nlinarith only [hSmall, mul_nonneg hθ hw.le]
  have h := newton_colour_transfer F B (mul_nonneg hθ (sq_nonneg D))
    (mul_pos hPos hw) hWidth (newton_colour_position_bound hNear hj).1
    hSupport hSpread (θ * R) v
  dsimp only at h
  rw [hG] at h
  exact h.trans_eq (by ring)

private theorem opening_square_guard_commute (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (j : ℕ) {R θ : ℝ} (hθ : 0 ≤ θ) :
    let P := guard c visible stage j
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    Function.Commute P (Sq.bounded (closingColourExpSymbol R θ)) := by
  intro P Sq z
  exact DFunLike.congr_fun (bounded_commutes_of_events Sq P (fun _ hs =>
    shell_commute completedSectors
      (outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ)))
      (relativeEntry_countSquareEnergy c.hbar) (measurableSet_singleton 1) hs)
    (closingColourExpSymbol_borel R hθ)).eq z

private theorem opening_square_position_pair {c : Constants} (visible : ℕ) (stage : ℕ → ℕ)
    (near T : ℕ → Op completedHilbert) (j : ℕ) {d : ℝ} (hd : 0 < d)
    (hScale : d / 4 ≤ 4 * (c.mass * r j)) {R θ : ℝ} (hθ : 0 ≤ θ) (x y : completedHilbert.E) :
    let E : Spectrum completedHilbert := (base c).F.energy
    E.P (Icc (d / 4) (4 * d)) x = x → E.P (Icc (d / 4) (4 * d)) y = y →
    let Q := E.P (Icc 0 (64 * (c.mass * r j)))
    let B := Q * near j * Q
    let P := guard c visible stage j
    let G := ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).bounded
      (closingColourExpSymbol R θ)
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
  let S := relativeEntry_countSquareEnergy c.hbar
  let Sq := S.spectral completedSectors
  have hSymbol := closingColourExpSymbol_borel R hθ
  have hGfix (z : completedHilbert.E) (hz : Q z = z) : Q (G z) = G z := by
    have hc := wickVertexDyadic_energyShell_commute completedSectors c.hbar S hSymbol
      (indBB (measurableSet_Icc (a := 0) (b := U))) z
    rw [boundedInd _ measurableSet_Icc] at hc
    exact hc.symm.trans (congrArg G hz)
  obtain ⟨_, hPself, _, _⟩ := newton_colour_guard c visible stage j R
  have hPG : Function.Commute P G := opening_square_guard_commute c visible stage j hθ
  have hGself : G.adjoint = G := (boundedAdj Sq hSymbol).trans
    (congrArg Sq.bounded (by ext z; exact Complex.conj_ofReal _))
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

/-- The two registered position tests and the middle commutator yield
the square-exponential interior form on the original energy windows. -/
theorem opening_square_interior {c : Constants} {visible first j : ℕ} {stage : ℕ → ℕ}
    {near T : ℕ → Op completedHilbert} {d R θ κ w : ℝ}
    (hNear : Position c first near) (hj : first ≤ j) (hd : 0 < d)
    (hScale : d / 4 ≤ 4 * (c.mass * r j)) (_hR : 0 ≤ R) (hθ : 0 ≤ θ) (hκ : 1 ≤ κ)
    (hw : 0 < w) (hSmall : 24 * θ * w ≤ 1)
    (hPrice : 24 * θ * w * ‖difference c visible stage T j‖ ≤ 1)
    (hTransfer : OpeningSquarePositionTransfer c j (near j) w) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    let G := Sq.bounded (closingColourExpSymbol R θ)
    let Z := difference c visible stage T j
    let U := interior c visible stage near T j
    (∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ‖G (Z v) - Z (G v)‖ ≤ 2 * κ * ‖G v‖) →
    ∀ n (x y : completedHilbert.E), finiteCount (base c) n x → finiteCount (base c) n y →
      E.P (Icc (d/4) (4*d)) x = x → E.P (Icc (d/4) (4*d)) y = y →
      ‖⟪x, G (U y) - U (G y)⟫_ℂ‖ ≤ 11 * κ * (‖x‖ * ‖G y‖) := by
  intro E Sq G Z U hMid n x y _ hy hxB hyB
  let Q := E.P (Icc 0 (64 * (c.mass * r j)))
  let B := Q * near j * Q
  let P := guard c visible stage j
  obtain ⟨hP, _, hpN, _⟩ := newton_colour_guard c visible stage j R
  obtain ⟨hB, hbN⟩ := newton_colour_position_bound hNear hj
  have hPnorm (v : completedHilbert.E) : ‖P v‖ ≤ ‖v‖ :=
    (P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have hκ₀ := zero_le_one.trans hκ
  have hCost := newton_colour_sandwich G B Z (P y)
    (by positivity : 0 ≤ 24 * θ * w) hSmall
    (by positivity : 0 ≤ 2 * κ) hB le_rfl
    (opening_square_position_commutator hNear hj (R := R) hθ hw hSmall hTransfer)
    (hMid n _ (hbN n _ (hpN n _ hy)))
  have hPaid : 4 * (2 * κ) + 3 * (24 * θ * w) * ‖Z‖ ≤ 11 * κ := by
    change 24 * θ * w * ‖Z‖ ≤ 1 at hPrice
    linarith only [hPrice, hκ]
  have hG : ‖G (P y)‖ ≤ ‖G y‖ := by
    have h : P (G y) = G (P y) := opening_square_guard_commute c visible stage j hθ y
    rw [← h]
    exact hPnorm _
  rw [opening_square_position_pair visible stage near T j hd hScale hθ x y hxB hyB]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hPnorm x) hCost
    (norm_nonneg _) (norm_nonneg _)).trans ?_)
  calc
    _ ≤ ‖x‖ * (11 * κ * ‖G y‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hPaid hG (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

/-- A single eventual distance choice supplies the position commutator
for every vector at the chosen positive square-transfer width. -/
theorem opening_square_nearTest_commutator (c : Constants) (g : Bump) (j : ℕ)
    {R θ w : ℝ} (hθ : 0 ≤ θ) (hw : 0 < w) (hSmall : 24 * θ * w ≤ 1) :
    ∀ᶠ D : ℝ in atTop,
      let E : Spectrum completedHilbert := (base c).F.energy
      let Q := E.P (Icc 0 (64 * (c.mass * r j)))
      let B := Q * nearTest c g (fun _ => D) j * Q
      let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
      let G := Sq.bounded (closingColourExpSymbol R θ)
      ∀ v : completedHilbert.E, ‖G (B v) - B (G v)‖ ≤ 24 * θ * w * ‖G v‖ := by
  filter_upwards [opening_square_position c g j hw] with D hD
  exact opening_square_position_commutator (nearTest_position c g (fun _ => D) j)
    (le_refl j) hθ hw hSmall hD

end QG.Scalar.Dynamics.Einstein
