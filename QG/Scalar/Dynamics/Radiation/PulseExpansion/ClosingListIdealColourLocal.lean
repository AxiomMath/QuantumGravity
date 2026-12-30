import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact

/-! Radial localization after the actual rotation, sign and mate projections. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame wickVertexDyadic_restFrame_apply from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private physicalSymmetry_matrix from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private datedGapPower_rotation datedGapPower_sign datedGapPower_mate from QG.Scalar.Scattering.DatedPackets.DatedGapSymmetry
open private idealColourContact_reverse_zero idealColourContact_selfAdjoint from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {N : ℕ} {H : Hilbert}

private theorem idealColourLocal_rotation_norm (g : Rotation) (k : Space3) :
    ‖((wickVertexDyadic_restFrame g).L.symm (nullVec k)).2‖ = ‖k‖ := by
  let A := wickVertexDyadic_restFrame g
  have h := congrArg Prod.fst (A.L.apply_symm_apply (nullVec k))
  change ((wickVertexDyadic_restFrame g).L (A.L.symm (nullVec k))).1 = ‖k‖ at h
  rw [wickVertexDyadic_restFrame_apply] at h
  exact (momentum_time_eq (inverseBoost A) k).symm.trans h

private theorem idealColourLocal_rotation_eqOn (w : SplittingWindows N c) (n : ℕ)
    (r : Rotation) {f f' : Amp} (h : EqOn f f' (idealColourLocalRegion w n)) :
    EqOn (transformAmp (wickVertexDyadic_restFrame r) f)
      (transformAmp (wickVertexDyadic_restFrame r) f') (idealColourLocalRegion w n) := by
  intro k hk
  have hk' : ((wickVertexDyadic_restFrame r).L.symm (nullVec k)).2 ∈ idealColourLocalRegion w n := by
    change ‖((wickVertexDyadic_restFrame r).L.symm (nullVec k)).2‖ ∈ Icc _ _
    rwa [idealColourLocal_rotation_norm]
  funext i
  simp only [transformAmp, h hk']

private theorem idealColourLocal_sign_eqOn (w : SplittingWindows N c) (n : ℕ)
    {f f' : Amp} (h : EqOn f f' (idealColourLocalRegion w n)) :
    EqOn (signAmp f) (signAmp f') (idealColourLocalRegion w n) := by
  intro k hk
  funext i
  simp only [signAmp, h hk]

private theorem idealColourLocal_mate_eqOn (w : SplittingWindows N c) (n : ℕ)
    {f f' : Amp} (h : EqOn f f' (idealColourLocalRegion w n)) :
    EqOn (realMate f) (realMate f') (idealColourLocalRegion w n) := by
  intro k hk
  have hk' : -k ∈ idealColourLocalRegion w n := by
    change ‖-k‖ ∈ Icc _ _
    rwa [norm_neg]
  funext i
  simp only [realMate, h hk']

/-- The two orientations of the physically projected cubic symbol depend
only on the coherent labels on the radial region of the shell. -/
theorem idealColourLocal_symbol_eq
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) (B : Op H)
    (hB : ∀ x y : H.E, ⟪x, B y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
      (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x)))
    {f f' g g' : Amp} (hf : Amplitude f) (hf' : Amplitude f') (hg : Amplitude g) (hg' : Amplitude g')
    (hF : EqOn f f' (idealColourLocalRegion w n)) (hG : EqOn g g' (idealColourLocalRegion w n)) :
    idealColourSymbol S (wickVertexDyadic_physicalSymmetry S B) f g =
      idealColourSymbol S (wickVertexDyadic_physicalSymmetry S B) f' g' := by
  let J := idealColourLocalRegion w n
  let A := wickVertexDyadic_physicalSymmetry S B
  let power := datedGapPower S
  let avg (x y : H.E) : ℂ :=
    ∫ r : Rotation, ⟪(wickVertexDyadic_physicalRotation S r).symm x,
      B ((wickVertexDyadic_physicalRotation S r).symm y)⟫_ℂ ∂rotationHaar
  let signed (x y : H.E) : ℂ := (avg x y + avg (S.sign x) (S.sign y)) / 2
  have hBase {u u' v v' : Amp} (hu : Amplitude u) (hu' : Amplitude u')
      (hv : Amplitude v) (hv' : Amplitude v') (hU : EqOn u u' J) (hV : EqOn v v' J) :
      ⟪power 2 u, B (power 1 v)⟫_ℂ = ⟪power 2 u', B (power 1 v')⟫_ℂ := by
    rw [hB, hB]
    dsimp only [power]
    rw [idealColourContact_reverse_zero P R ρ hρ₀ hρ₁ w S 0 n,
      idealColourContact_reverse_zero P R ρ hρ₀ hρ₁ w S 0 n,
      idealColourLocal_contact_eq P R ρ hρ₀ hρ₁ w S n hu hu' hv hv' hU hV]
  have hAvg {u u' v v' : Amp} (hu : Amplitude u) (hu' : Amplitude u')
      (hv : Amplitude v) (hv' : Amplitude v') (hU : EqOn u u' J) (hV : EqOn v v' J) :
      avg (power 2 u) (power 1 v) = avg (power 2 u') (power 1 v') := by
    apply integral_congr_ae
    apply ae_of_all
    intro r
    dsimp only [power]
    rw [datedGapPower_rotation S r 2 hu, datedGapPower_rotation S r 1 hv,
      datedGapPower_rotation S r 2 hu', datedGapPower_rotation S r 1 hv']
    exact hBase (transform_valid _ hu) (transform_valid _ hu') (transform_valid _ hv) (transform_valid _ hv')
      (idealColourLocal_rotation_eqOn w n r⁻¹ hU) (idealColourLocal_rotation_eqOn w n r⁻¹ hV)
  have hSigned {u u' v v' : Amp} (hu : Amplitude u) (hu' : Amplitude u')
      (hv : Amplitude v) (hv' : Amplitude v') (hU : EqOn u u' J) (hV : EqOn v v' J) :
      signed (power 2 u) (power 1 v) = signed (power 2 u') (power 1 v') := by
    unfold signed
    dsimp only [power]
    rw [datedGapPower_sign S 2 hu, datedGapPower_sign S 1 hv,
      datedGapPower_sign S 2 hu', datedGapPower_sign S 1 hv', hAvg hu hu' hv hv' hU hV,
      hAvg (sign_valid hu) (sign_valid hu') (sign_valid hv) (sign_valid hv')
        (idealColourLocal_sign_eqOn w n hU) (idealColourLocal_sign_eqOn w n hV)]
  have hMatrix (x y : H.E) : ⟪x, A y⟫_ℂ = (signed x y - star (signed (S.mate x) (S.mate y))) / 2 :=
    physicalSymmetry_matrix S B (fun x y => ⟪x, B y⟫_ℂ) (fun _ _ => rfl) x y
  have hUp {u u' v v' : Amp} (hu : Amplitude u) (hu' : Amplitude u')
      (hv : Amplitude v) (hv' : Amplitude v') (hU : EqOn u u' J) (hV : EqOn v v' J) :
      ⟪power 2 u, A (power 1 v)⟫_ℂ = ⟪power 2 u', A (power 1 v')⟫_ℂ := by
    rw [hMatrix, hMatrix, hSigned hu hu' hv hv' hU hV]
    dsimp only [power]
    rw [datedGapPower_mate S 2 hu, datedGapPower_mate S 1 hv,
      datedGapPower_mate S 2 hu', datedGapPower_mate S 1 hv',
      hSigned (mate_valid hu) (mate_valid hu') (mate_valid hv) (mate_valid hv')
        (idealColourLocal_mate_eqOn w n hU) (idealColourLocal_mate_eqOn w n hV)]
  have hA : IsSelfAdjoint A := wickVertexDyadic_physicalSymmetry_selfAdjoint S _
    (idealColourContact_selfAdjoint _ _ _ hB)
  have hSwap (u v : H.E) : ⟪u, A v⟫_ℂ = conj ⟪v, A u⟫_ℂ := by
    rw [inner_conj_symm]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA u v).symm
  change ⟪power 2 f, A (power 1 g)⟫_ℂ + ⟪power 1 f, A (power 2 g)⟫_ℂ =
    ⟪power 2 f', A (power 1 g')⟫_ℂ + ⟪power 1 f', A (power 2 g')⟫_ℂ
  have hDown : ⟪power 1 f, A (power 2 g)⟫_ℂ = ⟪power 1 f', A (power 2 g')⟫_ℂ := by
    rw [hSwap (power 1 f), hSwap (power 1 f'), hUp hg hg' hf hf' hG hF]
  rw [hUp hf hf' hg hg' hF hG, hDown]

/-- The scalar, linear and quadratic translated symbols for a shell are
unchanged when the centre is cut to the original radial region. All external
amplitude labels are retained in the two coherent orientations. -/
theorem idealColourLocal_symbols
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (n : ℕ) (B : Op H)
    (hB : ∀ x y : H.E, ⟪x, B y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
      (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x)))
    {X a b : Amp} (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b) :
    let Z := idealColourLocalCenter w n X
    let A := wickVertexDyadic_physicalSymmetry S B
    idealColourSymbol S A Z Z = idealColourSymbol S A X X ∧
      idealColourLinearSymbol S A Z a b = idealColourLinearSymbol S A X a b ∧
      idealColourQuadraticSymbol S A Z a b = idealColourQuadraticSymbol S A X a b := by
  intro Z A
  let J := idealColourLocalRegion w n
  have hZ := (idealColourLocalCenter_amplitude w n hX).1
  have hZX : EqOn Z X J := fun _ hk => indicator_of_mem hk _
  have hSym {u u' v v' : Amp} (hu : Amplitude u) (hu' : Amplitude u')
      (hv : Amplitude v) (hv' : Amplitude v') (hU : EqOn u u' J) (hV : EqOn v v' J) :
      idealColourSymbol S A u v = idealColourSymbol S A u' v' :=
    idealColourLocal_symbol_eq P R ρ hρ₀ hρ₁ w S n B hB hu hu' hv hv' hU hV
  have hScalar : idealColourSymbol S A Z Z = idealColourSymbol S A X X := hSym hZ hX hZ hX hZX hZX
  have hExpand (t : ℝ) :
      (t : ℂ)^3 * idealColourSymbol S A Z Z + (t : ℂ)^2 * idealColourLinearSymbol S A Z a b +
        (t : ℂ) * idealColourQuadraticSymbol S A Z a b =
      (t : ℂ)^3 * idealColourSymbol S A X X + (t : ℂ)^2 * idealColourLinearSymbol S A X a b +
        (t : ℂ) * idealColourQuadraticSymbol S A X a b := by
    have hTZ : Amplitude (t • Z) := amplitude_smul (t : ℂ) hZ
    have hTX : Amplitude (t • X) := amplitude_smul (t : ℂ) hX
    have hT : EqOn (t • Z) (t • X) J := fun k hk => congrArg ((t : ℂ) • ·) (hZX hk)
    have hTempl (f : Amp) : EqOn (f + t • Z) (f + t • X) J :=
      fun k hk => congrArg (f k + ·) (hT hk)
    have h := hSym (amplitude_add ha hTZ) (amplitude_add ha hTX)
      (amplitude_add hb hTZ) (amplitude_add hb hTX) (hTempl a) (hTempl b)
    change idealColourSymbol S A (a + t • Z) (b + t • Z) =
      idealColourSymbol S A (a + t • X) (b + t • X) at h
    have hSub := congrArg (· - idealColourSymbol S A a b) h
    rw [idealColourSymbol_translate S A hTZ ha hb, idealColourSymbol_translate S A hTX ha hb,
      idealColourSymbol_center_degree S A hZ ha hb, idealColourSymbol_center_degree S A hX ha hb] at hSub
    exact hSub
  have hPlus := hExpand 1
  have hMinus := hExpand (-1)
  rw [hScalar] at hPlus hMinus
  norm_num at hPlus hMinus
  refine ⟨hScalar, ?_, ?_⟩
  · linear_combination (hPlus + hMinus) / 2
  · linear_combination (hPlus - hMinus) / 2

end QG.Scalar.Dynamics.Radiation
