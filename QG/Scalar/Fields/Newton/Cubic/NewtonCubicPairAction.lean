import QG.Scalar.Fields.SplitStress.LabSplitGram
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPairSymbol
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicStone

/-! The actual product of two ordinary Stone generators on the joint graph. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Removal QG.Spectral QG.Scalar.Measurements.Laboratory
open private coherentInputs coherent_inputs_dense from QG.Boson.Removal.Extension
open private Sectors.inverse_waves from QG.Boson.Scale

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The normal realization plus the coherent vacuum scalar agrees with the
actual ordered product on its graph and retains the bounded commutator. -/
theorem newton_cubic_pair_action {H : Hilbert} (S : Sectors H) (c : Constants) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b : Amp}, Amplitude a → Amplitude b →
      (∀ k, Amplitude (weightAmp (labelWeight k) a)) →
      (∀ k, Amplitude (weightAmp (labelWeight k) b)) →
      ∀ {X Y : Spectrum H}, Stone X (fun t => S.displacement (t • a)) →
      Stone Y (fun t => S.displacement (t • b)) →
      let E := S.jointEnergy c.hbar 1
      let G := graphInverse E
      ∃ T Q : Op H,
        ‖Q‖ ≤ C * normAmp (weightAmp (labelWeight (m+1)) a) *
          normAmp (weightAmp (labelWeight (m+1)) b) ∧
        (∀ v w, Graph Y.operator (G 1 v) w → ∀ u, Graph X.operator w u → T v = u) ∧
        ∀ v, T (G m v) - G m (T v) = G m (Q (G 1 v)) := by
  let E := S.jointEnergy c.hbar 1
  let G := graphInverse E
  have hScale := S.jointScale c.quantum zero_le_one
  have hE : E.nonnegative := hScale.nonnegative
  have hWaves : InverseWaves S (leg c.hbar 1) G := by
    apply Sectors.inverse_waves S hE c.quantum zero_le_one
    intro n v w hv
    exact ((shellEnergy c.hbar 1).spectral_graph S (powerMeas n) v w).mp hv
  obtain ⟨C, hC, hReal⟩ := newton_cubic_pair_symbol S c.quantum.le G (graphInverse_self hE) hWaves m
  refine ⟨C, hC.le, ?_⟩
  intro a b ha hb hwa hwb X Y hX hY
  change ∃ T Q : Op H,
    ‖Q‖ ≤ C * normAmp (weightAmp (labelWeight (m+1)) a) *
      normAmp (weightAmp (labelWeight (m+1)) b) ∧
    (∀ v w, Graph Y.operator (G 1 v) w → ∀ u, Graph X.operator w u → T v = u) ∧
    ∀ v, T (G m v) - G m (T v) = G m (Q (G 1 v))
  obtain ⟨haJoint, haNorm⟩ := newton_joint_label ha (hwa (m+1))
  obtain ⟨hbJoint, hbNorm⟩ := newton_joint_label hb (hwb (m+1))
  obtain ⟨R, _, Q, _, _, hQ, hSymbol, _, hComm⟩ := hReal a b ha hb haJoint hbJoint
  let T := R + pairAmp a b • G 1
  obtain ⟨_, _, hLinear⟩ := ordinary_linear_joint_graph S c.quantum 0
  obtain ⟨TX, _, _, _, _, _, hTX, _, _⟩ :=
    hLinear ha (newton_joint_label ha (hwa 1)).1 hX
  obtain ⟨TY, _, _, _, _, _, hTY, _, _⟩ :=
    hLinear hb (newton_joint_label hb (hwb 1)).1 hY
  have hSym (p q : H.E) : ⟪G 1 p, q⟫_ℂ = ⟪p, G 1 q⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (graphInverse_self hE 1) p q
  have hTotal : Total (fun w : coherentInputs S E => (w : H.E)) := by
    rw [totalSpan, Subtype.range_coe]
    exact coherent_inputs_dense c.quantum hE (hScale.core zero_le_one)
  have hGram : (G 1).comp T = TX.adjoint.comp TY := by
    apply onTotal hTotal
    rintro ⟨v, q, hq⟩
    apply eqByTotal hTotal
    rintro ⟨w, p, hp⟩
    change G 1 v = S.expVec (configuration q) at hq
    change G 1 w = S.expVec (configuration p) at hp
    have hColX : Graph X.operator (S.expVec (configuration p)) (TX w) := by
      rw [← hp]
      exact hTX w
    have hColY : Graph Y.operator (S.expVec (configuration q)) (TY v) := by
      rw [← hq]
      exact hTY v
    simp only [ContinuousLinearMap.comp_apply]
    rw [← hSym w (T v), TX.adjoint_inner_right, hp,
      labSplitGram S ha hb (config_valid p) (config_valid q) hX hY hColX hColY]
    change ⟪S.expVec (configuration p), R v + pairAmp a b • G 1 v⟫_ℂ = _
    rw [inner_add_right, inner_smul_right, hSymbol p q v hq, hq,
      S.coherent_pair (config_valid p) (config_valid q)]
    dsimp only
    rw [mul_mul_mul_comm, neg_mul_neg, Complex.I_mul_I]
    ring
  have hXSym : X.operator.IsFormalAdjoint X.operator :=
    symmetricOfSelfAdjoint (X.real id measurable_id)
  refine ⟨T, Q, hQ.trans ?_, ?_, ?_⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_left haNorm hC.le) hbNorm
      (Real.sqrt_nonneg _) (mul_nonneg hC.le (Real.sqrt_nonneg _))
  · intro v w hYv u hXu
    have hRead : G 1 (T v) = G 1 u := by
      apply ext_inner_left ℂ
      intro p
      calc
        ⟪p, G 1 (T v)⟫_ℂ = ⟪TX p, TY v⟫_ℂ := by
          change ⟪p, ((G 1).comp T) v⟫_ℂ = _
          rw [hGram, ContinuousLinearMap.comp_apply, TX.adjoint_inner_right]
        _ = ⟪G 1 p, u⟫_ℂ := by
          rw [graphUnique (hTY v) hYv]
          exact symmetricPair hXSym (hTX p) hXu
        _ = ⟪p, G 1 u⟫_ℂ := hSym p u
    exact graphUnique ((graphInverse_iff hE 1 _ _).mpr rfl)
      ((graphInverse_iff hE 1 _ _).mpr hRead)
  · intro v
    have hInvComm : G 1 (G m v) = G m (G 1 v) := by
      change graphInverse E 1 (graphInverse E m v) = graphInverse E m (graphInverse E 1 v)
      rw [← graphInverse_add hE 1 m, ← graphInverse_add hE m 1, Nat.add_comm 1 m]
    simpa only [T, add_apply, smul_apply, map_add,
      map_smul, hInvComm, add_sub_add_right_eq_sub] using hComm v

end QG.Scalar.Fields
