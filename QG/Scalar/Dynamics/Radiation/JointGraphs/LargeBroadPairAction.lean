import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPairForm
import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadPairSymbol

/-! The ordered pair action and imaginary form estimates on the free-energy graph. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition Removal QG.Spectral QG.Scalar.Measurements.Laboratory
open private coherentInputs coherent_inputs_dense from QG.Boson.Removal.Extension
open private Sectors.inverse_waves from QG.Boson.Scale
open private cubic_pair_power_pairing from QG.Scalar.Fields.Newton.Cubic.NewtonCubicPairForm

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The normal realization plus the coherent vacuum scalar agrees with the
actual ordered product on its graph and retains the bounded commutator. -/
theorem broad_pair_action {H : Hilbert} (S : Sectors H) (c : Constants) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b : Amp}, Amplitude a → Amplitude b →
      (∀ k, Amplitude (weightAmp (labelWeight k) a)) →
      (∀ k, Amplitude (weightAmp (labelWeight k) b)) →
      ∀ {X Y : Spectrum H}, Stone X (fun t => S.displacement (t • a)) →
      Stone Y (fun t => S.displacement (t • b)) →
      let E := (S.fock c.hbar).energy
      let G := graphInverse E
      ∃ T Q : Op H,
        ‖Q‖ ≤ C * normAmp (weightAmp (labelWeight (m+1)) a) *
          normAmp (weightAmp (labelWeight (m+1)) b) ∧
        (∀ v w, Graph Y.operator (G 1 v) w → ∀ u, Graph X.operator w u → T v = u) ∧
        ∀ v, T (G m v) - G m (T v) = G m (Q (G 1 v)) := by
  let E := (S.fock c.hbar).energy
  let G := graphInverse E
  have hScale := S.energyScale c.quantum
  have hE : E.nonnegative := hScale.nonnegative
  have hWaves : InverseWaves S (leg c.hbar 0) G := by
    apply Sectors.inverse_waves S hE c.quantum le_rfl
    intro n v w hv
    simpa only [powerSymbol, leg, add_zero, freeTotal_time] using (S.energy_graph (powerMeas n) v w).mp hv
  obtain ⟨C, hC, hReal⟩ := broad_pair_symbol S c.quantum le_rfl G (graphInverse_self hE) hWaves m
  refine ⟨C, hC.le, ?_⟩
  intro a b ha hb hwa hwb X Y hX hY
  change ∃ T Q : Op H,
    ‖Q‖ ≤ C * normAmp (weightAmp (labelWeight (m+1)) a) *
      normAmp (weightAmp (labelWeight (m+1)) b) ∧
    (∀ v w, Graph Y.operator (G 1 v) w → ∀ u, Graph X.operator w u → T v = u) ∧
    ∀ v, T (G m v) - G m (T v) = G m (Q (G 1 v))
  obtain ⟨R, _, Q, _, _, hQ, hSymbol, _, hComm⟩ := hReal a b ha hb (hwa (m+1)) (hwb (m+1))
  let T := R + pairAmp a b • G 1
  obtain ⟨_, _, hLinear⟩ := ordinary_linear_energy_graph S c.quantum 0
  obtain ⟨TX, _, _, _, _, _, hTX, _, _⟩ := hLinear ha (hwa 1) hX
  obtain ⟨TY, _, _, _, _, _, hTY, _, _⟩ := hLinear hb (hwb 1) hY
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
  refine ⟨T, Q, hQ, ?_, ?_⟩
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

/-- The imaginary doubled-power pairings of the anticommutator and the
square are bounded at half the order by the Stone product commutators. -/
theorem broad_pair_form {H : Hilbert} (S : Sectors H) (c : Constants) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b : Amp}, Amplitude a → Amplitude b →
      (∀ k, Amplitude (weightAmp (labelWeight k) a)) →
      (∀ k, Amplitude (weightAmp (labelWeight k) b)) →
      ∀ {X Y : Spectrum H}, Stone X (fun t => S.displacement (t • a)) →
      Stone Y (fun t => S.displacement (t • b)) →
      let J := (S.fock c.hbar).energy
      ∀ (U V : Module.End ℂ (movingEnergyCore J)),
        (∀ v, Graph X.operator v.val (U v).val) →
        (∀ v, Graph Y.operator v.val (V v).val) →
        ∀ (v : movingEnergyCore J) {y w : H.E},
          Graph (J.power p) v.val y → Graph (J.power ((p : ℝ)+p)) v.val w →
          |(⟪w, ((U*V + V*U) v).val⟫_ℂ).im| ≤
            C * normAmp (weightAmp (labelWeight (p+1)) a) *
              normAmp (weightAmp (labelWeight (p+1)) b) * ‖y‖^2 ∧
          |(⟪w, ((U*U) v).val⟫_ℂ).im| ≤
            C * normAmp (weightAmp (labelWeight (p+1)) a)^2 * ‖y‖^2 := by
  obtain ⟨K, hK, hAction⟩ := broad_pair_action S c p
  refine ⟨2*K, by positivity, ?_⟩
  intro a b ha hb hwa hwb X Y hX hY J U V hU hV v y w hy hw
  have hJ : J.nonnegative := (S.energyScale c.quantum).nonnegative
  let yCore : movingEnergyCore J := ⟨y, (Submodule.mem_iInf _).mpr fun n =>
    ((powerProduct hJ hy n (movingCorePower J (p+n) v)).mpr
      (by simpa only [Nat.cast_add] using movingCorePower_graph J (p+n) v)).1⟩
  obtain ⟨TAB, QAB, hQAB, hTAB, hCommAB⟩ := hAction ha hb hwa hwb hX hY
  obtain ⟨TBA, QBA, hQBA, hTBA, hCommBA⟩ := hAction hb ha hwb hwa hY hX
  obtain ⟨TAA, QAA, hQAA, hTAA, hCommAA⟩ := hAction ha ha hwa hwa hX hX
  have hPairAB := cubic_pair_power_pairing hJ p hU hV hTAB hCommAB v yCore hy hw
  have hPairBA := cubic_pair_power_pairing hJ p hV hU hTBA hCommBA v yCore hy hw
  have hPairAA := cubic_pair_power_pairing hJ p hU hU hTAA hCommAA v yCore hy hw
  have hXSym := symmetricOfSelfAdjoint (X.real id measurable_id)
  have hYSym := symmetricOfSelfAdjoint (Y.real id measurable_id)
  have hOrdAB := symmetricPair hXSym (hU yCore) (hU (V yCore))
  have hOrdBA := symmetricPair hYSym (hV yCore) (hV (U yCore))
  have hOrdAA := symmetricPair hXSym (hU yCore) (hU (U yCore))
  have hConj : (⟪(V yCore).val, (U yCore).val⟫_ℂ).im =
      -(⟪(U yCore).val, (V yCore).val⟫_ℂ).im := by
    rw [← inner_conj_symm (V yCore).val (U yCore).val, Complex.conj_im]
  have hPrice (Q : Op H) {D : ℝ} (hQ : ‖Q‖ ≤ D) :
      |(⟪yCore.val, Q yCore.val⟫_ℂ).im| ≤ D * ‖y‖^2 := by
    change |(⟪y, Q y⟫_ℂ).im| ≤ _
    calc
      _ ≤ ‖⟪y, Q y⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖y‖ * ‖Q y‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (D * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((Q.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right hQ (norm_nonneg y))) (norm_nonneg y)
      _ = _ := by ring
  let A := normAmp (weightAmp (labelWeight (p+1)) a)
  let B := normAmp (weightAmp (labelWeight (p+1)) b)
  constructor
  · change |(⟪w, (U (V v)).val + (V (U v)).val⟫_ℂ).im| ≤ (2*K)*A*B*‖y‖^2
    rw [inner_add_right, hPairAB, hPairBA, ← hOrdAB, ← hOrdBA]
    simp only [Complex.add_im, hConj]
    calc
      _ = |(⟪yCore.val, QAB yCore.val⟫_ℂ).im + (⟪yCore.val, QBA yCore.val⟫_ℂ).im| := by
        congr 1
        ring
      _ ≤ K*A*B*‖y‖^2 + K*B*A*‖y‖^2 :=
        (abs_add_le _ _).trans (add_le_add (hPrice QAB hQAB) (hPrice QBA hQBA))
      _ = _ := by ring
  · change |(⟪w, (U (U v)).val⟫_ℂ).im| ≤ (2*K)*A^2*‖y‖^2
    have hSelf : (⟪(U yCore).val, (U yCore).val⟫_ℂ).im = 0 :=
      inner_self_im (𝕜 := ℂ) (U yCore).val
    rw [hPairAA, ← hOrdAA, Complex.add_im, hSelf, zero_add]
    calc
      _ ≤ K*A*A*‖y‖^2 := hPrice QAA hQAA
      _ = K*A^2*‖y‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : K ≤ 2*K) (sq_nonneg A)) (sq_nonneg ‖y‖)

end QG.Scalar.Dynamics.Radiation
