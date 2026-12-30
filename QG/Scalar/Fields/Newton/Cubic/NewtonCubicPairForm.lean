import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPairAction

/-! Imaginary paired-power estimates for symmetric products of ordinary Stone generators. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem cubic_pair_power_pairing {H : Hilbert} {J X Y : Spectrum H}
    (hJ : J.nonnegative) (p : ℕ) {U V : Module.End ℂ (movingEnergyCore J)}
    (hU : ∀ v, Graph X.operator v.val (U v).val)
    (hV : ∀ v, Graph Y.operator v.val (V v).val) {T Q : Op H}
    (hAct : ∀ v w, Graph Y.operator (graphInverse J 1 v) w →
      ∀ u, Graph X.operator w u → T v = u)
    (hComm : ∀ v, T (graphInverse J p v) - graphInverse J p (T v) =
      graphInverse J p (Q (graphInverse J 1 v)))
    (v y : movingEnergyCore J) {w : H.E}
    (hy : Graph (J.power p) v.val y.val) (hw : Graph (J.power ((p : ℝ)+p)) v.val w) :
    ⟪w, (U (V v)).val⟫_ℂ = ⟪y.val, (U (V y)).val⟫_ℂ + ⟪y.val, Q y.val⟫_ℂ := by
  let z := movingCorePower J (p+1) v
  have hvz : v.val = graphInverse J (p+1) z :=
    (graphInverse_iff hJ (p+1) _ _).mp (movingCorePower_graph J (p+1) v)
  have hv : v.val = graphInverse J 1 (graphInverse J p z) := by
    rw [← graphInverse_add hJ 1 p, Nat.add_comm 1 p]
    exact hvz
  have hyz : y.val = graphInverse J 1 z :=
    graphUnique hy ((graphInverse_iff hJ p _ _).mpr (hvz.trans (graphInverse_add hJ p 1 z)))
  have hTv : T (graphInverse J p z) = (U (V v)).val :=
    hAct _ _ (by rw [← hv]; exact hV v) _ (hU (V v))
  have hTy : T z = (U (V y)).val :=
    hAct _ _ (by rw [← hyz]; exact hV y) _ (hU (V y))
  have hUV : Graph (J.power p) (U (V v)).val ((U (V y)).val + Q y.val) := by
    apply (graphInverse_iff hJ p _ _).mpr
    rw [map_add, ← hTy, hyz, add_comm, ← hComm z, sub_add_cancel, hTv]
  have hWy : Graph (J.power p) y.val w := (powerProduct hJ hy p w).mpr hw
  rw [symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint J p)) hWy hUV, inner_add_right]

/-- The imaginary doubled-power pairings of the anticommutator and the
square are bounded at half the order by the Stone product commutators. -/
theorem newton_cubic_pair_form {H : Hilbert} (S : Sectors H) (c : Constants) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b : Amp}, Amplitude a → Amplitude b →
      (∀ k, Amplitude (weightAmp (labelWeight k) a)) →
      (∀ k, Amplitude (weightAmp (labelWeight k) b)) →
      ∀ {X Y : Spectrum H}, Stone X (fun t => S.displacement (t • a)) →
      Stone Y (fun t => S.displacement (t • b)) →
      let J := S.jointEnergy c.hbar 1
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
  obtain ⟨K, hK, hAction⟩ := newton_cubic_pair_action S c p
  refine ⟨2*K, by positivity, ?_⟩
  intro a b ha hb hwa hwb X Y hX hY J U V hU hV v y w hy hw
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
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

end QG.Scalar.Fields
