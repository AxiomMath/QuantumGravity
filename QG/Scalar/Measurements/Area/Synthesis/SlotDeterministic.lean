import QG.Scalar.Measurements.Area.Synthesis.SlotAnalyticScale
import QG.Scalar.Measurements.Area.Synthesis.SlotFactors

/-! Deterministic label suppliers for the physical projected monomial.
The Gaussian clipping event, real multiplier cut and fourth moments
are constructed from one finite family at fixed physical parameters. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Measurements.Area.Physical QG.Scalar.Geometry.NativeCoherentAnalytic
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

def slotRawPriceBase (d k n : ℕ) (U R : ℝ) : ℝ :=
  (d : ℝ)*(3+U^16*R/4) + (k : ℝ)*(n+1) +
    (2*k : ℝ)*(Real.log 2+U^16*R/8) + 8*U^9*R + 1

def slotTargetPrice (k : ℕ) : ℝ := (4*k : ℝ)^2 + (4*k : ℝ) + 5

def slotDeterministicClip (ι : Type) [Fintype ι] (k n : ℕ) (U R : ℝ) : ℝ :=
  slotClipRadius (Fintype.card (SlotJetData.LinearLabel ι k n))
    (Fintype.card (SlotJetData.WickLabel ι k n))
    (4 * Fintype.card ι) (slotRawPriceBase (Fintype.card ι) k n U R) (slotTargetPrice k) U

def slotDeterministicVertexCap (d : ℕ) (clip V : ℝ) : ℝ :=
  d*((2*clip)*(4*clip))/2+(V*(4*clip))^2/4

private theorem slot_left_aggregate {k n : ℕ} {U R L A : ℝ}
    (hU : 16 ≤ U) (hR : 1 ≤ R) (hL : 1 ≤ L) (hLU : L ≤ Real.exp U)
    (hA : A ≤ Real.exp U) (hk : (k : ℝ) ≤ U)
    (w : Fin k → ℂ) (c : Fin k → Fin n → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 2*A*Real.exp (4*U^8*R))
    (hc : ∀ i, ∑ m, ‖c i m‖ ≤ Real.exp (4*U^8*R)) :
    (∏ i, (‖w i‖ + L * ∑ m, ‖c i m‖)) ≤ Real.exp (8*U^9*R) := by
  have hL₀ : 0 ≤ L := by linarith only [hL]
  have hU₀ : 0 ≤ U := by linarith only [hU]
  have hTwo : 3 ≤ Real.exp U := by
    have h := Real.add_one_le_exp U
    linarith only [h, hU]
  have hU8 : U ≤ U^8 := le_self_pow₀ (by linarith only [hU]) (by norm_num)
  have hR8 : U^8 ≤ U^8*R := le_mul_of_one_le_right (by positivity) hR
  refine slot_aggregate_choice_bound hL₀ (by linarith only [hR]) (by norm_num) hk w c fun i => ?_
  calc
    _ ≤ 2*A*Real.exp (4*U^8*R) + Real.exp U * Real.exp (4*U^8*R) :=
      add_le_add (hw i) (mul_le_mul hLU (hc i) (by positivity) (Real.exp_pos _).le)
    _ ≤ 3 * Real.exp U * Real.exp (4*U^8*R) := by
      nlinarith only [mul_le_mul_of_nonneg_right hA (Real.exp_pos (4*U^8*R)).le]
    _ ≤ Real.exp U * Real.exp U * Real.exp (4*U^8*R) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hU8, hR8, hU])

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- This deterministic reduction leaves the geometric Weyl membership,
the three conditional kernel identities, the first-leg Wick cancellation
and deterministic radius estimates for the physical supplier. -/
theorem projected_white_monomial_of_deterministic_slots
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {k n : ℕ}
    (w : Field x) (B : FlatInverse e H I) (hB : B.inverse = (markedModeInverse c I).inverse)
    (species : Set Species) (A : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary (sectors x.F) b)
    {Y : Profile} (hY : B.Admitted Y) {L U T R V : ℝ} (q : ℕ)
    (hL : 1 ≤ L) (hLU : L ≤ Real.exp U)
    (hU : 16 ≤ U) (hR : 12*U^2 ≤ R) (hk : (k : ℝ) ≤ U)
    (J : SlotJetData ι k n)
    (hr : ∀ i m, ‖J.first i m‖ ≤ 1) (hs : ∀ i m, ‖J.second i m‖ ≤ 1)
    (hCancel : J.WickCancellation c.hbar)
    (hTrace : ∀ i m, |J.ordinary.markedTrace J.centre (J.first i m) (J.firstTiny i m)| ≤ slotMarkedRadius U R)
    (hLin : ∀ t, ‖J.linearLabels c.hbar t‖ ≤ SlotJetData.linearRadii U R t)
    (hWick : ∀ t, (∑' ij : ℕ × ℕ, (J.wickLabels t).matrix b ij.1 ij.2 ^ 2) ≤
      (SlotJetData.wickRadii U R t)^2)
    (hCoeff : ∀ i, ∑ m, ‖J.coeff i m‖ ≤ Real.exp (4*U^8*R))
    (ex : κ → realFrameSpace)
    (hex : ∀ i Y, chosen species Y → smoothList Y I.range → ⟪ex i, shift (B.test Y)⟫_ℝ = 0)
    (iCentre : ι → κ) (hCentre : ∀ i, J.centre i = ex (iCentre i))
    (iLeft : Fin k → Bool → κ)
    (hLeftR : ∀ i, J.exteriorReal i = ex (iLeft i false))
    (hLeftI : ∀ i, J.exteriorImag i = ex (iLeft i true))
    (iU iCorrected : (ι → ℝ) → κ) (uV : (ι → ℝ) → realFrameSpace) (Q : (ι → ℝ) → WickForm)
    (hUValue : ∀ v : ι → ℝ, ex (iU v) = ∑ i, v i • J.centre i)
    (hV₀ : 0 ≤ V) (hV : ∀ v : ι → ℝ, ‖uV v‖ ≤ V*‖v‖)
    (hW : ∀ v, unitaryOp (pulledWeyl w L (whiteShiftAmplitude (uV v))) ∈
      commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L))
    (hRealId : ∀ v, uV v - ex (iU v) = J.ordinary.realValue v)
    (hWickId : ∀ v x y,
      (-L/c.hbar) * (areaComovingWickForm A (show 0 < L by linarith) (whiteShiftAmplitude (uV v))).B x y -
        (Q v).B x y = ∑ i, v i * (J.ordinary.wickLinear i).B x y)
    (hHessId : ∀ v,
      scaledShearVector A (show 0 < L by linarith) (uV v) (uV v) - ex (iCorrected v) =
        J.ordinary.hessianValue v v)
    (g : (ι → ℝ) → ℕ → Lp ℝ 2 Gaussian.law)
    (hg : ∀ v, Tendsto (g v) atTop (𝓝 ((Q v).quadraticPart.random b)))
    (φ : (ι → ℝ) → ℕ → (κ → ℝ) → ℝ)
    (hφ : ∀ v m, Measurable (φ v m))
    (hRep : ∀ v m, ∀ᵐ y ∂Gaussian.law, g v m y = φ v m (whiteVariables b ex y))
    (hBase : (Fintype.card ι : ℝ) ≤ U^q) (hPairs : (n : ℝ) ≤ U^q)
    (hRCap : R ≤ U^q) (hHbar : c.hbar⁻¹ ≤ U^q) (hConst : (8 : ℝ) ≤ U^q)
    (hSlack : 100*(U^q)^7 ≤ Real.exp U) :
    let f := projectedAmplitude c hY.1 T
    let hf := projectedAmplitude_valid c hY.1 T
    let norm := max 1 (normAmp (B.test Y))
    let clip := slotDeterministicClip ι k n U R
    J.targetReal = norm⁻¹ • whiteImag f hf →
    J.targetImag = (-norm⁻¹) • whiteReal f hf →
    2*clip ≤ U^q →
    slotDeterministicVertexCap (Fintype.card ι) clip V ≤ U^q →
    ∃ op : Op x.H,
      op ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L) ∧
      ‖((sectors x.F).gaussian b).symm
        (sqRep Gaussian.law (fun y => whiteMonomialCoordinate b f hf norm y ^ k)) - op x.F.o‖ ≤
          Real.exp (-U^2) ∧ Real.log (1 + ‖op‖) ≤ U^(2*q+18 : ℕ) := by
  classical
  intro f hf norm clip hTargetR hTargetI hClipCap hVCap
  have hL₀ : 0 < L := by linarith only [hL]
  have hU₀ : 0 ≤ U := by linarith only [hU]
  have hU₁ : 1 ≤ U := by linarith only [hU]
  have hU₂ : U ≤ U^2 := le_self_pow₀ hU₁ (by norm_num)
  have hR₀ : 1 ≤ R := by linarith only [hR, hU₂, hU]
  let S := sectors x.F
  let d := Fintype.card ι
  let pBase := slotRawPriceBase d k n U R
  let pTarget := slotTargetPrice k
  let M := slotDeterministicVertexCap d clip V
  have hLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpBase : 0 ≤ pBase := by dsimp [pBase, slotRawPriceBase]; positivity
  have hpTarget : 0 ≤ pTarget := by dsimp [pTarget, slotTargetPrice]; positivity
  have hClipEq : clip = 128 * (1 + 4*d + pBase + pTarget + U^2 +
        Fintype.card (SlotJetData.LinearLabel ι k n) + Fintype.card (SlotJetData.WickLabel ι k n)) := rfl
  have hClip : U+1 ≤ clip := by
    linarith only [hClipEq, hU₂, hU, hpBase, hpTarget, show (0 : ℝ) ≤ 4*d by positivity,
      show (0 : ℝ) ≤ Fintype.card (SlotJetData.LinearLabel ι k n) by positivity,
      show (0 : ℝ) ≤ Fintype.card (SlotJetData.WickLabel ι k n) by positivity]
  have hClip₀ : 0 ≤ clip := by linarith only [hClip, hU]
  have hClipX : clip ≤ U^q := by linarith only [hClipCap, hClip₀]
  have hX : 1 ≤ U^q := one_le_pow₀ hU₁
  have hClipExp : clip ≤ Real.exp U := hClipX.trans
    ((show U^q ≤ 100*(U^q)^7 by
      have hP := pow_le_pow_right₀ hX (show 1 ≤ 7 by decide)
      rw [pow_one] at hP
      linarith only [hP, pow_nonneg (by positivity : 0 ≤ U^q) 7]).trans hSlack)
  obtain ⟨G, hG, hGVars, hMass⟩ := slot_linear_wick_event S b (J.linearLabels c.hbar) J.wickLabels
    (SlotJetData.linearRadii U R) (SlotJetData.wickRadii U R)
    (SlotJetData.linearRadii_pos U R) (SlotJetData.wickRadii_pos U R) hLin hWick
    (d := 4*d) (U := U) (by positivity) hpBase hpTarget
  change (∀ y ∈ G,
    (∀ i, |whiteLinear b (J.linearLabels c.hbar i) y| ≤ clip*SlotJetData.linearRadii U R i) ∧
    (∀ j, |(J.wickLabels j).quadraticPart.random b y| ≤ clip^2*SlotJetData.wickRadii U R j)) at hGVars
  have hEnv := slotJetEnvelope_of_polynomial hU hR hClip₀ (show 0 ≤ U^q by positivity)
    (show (0 : ℝ) ≤ d by positivity) hX hClipX (le_refl (U^q)) hBase hSlack
  have hJets := J.goodJets_of_finite_event b hL c.quantum hClip₀ hHbar hEnv hCancel hTrace G hGVars
  obtain ⟨hδ, hδ₂, hρ, hρE, _⟩ := slot_schedule hU hR₀
  obtain ⟨N, hBox, hN⟩ := mesh_grid_size_for_box hρ (show 0 ≤ 2*clip by positivity)
  let point := slotVertexPoint (N := N) U R J.first J.second
  have hρ₁ : slotSpacing U R ≤ 1 := hρE.trans (Real.exp_le_one_iff.mpr (by linarith only [hR₀]))
  have hPointSize : slotSpacing U R * N + slotStep U R * (2*k : ℝ) ≤ 4*clip := by
    have hNN : slotSpacing U R * N ≤ 2*clip + slotSpacing U R := by
      have h := mul_le_mul_of_nonneg_right hN hρ.le
      simp only [add_mul, div_mul_cancel₀ _ hρ.ne'] at h
      linarith only [h]
    have hStepK : slotStep U R * (2*k : ℝ) ≤ U := by
      have h := mul_le_mul_of_nonneg_right hδ₂ (show 0 ≤ (2*k : ℝ) by positivity)
      linarith only [h, hk]
    linarith only [hNN, hρ₁, hStepK, hClip, hClip₀]
  have hPoint (ℓ : SlotMeshLabel ι N k n) : ‖point ℓ‖ ≤ 4*clip := by
    have hUnit (t : SlotLeg k) : ‖slotDirection J.first J.second ℓ.2.1 t‖ ≤ 1 := by
      unfold slotDirection
      cases h : ℓ.2.1 t.1 with
      | none => simp
      | some j =>
        cases hb : t.2
        · simpa [hb] using hr t.1 j
        · simpa [hb] using hs t.1 j
    have hCard : ℓ.2.2.card ≤ 2*k := by
      simpa [SlotLeg, Nat.mul_comm] using (card_le_univ (s := ℓ.2.2))
    have hCard' : (ℓ.2.2.card : ℝ) ≤ (2*k : ℝ) := by exact_mod_cast hCard
    exact (mesh_vertex_coordinate_bound hρ.le hδ.le ℓ.1 (slotDirection J.first J.second ℓ.2.1)
      ℓ.2.2 (fun t _ => hUnit t)).trans (by
        have h := mul_le_mul_of_nonneg_left hCard' hδ.le
        linarith only [h, hPointSize])
  have hV' (ℓ : SlotMeshLabel ι N k n) : ‖uV (point ℓ)‖ ≤ V*(4*clip) :=
    (hV _).trans (mul_le_mul_of_nonneg_left (hPoint ℓ) hV₀)
  let centre := whiteVariables b J.centre
  let support := centre ⁻¹' slotCentreBox (2*clip)
  let cells := fun i : ι → MeshCoordinate N => meshCell N (slotSpacing U R) centre i ∩ support
  have hCut (ℓ : SlotMeshLabel ι N k n) :
      ∀ᵐ y ∂Gaussian.law, y ∈ cells ℓ.1 →
        -whiteLinear b (ex (iU (point ℓ))) y / 2 + ‖uV (point ℓ)‖^2 / 4 ≤ M := by
    rw [hUValue]
    refine (slot_vertex_real_cut hU hR₀ (by positivity : 0 ≤ 2*clip) b J.centre J.first J.second
      hr hs (uV ∘ point) hV' ℓ).mono fun y hy hCell => (hy hCell).trans ?_
    dsimp [M, slotDeterministicVertexCap]
    gcongr
  have hSmallVertex (ℓ : SlotMeshLabel ι N k n) : ‖uV (point ℓ) - ex (iU (point ℓ))‖ ≤ 1 := by
    have hMinor : (d : ℝ)*(4*clip) ≤ 100*(U^q)^7 := by
      calc
        _ ≤ (U^q)*(4*U^q) := by gcongr
        _ = 4*(U^q)^2 := by ring
        _ ≤ _ := by linarith only [pow_le_pow_right₀ hX (show 2 ≤ 7 by decide),
          pow_nonneg (by positivity : 0 ≤ U^q) 7]
    have hSmall : Real.exp U * slotOrdinaryRadius R ≤ 1 := by
      rw [slotOrdinaryRadius, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith only [hU₂, hU, hR])
    rw [hRealId]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i : ι, (4*clip)*slotOrdinaryRadius R := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((norm_le_pi_norm (point ℓ) i).trans (hPoint ℓ))
          (hLin (.real i)) (norm_nonneg _) (by positivity)
      _ = d*(4*clip)*slotOrdinaryRadius R := by
        simp only [sum_const, card_univ, nsmul_eq_mul, d]
        ring
      _ ≤ Real.exp U * slotOrdinaryRadius R :=
        mul_le_mul_of_nonneg_right (hMinor.trans hSlack) (Real.exp_pos _).le
      _ ≤ _ := hSmall
  let leftCoord (a : κ → ℝ) (i : Fin k × Bool) := a (iLeft i.1 i.2)
  let leftBox := leftCoord ⁻¹' slotCentreBox (clip*Real.exp (4*U^8*R))
  let w₀ (i : Fin k) (a : κ → ℝ) : ℂ :=
    (a (iLeft i false) : ℂ) + Complex.I * (a (iLeft i true) : ℂ)
  have hLeftBox : MeasurableSet leftBox := (slotCentreBox_measurable _).preimage
    (Measurable.of_eval fun i => measurable_pi_apply (iLeft i.1 i.2))
  have hW₀ (i : Fin k) : Measurable (w₀ i) := by
    have hR' : Measurable (fun a : κ → ℝ => a (iLeft i false)) := measurable_pi_apply _
    have hI' : Measurable (fun a : κ → ℝ => a (iLeft i true)) := measurable_pi_apply _
    unfold w₀
    fun_prop
  have hWCap (a : κ → ℝ) (ha : a ∈ leftBox) :
      (∏ i, (‖w₀ i a‖ + L*∑ m, ‖J.coeff i m‖)) ≤ Real.exp (8*U^9*R) := by
    refine slot_left_aggregate hU hR₀ hL hLU hClipExp hk _ _ (fun i => ?_) hCoeff
    have h := norm_add_le (a (iLeft i false) : ℂ) (Complex.I * (a (iLeft i true) : ℂ))
    rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at h
    change ‖w₀ i a‖ ≤ _
    apply h.trans
    have hf := ha (i,false)
    have ht := ha (i,true)
    dsimp [leftCoord] at hf ht
    linarith only [hf, ht]
  have hWRead (y : ℕ → ℝ) : (fun i => w₀ i (whiteVariables b ex y)) = J.whiteSlot b y := by
    funext i
    simp only [w₀, whiteVariables, SlotJetData.whiteSlot, slotComplexWhite, hLeftR, hLeftI]
  let target := whiteMonomialCoordinate b f hf norm
  have hTRead : ∀ᵐ y ∂Gaussian.law, target y = J.whiteTarget b y := by
    simpa only [target, SlotJetData.whiteTarget, hTargetR, hTargetI] using
      whiteMonomialCoordinate_complexWhite_ae b hf norm
  have hGood : ∀ᵐ y ∂Gaussian.law, y ∈ G → y ∈ support ∧
      whiteVariables b ex y ∈ leftBox ∧
      SlotGoodJets U R L (2*clip+1) (J.ordinary.exponent b L c.hbar y) (centre y)
        J.first J.second (fun i => w₀ i (whiteVariables b ex y)) J.coeff
        (J.principalJet b L c.hbar y) (target y) := by
    filter_upwards [hTRead, hJets] with y hy hj hyG
    obtain ⟨hGL, _⟩ := hGVars y hyG
    refine ⟨?_, ?_, by rw [hy, hWRead]; exact hj hyG⟩
    · intro i
      simpa only [centre, whiteVariables, SlotJetData.linearLabels, SlotJetData.linearRadii, mul_comm clip 2]
        using hGL (.centre i)
    · rintro ⟨i, bool⟩
      cases bool
      · simpa only [leftCoord, whiteVariables, SlotJetData.linearLabels, SlotJetData.linearRadii,
          Bool.false_eq_true, ↓reduceIte, hLeftR] using hGL (.exterior i false)
      · simpa only [leftCoord, whiteVariables, SlotJetData.linearLabels, SlotJetData.linearRadii,
          ↓reduceIte, hLeftI] using hGL (.exterior i true)
  obtain ⟨ψ, hψ, hψRead⟩ := slot_vertex_symbol_of_wick_limit A hL₀ b (slotSpacing U R) (2*clip)
    J.centre ex iCentre hCentre (iU ∘ point) (iCorrected ∘ point) (uV ∘ point) (Q ∘ point)
    (g ∘ point) (fun v => hg (point v)) (φ ∘ point) (fun v => hφ (point v)) (fun v => hRep (point v))
  have hExact (ℓ : SlotMeshLabel ι N k n) : ∀ᵐ y ∂Gaussian.law,
      conditionalExponent A hL₀ b (ex (iU (point ℓ))) (uV (point ℓ))
        (ex (iCorrected (point ℓ))) (Q (point ℓ)) y =
      (J.ordinary.exponent b L c.hbar y).value (point ℓ) :=
    J.ordinary.conditional_exponent_ae A hL₀ b _ _ _ _ _
      (hRealId _) (hWickId _) (hHessId _)
  let price := (d : ℝ)*(2*(2*clip)+3+U^16*R/4) + (k : ℝ)*(n+1) +
    (2*k : ℝ)*(Real.log 2 + U^16*R/8) + 8*U^9*R
  have hMass' : Gaussian.law.real Gᶜ ≤ Real.exp (-4*(Real.log 2 + max pTarget (price+1) + U^2 + Real.log 2)) := by
    have hp : pBase + (4*d : ℝ)*clip = price+1 := by dsimp [pBase, slotRawPriceBase, price]; ring
    simpa only [slotDeterministicClip, clip, ← hp] using hMass
  have hM : 0 ≤ M := by dsimp [M, slotDeterministicVertexCap]; positivity
  obtain ⟨hPrice₀, hPrice⟩ := slot_operator_polynomial_price q hU (by linarith only [hR₀])
    (by positivity : 0 ≤ 2*clip) (by norm_num : 0 ≤ (8 : ℝ)) hM hk
    hBase hPairs hRCap hClipCap hConst hVCap
  have hBudget : Real.log 2 + (price + M) ≤ U^((2*q+18 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact hPrice
  have hC : (16 : ℝ)*8 ≤ U^7 := (by norm_num : (16 : ℝ)*8 ≤ 16^7).trans
    (pow_le_pow_left₀ (by norm_num) hU _)
  have hB₀ : 1 ≤ 2*clip+1 := by linarith only [hClip₀]
  have hTPrice : lpNorm (fun y => target y ^ k) 4 Gaussian.law ≤ Real.exp pTarget :=
    projected_white_monomial_fourth_exp B hB b hY T k
  have hVertexFourth (ℓ : SlotMeshLabel ι N k n) :
      ‖uV (point ℓ) - ex (iU (point ℓ))‖^2 / 2 ≤ 1 := by
    have hSq : ‖uV (point ℓ) - ex (iU (point ℓ))‖ ^ 2 ≤ (1 : ℝ)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hSmallVertex ℓ) 2
    exact (div_le_div_of_nonneg_right hSq (by norm_num)).trans (by norm_num)
  have hResult := projected_white_monomial_of_physical_slots w B species A b hBoundary hY hL₀
    hU hR hC hk hB₀ hEnv.slots hBox hN J.centre ex hex J.first J.second hr hs
    w₀ hW₀ J.coeff (J.principalJet b L c.hbar) leftBox hLeftBox hWCap
    (fun ℓ => ex (iU (point ℓ))) (uV ∘ point) (fun ℓ => ex (iCorrected (point ℓ))) (Q ∘ point)
    ψ hψ (J.ordinary.exponent b L c.hbar) G hG (fun ℓ => hW (point ℓ)) hCut hψRead hExact
    hVertexFourth hGood hPrice₀ hBudget hTPrice hMass'
  simpa only [Real.rpow_natCast] using hResult

end QG.Scalar.Measurements.Area.Synthesis
