import QG.Scalar.BlackHoles.Records.Memory.FinalRecord
import QG.Scalar.BlackHoles.Records.Memory.BranchEntropy
import QG.Scalar.BlackHoles.Records.Memory.EntropyRates
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Entropy transfer for the actual record with a returned finite clock band. -/

noncomputable section
open Filter
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness Recognition
open ScalarModel.BH.Driven (Mesh)
open Canonical.BH.Driven

variable {H K K₀ L N E : Hilbert}

private theorem right_pull_mul (D : Split K L N) (S T : Op L) :
    D.right.pull (S * T) = D.right.pull S * D.right.pull T := by
  apply onTotal (pairTotal D)
  rintro ⟨x, y⟩
  simp only [D.second, mul_apply_eq_comp]

private theorem unit_clock_projector (V : Iso E L) (z : E.E) :
    projector V * ScalarModel.outer (V z) (V z) = ScalarModel.outer (V z) (V z) ∧
    ScalarModel.outer (V z) (V z) * projector V = ScalarModel.outer (V z) (V z) := by
  have hz : projector V (V z) = V z := by
    change V (V.toContinuousLinearMap.adjoint (V z)) = V z
    rw [adjointIso]
  constructor <;> apply ContinuousLinearMap.ext <;> intro x
  · simp only [mul_apply_eq_comp, ScalarModel.outer, InnerProductSpace.rankOne_apply, map_smul, hz]
  · have h := (projector_star V).isSelfAdjoint.isSymmetric (V z) x
    change ⟪projector V (V z), x⟫_ℂ = ⟪V z, projector V x⟫_ℂ at h
    rw [hz] at h
    simp only [mul_apply_eq_comp, ScalarModel.outer, InnerProductSpace.rankOne_apply, ← h]

private theorem projection_clock_read (D : Split K L N) (V : Iso E L) (z : E.E) (v : N.E) :
    let Q := D.right.pull (projector V)
    let T := D.right.pull (ScalarModel.outer (V z) (V z))
    (ev v T).re = (ev v Q).re * (ev (NormedSpace.normalize (Q v)) T).re := by
  dsimp only
  let Q := D.right.pull (projector V)
  let T := D.right.pull (ScalarModel.outer (V z) (V z))
  change (ev v T).re = (ev v Q).re * (ev (NormedSpace.normalize (Q v)) T).re
  have hQ : IsStarProjection Q := split_left_projection (swapLegs D) (projector_star V)
  obtain ⟨hQT, hTQ⟩ := unit_clock_projector V z
  have h₁ : Q (T (Q v)) = T v := by
    change ((D.right.pull (projector V) * D.right.pull (ScalarModel.outer (V z) (V z))) *
      D.right.pull (projector V)) v = _
    rw [← right_pull_mul, hQT, ← right_pull_mul, hTQ]
  have h₂ : ev (Q v) T = ev v T := by
    simp only [ev, ← ContinuousLinearMap.adjoint_inner_right, hQ.isSelfAdjoint.adjoint_eq, h₁]
  have h₃ : (‖Q v‖ : ℂ) • NormedSpace.normalize (Q v) = Q v := by
    rw [Complex.coe_smul, NormedSpace.norm_smul_normalize]
  rw [← h₂, projectionEv hQ, Complex.ofReal_re]
  conv_lhs => rw [← h₃]
  simp only [ev, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, pow_two]
  ring

private theorem success_clock_weight (D : Split K L N) (V : Iso E L) (v : N.E)
    (hv : ‖v‖ = 1) :
    (ev v (D.right.pull (projector V))).re = 1 - ‖(1 - D.right.pull (projector V)) v‖ ^ 2 := by
  rw [environment_rejection_probability D v _ (projector_star V), map_sub, D.right.total]
  change _ = 1 - (⟪v, v - D.right.pull (projector V) v⟫_ℂ).re
  simp [ev, inner_self_eq_norm_sq_to_K, hv]

private theorem finite_state_reading_le [FiniteDimensional ℂ H.E] (ρ : State H) (S T : Op H)
    (h : ∀ v : H.E, ‖v‖ = 1 → (ev v S).re ≤ (ev v T).re) :
    (ρ.read S).re ≤ (ρ.read T).re := by
  obtain ⟨b, q, hq, _, hr⟩ := finiteSpectral ρ
  simp only [hr, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h (b i) (b.norm_eq_one i)) (hq i)

private theorem ev_isometry (V : Iso H N) (T : Op N) (v : H.E) :
    ev v (isometry V T) = ev (V v) T :=
  sandwichEntry V.toContinuousLinearMap T v v

private theorem weighted_ev (T : Op H) (v : H.E) (x : ℝ) :
    ev v ((x : ℂ) • T) = (x : ℂ) * ev v T := by
  simp only [ev, smul_apply, inner_smul_right]

/-- The input itself is the finite purifying register. Both readings of the
purification carry exactly the original spectral weights. -/
private theorem encoded_on_reference [FiniteDimensional ℂ H.E] (W : Iso H N) (ρ : State H) :
    ∃ (Y : Hilbert) (Q : Split N H Y) (v : Y.E), ‖v‖ = 1 ∧
      (∀ T : Op N, ev v (Q.left.pull T) = ρ.read (isometry W T)) ∧
      (∀ T : Op H, ev v (Q.right.pull T) = ρ.read T) := by
  obtain ⟨e, q, hq, _, hr⟩ := finiteSpectral ρ
  obtain ⟨Y, ⟨Q⟩⟩ := hasSplit N H
  let x (i : Fin (Module.finrank ℂ H.E)) := (Real.sqrt (q i) : ℂ) • W (e i)
  let v : Y.E := ∑ i, Q.pair (x i) (e i)
  have hleft (T : Op N) : ev v (Q.left.pull T) = ρ.read (isometry W T) := by
    rw [← show (swapLegs Q).right.pull T = Q.left.pull T from rfl,
      schmidtSlice_read (swapLegs Q) e v T, hr]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hslice : schmidtSlice (swapLegs Q) v (e i) = x i := by
      change (pairWith Q (e i)).adjoint v = _
      simp only [v, map_sum, pairWith_adjoint, e.inner_eq_ite, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hslice]
    change ev ((Real.sqrt (q i) : ℂ) • W (e i)) T = _
    rw [ev, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hq i)]
    exact congrArg ((q i : ℂ) * ·) (ev_isometry W T (e i)).symm
  have hv : ‖v‖ = 1 := by
    have h := congrArg Complex.re (hleft (1 : Op N))
    have hOne : isometry W (1 : Op N) = 1 := by
      rw [← inclusion_pull]
      exact (inclusionChannel W).total
    rw [Q.left.total, hOne, readOne, Complex.one_re, ev, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)
  have hx (i j : Fin (Module.finrank ℂ H.E)) :
      ⟪x i, x j⟫_ℂ = if i = j then (q i : ℂ) else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [x, inner_smul_left, inner_smul_right, W.inner_map_map, e.inner_eq_one,
        mul_one, Complex.conj_ofReal, ite_true]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq i)]
    · simp only [x, inner_smul_left, inner_smul_right, W.inner_map_map, e.inner_eq_zero hij,
        mul_zero, ite_eq_right hij]
  refine ⟨Y, Q, v, hv, hleft, fun T => ?_⟩
  rw [hr, ev]
  simp only [v, map_sum, Q.second, sum_inner, inner_sum, Q.inner, hx, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]

private theorem binaryEntropy_mono_small {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1 / 2) : binaryEntropy u ≤ binaryEntropy v := by
  simpa only [binaryEntropy, entropyWeight, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog] using Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hu, (huv.trans hv).trans_eq (by norm_num)⟩
      ⟨hu.trans huv, hv.trans_eq (by norm_num)⟩ huv

/-- Compress the occupied record, purify the encoded input, and bound the
complementary entropy using the returned clock's two leakage scales. -/
theorem entropy_occupied_clock_output [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K₀.E]
    [FiniteDimensional ℂ E.E] (D : Split K L N) (W : Iso H N) (U : Iso K₀ K)
    (hU : isometry W (D.left.pull (projector U)) = 1)
    (ρ : State H) (τ : State K) (ht : Reduced (isometry W ∘ D.left.pull) ρ τ)
    (V : Iso E L) (z : E.E) (hz : ‖z‖ = 1) {p δ : ℝ} (hp : p ≤ 1 / 2)
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hreturn : (ρ.read (isometry W (D.right.pull (1 - projector V)))).re ≤ p)
    (hray : (1 - δ) * (ρ.read (isometry W (D.right.pull (projector V)))).re ≤
      (ρ.read (isometry W (D.right.pull (ScalarModel.outer (V z) (V z))))).re) :
    ∃ s, EntropyRead τ s ∧ |entropy ρ - s| ≤
      binaryEntropy p + p * Real.log (Module.finrank ℂ H.E * Module.finrank ℂ K₀.E : ℕ) +
        (binaryEntropy δ + δ * Real.log (Module.finrank ℂ E.E)) := by
  obtain ⟨N₀, D₀, W₀, hleft, hright⟩ := compress_supported_isometry D W U
    (supported_iso W (split_left_projection D (projector_star U)) hU)
  obtain ⟨Y, Q, v, hv, hQleft, hQright⟩ := encoded_on_reference W₀ ρ
  obtain ⟨M, ⟨S⟩⟩ := hasSplit K₀ H
  let : FiniteDimensional ℂ M.E := finiteDimensional_split S
  obtain ⟨J, _, hJLeft, hJRecord, hJRef⟩ := reassociateSplit_exists (swapLegs D₀) Q S
  let J₀ := swapLegs J
  let ω : State Y := Density.pure v hv
  obtain ⟨a, ha⟩ := channelState J₀.left ω
  obtain ⟨b, hb⟩ := channelState J₀.right ω
  obtain ⟨r, hr⟩ := channelState S.left a
  have ha' (T : Op M) : a.read T = ev v (J₀.left.pull T) :=
    (ha T).symm.trans (pureRead v hv _)
  have hb' (T : Op L) : b.read T = ev v (J₀.right.pull T) :=
    (hb T).symm.trans (pureRead v hv _)
  have hrec : Reduced S.left.pull a r := fun T => (hr T).symm
  have href : Reduced S.right.pull a ρ := by
    intro T
    rw [ha']
    change ρ.read T = ev v (J.right.pull (S.right.pull T))
    rw [hJRef, hQright]
  have hτ : Reduced (isometry U) r τ := by
    intro T
    rw [ht, Function.comp_apply, hleft, ← hQleft, hrec, ha']
    change _ = ev v (J.right.pull (S.left.pull (isometry U T)))
    rw [hJRecord]
    rfl
  have henv (T : Op L) : ev v (J₀.right.pull T) = ρ.read (isometry W (D.right.pull T)) := by
    change ev v (J.left.pull T) = _
    rw [hJLeft]
    change ev v (Q.left.pull (D₀.right.pull T)) = _
    rw [hQleft, ← hright]
  let p₀ := ‖(1 - J₀.right.pull (projector V)) v‖ ^ 2
  have hp₀ : p₀ ≤ p := by
    dsimp only [p₀]
    rwa [environment_rejection_probability J₀ v _ (projector_star V), henv]
  have hp₀lt : p₀ < 1 := hp₀.trans_lt (hp.trans_lt (by norm_num))
  have hsucc : 0 < (ev v (J₀.right.pull (projector V))).re := by
    rw [success_clock_weight J₀ V v hv]
    exact sub_pos.mpr hp₀lt
  have hray' : 1 - δ ≤
      (ev (NormedSpace.normalize (J₀.right.pull (projector V) v))
        (J₀.right.pull (ScalarModel.outer (V z) (V z)))).re := by
    rw [← henv, ← henv, projection_clock_read J₀ V z v] at hray
    rw [mul_comm (1 - δ)] at hray
    exact le_of_mul_le_mul_left hray hsucc
  obtain ⟨hbEnt, hbound⟩ := environment_clock_entropy J₀ v hv V ha' hb' z hz hδ hδhalf hp₀lt hray'
  have heq : entropy b = entropy a := by
    rw [entropy, hbEnt.2.2, ENNReal.toReal_ofReal hbEnt.2.1]
  have ha₁ := (abs_le.mp (entropy_triangle S hrec href)).1
  have ha₂ := (abs_le.mp (entropy_triangle (swapLegs S) href hrec)).1
  have haBound : |entropy ρ - entropy r| ≤ entropy a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdim : Module.finrank ℂ M.E = Module.finrank ℂ H.E * Module.finrank ℂ K₀.E := by
    rw [Module.finrank_eq_card_basis (productBasis S (stdOrthonormalBasis ℂ K₀.E)
      (stdOrthonormalBasis ℂ H.E)).toBasis, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_comm]
  change entropy b ≤ binaryEntropy p₀ + p₀ * Real.log (Module.finrank ℂ M.E) +
    binaryEntropy δ + δ * Real.log (Module.finrank ℂ E.E) at hbound
  rw [hdim, heq] at hbound
  have hmono := binaryEntropy_mono_small (sq_nonneg ‖(1 - J₀.right.pull (projector V)) v‖) hp₀ hp
  have hlog := mul_le_mul_of_nonneg_right hp₀
    (Real.log_natCast_nonneg (Module.finrank ℂ H.E * Module.finrank ℂ K₀.E))
  exact ⟨entropy r, (EntropyRead_isometry U hτ _).mpr (finiteEntropy r),
    haBound.trans (by linarith)⟩

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {body : Body.Calibration b}
variable {M : Body.Assignment f body} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- Return and conditional clock-ray estimates on every unit input suffice
for final entropy on the run's actual record, including mixed inputs. -/
theorem run_finalClockEntropy [FiniteDimensional ℂ E.E] (run : Run Q r)
    (D : Split Q.tape.H L N) (W : Iso Letters N)
    (hw : ∀ T, run.read.record.pull T = isometry W (D.left.pull T))
    (V : Iso E L) (z : E.E) (hz : ‖z‖ = 1) {p η : ℝ} (hp : p ≤ 1 / 2)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hreturn : ∀ u : Letters.E, ‖u‖ = 1 → ‖(1 - D.right.pull (projector V)) (W u)‖ ^ 2 ≤ p)
    (hray : ∀ u : Letters.E, ‖u‖ = 1 → 1 - η ≤
      (ev (NormedSpace.normalize (D.right.pull (projector V) (W u)))
        (D.right.pull (ScalarModel.outer (V z) (V z)))).re) :
    Page.finalEntropy run.read
      (binaryEntropy p + p * Real.log (3 * (run.occupiedLabels Finset.univ).card : ℕ) +
        (binaryEntropy η + η * Real.log (Module.finrank ℂ E.E))) := by
  intro ρ
  let s := run.occupiedLabels Finset.univ
  let U := fullOccupiedIso s
  have hs : isometry W (D.left.pull (projector U)) = 1 := by
    rw [← hw, fullOccupiedIso_projector run.occupiedRead.coords s]
    exact run.recordOccupied Finset.univ
  have hreturn' : (ρ.read (isometry W (D.right.pull (1 - projector V)))).re ≤ p := by
    have ha := finite_state_reading_le ρ (isometry W (D.right.pull (1 - projector V)))
      ((p : ℂ) • 1) (fun u hu => by
      rw [ev_isometry, ← environment_rejection_probability D (W u) _ (projector_star V),
        weighted_ev]
      have hOne : ev u (1 : Op Letters) = 1 := by simp [ev, inner_self_eq_norm_sq_to_K, hu]
      rw [hOne, mul_one, Complex.ofReal_re]
      exact hreturn u hu)
    change _ ≤ (ρ.read ((p : ℂ) • (1 : Op Letters))).re at ha
    rw [readScale, readOne ρ, mul_one, Complex.ofReal_re] at ha
    exact ha
  have hray' : (1 - η) * (ρ.read (isometry W (D.right.pull (projector V)))).re ≤
      (ρ.read (isometry W (D.right.pull (ScalarModel.outer (V z) (V z))))).re := by
    have ha := finite_state_reading_le ρ
      (((1 - η : ℝ) : ℂ) • isometry W (D.right.pull (projector V)))
      (isometry W (D.right.pull (ScalarModel.outer (V z) (V z)))) (fun u hu => by
      rw [weighted_ev, ev_isometry, ev_isometry, projection_clock_read D V z (W u)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [mul_comm (1 - η)]
      have hmass : 0 ≤ (ev (W u) (D.right.pull (projector V))).re := by
        rw [success_clock_weight D V (W u) ((W.norm_map u).trans hu)]
        exact sub_nonneg.mpr ((hreturn u hu).trans (hp.trans (by norm_num)))
      exact mul_le_mul_of_nonneg_left (hray u hu) hmass)
    simpa only [readScale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] using ha
  obtain ⟨τ, ht⟩ := channelState run.read.record ρ
  have ht' : Reduced (isometry W ∘ D.left.pull) ρ τ := fun T => by
    rw [← ht, hw, Function.comp_apply]
  obtain ⟨t, het, hbound⟩ := entropy_occupied_clock_output D W U hs ρ τ ht' V z hz hp hη hηhalf
    hreturn' hray'
  refine ⟨τ, _, t, fun T => (ht T).symm, finiteEntropy ρ, het, ?_⟩
  change _ ≤ binaryEntropy p + p * Real.log (Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) *
    Module.finrank ℂ (EuclideanSpace ℂ ↥s) : ℕ) + _ at hbound
  rwa [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_coe] at hbound

/-- Promote the two-scale bound to the driven endpoint rate at large radius. -/
theorem finalClockEntropy_rate {ε' : ℝ} (hε' : 0 < ε') (hε'₁ : ε' < 1) :
    ∀ᶠ R : ℝ in atTop,
      let p := R ^ (-17 / 4 + ε' / 8)
      let η := R ^ (-15 / 8 + ε' / 4)
      ∀ {P : Tape} (Y : Page.Readout P) (N K : ℕ), log2 N ≤ R ^ (2 + ε' / 8) →
        Real.log (K : ℝ) ≤ R ^ (ε' / 4) →
        Page.finalEntropy Y (binaryEntropy p + p * Real.log (3 * N : ℕ) +
          (binaryEntropy η + η * Real.log (K : ℝ))) →
        Page.finalEntropy Y (R ^ (-15 / 8 + ε')) := by
  filter_upwards [binaryEntropy_returnedClock_rate hε' hε'₁] with R hR
  dsimp only
  intro P Y N K hN hK hEntropy ρ
  obtain ⟨τ, u, v, hτ, hu, hv, h⟩ := hEntropy ρ
  exact ⟨τ, u, v, hτ, hu, hv, h.trans (hR.2.2.2.2 N K hN hK)⟩

end QG.Scalar.Records
