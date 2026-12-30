import QG.Scalar.BlackHoles.Records.OpticalTransport.PacketOccupationForcing
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltNormalization
import QG.Scalar.BlackHoles.Records.OpticalTransport.BeltFrequencyLeakage

/-! Normalized occupied forcing for the actual simultaneous in-flight belt columns. -/

noncomputable section

set_option maxHeartbeats 2000000

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Recognition
open QG.Canonical.RelayBank
open QG.Canonical.BH.Driven (Refinement)
open QG.Scalar.Geometry (amplitudeSpace)
open private occupationProductAt_hasDerivAt occupationProductAt_sub_norm_le_pow from
  QG.Scalar.BlackHoles.Records.OpticalTransport.PacketOccupationForcing
open private occupationList occupationNormalization from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

private theorem synthesis_norm_le_of_columns {ι : Type} [Fintype ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] amplitudeSpace) {η : ℝ} (hη : 0 ≤ η)
    (hT : ∀ i, ‖T (EuclideanSpace.basisFun ι ℂ i)‖ ≤ η) :
    ‖T‖ ≤ (Fintype.card ι : ℝ) * η := by
  let b := EuclideanSpace.basisFun ι ℂ
  apply T.opNorm_le_bound (by positivity)
  intro z
  have hz : T z = ∑ i, b.repr z i • T (b i) := by
    conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul]
  rw [hz]
  calc
    _ ≤ ∑ i, ‖b.repr z i • T (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, ‖z‖ * η := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      refine mul_le_mul ?_ (hT i) (norm_nonneg _) (norm_nonneg _)
      exact (PiLp.norm_apply_le (b.repr z) i).trans_eq (b.repr.norm_map z)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem occupationSubstitution_add_smul {c : Constants} {ι : Type}
    (x : Realized c) (v w e : ι → amplitudeSpace) (z : ℂ) (a : ι →₀ ℕ) :
    occupationSubstitution x v (fun i => z • w i + e i) a =
      z • occupationSubstitution x v w a + occupationSubstitution x v e a := by
  simp only [occupationSubstitution, ContinuousMultilinearMap.map_update_add,
    ContinuousMultilinearMap.map_update_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, smul_comm (occupationNormalization a) z]

private theorem occupationSubstitution_add {c : Constants} {ι : Type}
    (x : Realized c) (v w e : ι → amplitudeSpace) (a : ι →₀ ℕ) :
    occupationSubstitution x v (fun i => w i + e i) a =
      occupationSubstitution x v w a + occupationSubstitution x v e a := by
  simp only [occupationSubstitution, ContinuousMultilinearMap.map_update_add,
    Finset.sum_add_distrib, smul_add]

variable {c : Constants} {x : Realized c} {H : Harmonics} {δ : ℝ}
variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}

/-- The true one-particle belt frequency, in the time units of the moving
equation, before multiplying by mass for the realized energy graph. -/
def occupiedBeltFrequency (c : Constants) (H : Harmonics) (L : Route t) (hR : 0 < R)
    (u : t.Port) (q : ℝ) : amplitudeSpace :=
  physicalBeltFrequency c H (t.lineAt u) L.light (beltPacket L hR u q)

/-- The moving optical generator, including the literal carrier subtraction. -/
def occupiedBeltOpticalLeg (G : Belt x H L δ) (hR : 0 < R)
    (u : t.Port) (q : ℝ) : amplitudeSpace :=
  physicalBeltSynthesis c H (t.lineAt u) L.light
    (G.generator q (beltPacket L hR u q) - price t u • beltPacket L hR u q)

/-- The true physical error column, comprising the transmitted finite
equation defect and the omitted frequency of the actual belt leg. -/
def occupiedBeltResidualLeg (c : Constants) (H : Harmonics) (L : Route t) (hR : 0 < R)
    (u : t.Port) (q : ℝ) (e : (Dits L.light.n).E) : amplitudeSpace :=
  physicalBeltSynthesis c H (t.lineAt u) L.light e + Complex.I • occupiedBeltLeak c H L hR u q

/-- The normalized physical occupation of the raw in-flight belt list
obeys its true free graph and moving optical equation. A one-point
orthonormal repair supplies the exact reference normalization. -/
theorem occupiedBeltOccupation_forcing (G : Belt x H L δ) (hR : 0 < R)
    (S : Finset t.Port) (q : ℝ) (w : S → amplitudeSpace) (hw : Orthonormal ℂ w)
    (a : S →₀ ℕ) (e : S → (Dits L.light.n).E) {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hwv : ∀ u, ‖w u - occupiedBeltLeg c H L hR u q‖ ≤ η)
    (he : ∀ u : S, let v := beltPacket L hR u q
      ‖e u‖ + ‖occupiedBeltLeak c H L hR u q‖ ≤ ρ ∧
      HasDerivAt (beltPacket L hR u)
        (-Complex.I • (L.light.H v + G.generator q v - price t u • v) + e u) q) :
    let f := fun q' (u : S) => occupiedBeltLeg c H L hR u q'
    let A := occupationSubstitution x (f q) (fun u => occupiedBeltFrequency c H L hR u q) a
    let K := occupationSubstitution x (f q) (fun u => occupiedBeltOpticalLeg G hR u q) a
    let r := occupationSubstitution x (f q) (fun u => occupiedBeltResidualLeg c H L hR u q (e u)) a
    let N := a.sum (fun _ k => k)
    let m := (S.card : ℝ)
    Graph x.F.energy.operator (occupationProductAt x (f q) a) (c.mass • A) ∧
      HasDerivAt (fun q' => occupationProductAt x (f q') a) (-Complex.I • (A + K) + r) q ∧
      ‖r‖ ≤ (N : ℝ) * (1 + m * η) ^ (N - 1) * (m * ρ) ∧
      ‖occupationProductAt x (f q) a - occupationProductAt x w a‖ ≤
        (N : ℝ) * (1 + m * η) ^ (N - 1) * (m * η) := by
  let f := fun q' (u : S) => occupiedBeltLeg c H L hR u q'
  let W := fun u : S => occupiedBeltFrequency c H L hR u q
  let O := fun u : S => occupiedBeltOpticalLeg G hR u q
  let r := fun u : S => occupiedBeltResidualLeg c H L hR u q (e u)
  let b := EuclideanSpace.basisFun S ℂ
  let T := b.toBasis.constr ℂ w
  have hTb (u : S) : T (b u) = w u := b.toBasis.constr_basis ℂ _ u
  have hT : T ∘ b.toBasis = w := funext hTb
  let U := T.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (hT.symm ▸ hw)
  let V := (b.toBasis.constr ℂ (f q)).toContinuousLinearMap
  let E := (b.toBasis.constr ℂ r).toContinuousLinearMap
  have hVb (u : S) : V (b u) = f q u := b.toBasis.constr_basis ℂ _ u
  have hEb (u : S) : E (b u) = r u := b.toBasis.constr_basis ℂ _ u
  have hUr (u : S) : U (b u) = w u := hTb u
  have hVU : ‖V - U.toContinuousLinearMap‖ ≤ (S.card : ℝ) * η := by
    have hcol (u : S) : ‖(V - U.toContinuousLinearMap) (b u)‖ ≤ η := by
      change ‖V (b u) - U (b u)‖ ≤ η
      rw [hVb, hUr, norm_sub_rev]
      exact hwv u
    simpa only [Fintype.card_coe] using synthesis_norm_le_of_columns (V - U.toContinuousLinearMap) hη hcol
  have hV : ‖V‖ ≤ 1 + (S.card : ℝ) * η := by
    calc
      _ = ‖U.toContinuousLinearMap + (V - U.toContinuousLinearMap)‖ := by rw [add_sub_cancel]
      _ ≤ ‖U.toContinuousLinearMap‖ + ‖V - U.toContinuousLinearMap‖ := norm_add_le _ _
      _ ≤ _ := add_le_add U.norm_toContinuousLinearMap_le hVU
  have hE : ‖E‖ ≤ (S.card : ℝ) * ρ := by
    have hcol (u : S) : ‖E (b u)‖ ≤ ρ := by
      rw [hEb]
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometry.norm_map, norm_smul, Complex.norm_I, one_mul]
      exact (he u).1
    simpa only [Fintype.card_coe] using synthesis_norm_le_of_columns E hρ hcol
  have hd (u : S) : HasDerivAt (fun q' => f q' u) (-Complex.I • (W u + O u) + r u) q := by
    let p := beltPacket L hR u q
    let P := physicalBeltSynthesis c H (t.lineAt u) L.light
    have h := (P.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q (he u).2
    convert h using 1
    · rfl
    · change _ = P (-Complex.I • (L.light.H p + G.generator q p - price t u • p) + e u)
      rw [show L.light.H p + G.generator q p - price t u • p =
        L.light.H p + (G.generator q p - price t u • p) by abel, map_add, map_smul, map_add]
      change -Complex.I • (W u + O u) + (P (e u) + Complex.I • (W u - P (L.light.H p))) =
        -Complex.I • (P (L.light.H p) + O u) + P (e u)
      simp only [smul_add, smul_sub, neg_smul]
      abel
  have hf := occupationProductAt_hasDerivAt x a (v := f)
    (e := fun u => -Complex.I • (W u + O u) + r u) (fun u _ => hd u)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hgraph := occupationProductAt_energy_graph x (f q) (fun u => c.mass • W u) a
      (fun u _ => physicalBeltEnergy_rep c H (t.lineAt u) L.light (beltPacket L hR u q))
    have hs : occupationSubstitution x (f q) (fun u => c.mass • W u) a =
        c.mass • occupationSubstitution x (f q) W a := by
      change occupationSubstitution x (f q) (fun u => (c.mass : ℂ) • W u) a =
        (c.mass : ℂ) • occupationSubstitution x (f q) W a
      simp only [occupationSubstitution, ContinuousMultilinearMap.map_update_smul,
        ← Finset.smul_sum, smul_comm (occupationNormalization a) (c.mass : ℂ)]
    exact hs ▸ hgraph
  · rw [occupationSubstitution_add_smul, occupationSubstitution_add] at hf
    exact hf
  · have hb := occupationSubstitution_norm_le x U V E a
      (show 0 ≤ (S.card : ℝ) * η by positivity) hV
    dsimp only at hb
    rw [show (V ∘ b) = f q from funext hVb, show (E ∘ b) = r from funext hEb] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  · have hU : ‖U.toContinuousLinearMap‖ ≤ 1 + (S.card : ℝ) * η :=
      U.norm_toContinuousLinearMap_le.trans (le_add_of_nonneg_right (by positivity))
    have hc := occupationProductAt_sub_norm_le_pow x U V U.toContinuousLinearMap a
      (show 0 ≤ 1 + (S.card : ℝ) * η by positivity) hV hU
    have hdegree : (occupationList a).length = a.sum (fun _ k => k) := by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      rfl
    dsimp only at hc
    rw [show (V ∘ b) = f q from funext hVb,
      show (U.toContinuousLinearMap ∘ b) = w from funext hUr, hdegree] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left hVU (by positivity))

/-- Coefficient for the cubic bound on the number of eligible ports. -/
def activePortConstant (d : Mesh) : ℝ :=
  1 + 9 * ((d.list.card : ℝ) / d.δ) / τ₀ d

private theorem activePortConstant_nonneg (d : Mesh) : 0 ≤ activePortConstant d := by
  dsimp [activePortConstant]
  have hδ := d.positive.2.1
  have hτ := thermalTau_pos d
  positivity

/-- At one date the eligible ports lie in a common interval of length
nine belt widths. The full calendar may have additional idle rounds. -/
theorem occupiedBelt_active_card_le (L : Route t) (hR : 1 ≤ R) (hm : ∀ q, 0 ≤ L.m q)
    (S : Finset t.Port) (q : ℝ)
    (hq : ∀ u ∈ S, q ∈ Icc (relayLaunchFirst t u) (L.recv u)) :
    (S.card : ℝ) ≤ activePortConstant d * R ^ 3 := by
  have hR₀ := zero_lt_one.trans_le hR
  have hτ := thermalTau_pos d
  have hδ := d.positive.2.1
  have hC := activePortConstant_nonneg d
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp only [hS, Finset.card_empty, Nat.cast_zero]
    positivity
  let u := S.min' hS
  let v := S.max' hS
  have hu : u ∈ S := S.min'_mem hS
  have hv : v ∈ S := S.max'_mem hS
  have hdate : t.date v - t.date u ≤ 9 * Lw d R := by
    have hleft := (relayLaunch_margin t hR₀ v).1.le.trans (hq v hv).1
    have hright := (hq u hu).2.trans
      (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (route_receive_bound L hR₀ hm u).2))
    linarith
  have huv : u.val ≤ v.val := S.min'_le v hv
  let index : S → Fin (v.val - u.val + 1) := fun j =>
    ⟨j.val.val - u.val, Nat.lt_succ_of_le (Nat.sub_le_sub_right (S.le_max' j.val j.property) _)⟩
  have hinj : Function.Injective index := by
    intro i j hij
    have hi : u.val ≤ i.val.val := S.min'_le i.val i.property
    have hj : u.val ≤ j.val.val := S.min'_le j.val j.property
    have hz : i.val.val - u.val = j.val.val - u.val := congrArg Fin.val hij
    exact Subtype.ext (Fin.ext (by omega))
  have hn : S.card ≤ v.val - u.val + 1 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective index hinj
  have hslots : (t.slots : ℝ) ≤ ((d.list.card : ℝ) / d.δ) * R ^ 2 := by
    rw [thermalSlots_card t, Nat.cast_mul]
    have hlog : (Real.log R)^2 ≤ R^2 :=
      pow_le_pow_left₀ (Real.log_nonneg hR) (Real.log_le_self hR₀.le) _
    have hj : (jMax d R : ℝ) ≤ (Real.log R)^2 / d.δ :=
      Nat.floor_le (by positivity)
    calc
      _ ≤ (d.list.card : ℝ) * (R ^ 2 / d.δ) :=
        mul_le_mul_of_nonneg_left (hj.trans (div_le_div_of_nonneg_right hlog hδ.le)) (by positivity)
      _ = _ := by ring
  have hw : Lw d R ≤ R ^ 2 := by
    rw [Lw, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR (by
      have hζ := d.positive.2.2.1.2
      norm_num
      linarith)
  have hcount : ((v.val : ℝ) - u.val) * (τ₀ d * R) ≤ 9 * Lw d R * t.slots := by
    have hs : (0 : ℝ) < t.slots := Nat.cast_pos.mpr t.nonempty
    have heq : t.date v - t.date u = ((v.val : ℝ) - u.val) * (τ₀ d * R) / t.slots := by
      unfold Schedule.date
      ring
    rw [heq] at hdate
    exact (div_le_iff₀ hs).mp hdate
  have hcount' : (v.val : ℝ) - u.val ≤
      (9 * ((d.list.card : ℝ) / d.δ) / τ₀ d) * R ^ 3 := by
    have hm := (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num : 0 ≤ (9 : ℝ)))
      hslots (Nat.cast_nonneg _) (by positivity)).trans_eq
      (show 9 * R ^ 2 * (((d.list.card : ℝ) / d.δ) * R ^ 2) =
        (9 * ((d.list.card : ℝ) / d.δ) / τ₀ d * R ^ 3) * (τ₀ d * R) by
          field_simp)
    exact le_of_mul_le_mul_right (hcount.trans hm) (mul_pos hτ hR₀)
  calc
    _ ≤ (v.val : ℝ) - u.val + 1 := by
      have hn' : (S.card : ℝ) ≤ ((v.val - u.val + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hn
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub huv] using hn'
    _ ≤ activePortConstant d * R ^ 3 := by
      have hp : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR
      dsimp [activePortConstant]
      nlinarith only [hcount', hp]

private theorem twice_guard_le (d : Mesh) {R : ℝ} (hR : 1 ≤ R) :
    ((2 * QG.Canonical.RelayBank.guard d R : ℕ) : ℝ) ≤ 4 * R := by
  have hloan : loan d.ζ R ≤ R := by
    unfold loan
    nth_rw 2 [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith [d.positive.2.2.1.2])
  rw [Nat.cast_mul, Nat.cast_ofNat, QG.Canonical.RelayBank.guard]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ loan d.ζ R from Real.rpow_nonneg (by linarith) _)
  linarith

private theorem one_add_pow_pred_le_exp {η : ℝ} (hη : 0 ≤ η) (N : ℕ)
    (hN : (N : ℝ) * η ≤ 1) :
    (1 + η) ^ (N - 1) ≤ Real.exp 1 := by
  calc
    _ ≤ (1 + η) ^ N := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
    _ ≤ Real.exp η ^ N := pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp η) _
    _ = Real.exp ((N : ℝ) * η) := (Real.exp_nat_mul η N).symm
    _ ≤ _ := Real.exp_le_exp.mpr hN

private theorem mul_rpow_le_of_exponent {R a b C D : ℝ} (hR : 1 ≤ R)
    (hC : 0 ≤ C) (hD : 0 ≤ D) {e : ℝ} (he : a + b ≤ e) :
    (C * R ^ a) * (D * R ^ b) ≤ (C * D) * R ^ e := by
  calc
    _ = (C * D) * (R ^ a * R ^ b) := by ring
    _ = (C * D) * R ^ (a + b) := by rw [← Real.rpow_add (zero_lt_one.trans_le hR)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR he) (mul_nonneg hC hD)

/-- The literal selected in-flight list admits a one-point Gram polar, and
the true normalized raw word solves the occupied optical equation with
rapid uniform Hilbert residual for all words up to twice the number guard.
The same estimate controls the distance to the polar word at that date. -/
theorem eventually_occupiedBeltOccupation_forcing (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (O : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR O
        ∀ {c : Constants} {x : Realized c} {H : Harmonics} {δ : ℝ}
          (G : Belt x H L δ) (S : Finset t.Port) (q : ℝ),
          (∀ u ∈ S, q ∈ Icc (relayLaunchFirst t u) (L.recv u)) →
          let f := fun q' (u : S) => occupiedBeltLeg c H L hR u q'
          ∃ w : S → amplitudeSpace, Orthonormal ℂ w ∧
            (∀ u, w u ∈ Submodule.span ℂ (range (f q))) ∧
            ∃ e : S → (Dits L.light.n).E, ∀ a : S →₀ ℕ,
              a.sum (fun _ k => k) ≤ 2 * QG.Canonical.RelayBank.guard d R →
              let A := occupationSubstitution x (f q) (fun u => occupiedBeltFrequency c H L hR u q) a
              let K := occupationSubstitution x (f q) (fun u => occupiedBeltOpticalLeg G hR u q) a
              let r := occupationSubstitution x (f q) (fun u => occupiedBeltResidualLeg c H L hR u q (e u)) a
              Graph x.F.energy.operator (occupationProductAt x (f q) a) (c.mass • A) ∧
                HasDerivAt (fun q' => occupationProductAt x (f q') a) (-Complex.I • (A + K) + r) q ∧
                ‖r‖ ≤ C * R ^ (-M) ∧
                ‖occupationProductAt x (f q) a - occupationProductAt x w a‖ ≤ C * R ^ (-M) := by
  classical
  let P := activePortConstant d
  have hP : 0 ≤ P := activePortConstant_nonneg d
  let T := max M 0 + 12
  obtain ⟨Cg, hCg, hg⟩ := eventually_occupiedBelt_normalize d U B T
  obtain ⟨Cd, hCd, hd⟩ := eventually_drivenFlight_belt_equation d U B T
  obtain ⟨Cl, hCl, hl⟩ := eventually_drivenFlight_belt_frequency_leak d U B T
  let D := Cd + Cl
  have hD : 0 ≤ D := add_nonneg hCd hCl
  let G₀ := P ^ 2 * Cg
  let G₁ := 4 * (P * G₀)
  have hG₀ : 0 ≤ G₀ := by positivity
  have hG₁ : 0 ≤ G₁ := by positivity
  have hsmall₀ : ∀ᶠ R : ℝ in atTop, G₀ * R ^ (-1 : ℝ) < 1 := by
    have h : Tendsto (fun R : ℝ => G₀ * R ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) by norm_num)).const_mul G₀
    exact h.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hsmall₁ : ∀ᶠ R : ℝ in atTop, G₁ * R ^ (-1 : ℝ) < 1 := by
    have h : Tendsto (fun R : ℝ => G₁ * R ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) by norm_num)).const_mul G₁
    exact h.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  refine ⟨Real.exp 1 * (4 * (P * D) + G₁), by positivity, ?_⟩
  filter_upwards [hg, hd, hl, hsmall₀, hsmall₁, eventually_ge_atTop (1 : ℝ)] with
    R hg hd hl hsmall₀ hsmall₁ hR₁
  intro F s₀ t hR hgap O hmass
  dsimp only
  let L := drivenRoute t U hR O
  intro c x H δ G S q hq
  let m := (S.card : ℝ)
  let η := m ^ 2 * (Cg * R ^ (-T))
  let ρ := D * R ^ (-T)
  have hm : m ≤ P * R ^ (3 : ℝ) := by
    rw [show R ^ (3 : ℝ) = R ^ (3 : ℕ) from Real.rpow_natCast R 3]
    exact occupiedBelt_active_card_le L hR₁ (fun q' => ((delayedEnergy_law t U hR).2.2 q').1) S q hq
  have hη : 0 ≤ η := by positivity
  have hρ : 0 ≤ ρ := by positivity
  have heta : η ≤ G₀ * R ^ (6 - T) := by
    have hm' : m ^ 2 ≤ P ^ 2 * R ^ (6 : ℝ) := by
      calc
        _ ≤ (P * R ^ (3 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hm _
        _ = _ := by
          rw [mul_pow, ← Real.rpow_mul_natCast hR.le]
          norm_num
    exact (mul_le_mul_of_nonneg_right hm' (by positivity)).trans
      (mul_rpow_le_of_exponent hR₁ (by positivity) hCg (by linarith))
  have hηsmall : η < 1 :=
    (heta.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp [T]; linarith [le_max_right M 0])) hG₀)).trans_lt
      hsmall₀
  obtain ⟨w, hw, hspan, hwv⟩ := hg t hR hgap O hmass c H S q hq hηsmall
  choose e he using fun u : S => hd t hR hgap O hmass G u q (hq u u.property)
  refine ⟨w, hw, hspan, e, ?_⟩
  intro a ha
  let N := a.sum (fun _ k => k)
  have hN : (N : ℝ) ≤ 4 * R ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (Nat.cast_le.mpr ha).trans (twice_guard_le d hR₁)
  have hEq := occupiedBeltOccupation_forcing G hR S q w hw a e hη hρ hwv (fun u => by
    refine ⟨?_, (he u).2⟩
    calc
      _ ≤ Cd * R ^ (-T) + Cl * R ^ (-T) := add_le_add (he u).1 (by
        dsimp only [occupiedBeltLeak]
        rw [physicalBeltFrequency_projection_error]
        exact hl t hR hgap O hmass u q (hq u u.property))
      _ = ρ := by simp [ρ, D, add_mul])
  obtain ⟨hgraph, hdiff, hr, hcmp⟩ := hEq
  have hbudget : (N : ℝ) * (m * η) ≤ G₁ * R ^ (10 - T) := by
    have h₁ : m * η ≤ (P * G₀) * R ^ (9 - T) :=
      (mul_le_mul hm heta hη (by positivity)).trans
        (mul_rpow_le_of_exponent hR₁ hP hG₀ (by linarith))
    exact (mul_le_mul hN h₁ (by positivity) (by positivity)).trans
      (mul_rpow_le_of_exponent hR₁ (by norm_num) (by positivity) (by linarith))
  have hpenalty : (N : ℝ) * (m * η) ≤ 1 := by
    refine (hbudget.trans (mul_le_mul_of_nonneg_left ?_ hG₁)).trans hsmall₁.le
    exact Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp [T]; linarith [le_max_right M 0])
  have hpow := one_add_pow_pred_le_exp (show 0 ≤ m * η by positivity) N hpenalty
  have hres : (N : ℝ) * (m * ρ) ≤ (4 * (P * D)) * R ^ (-M) := by
    have h₁ : m * ρ ≤ (P * D) * R ^ (3 - T) :=
      (mul_le_mul_of_nonneg_right hm hρ).trans
        (mul_rpow_le_of_exponent hR₁ hP hD (by linarith))
    exact (mul_le_mul hN h₁ (by positivity) (by positivity)).trans
      (mul_rpow_le_of_exponent hR₁ (by norm_num) (by positivity)
        (show 1 + (3 - T) ≤ -M by dsimp [T]; linarith [le_max_left M 0]))
  have hcompare : (N : ℝ) * (m * η) ≤ G₁ * R ^ (-M) :=
    hbudget.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₁
      (by dsimp [T]; linarith [le_max_left M 0])) hG₁)
  have hfinal {s K : ℝ} (hs : 0 ≤ s) (hK : K ≤ 4 * (P * D) + G₁)
      (h : (N : ℝ) * s ≤ K * R ^ (-M)) :
      (N : ℝ) * (1 + m * η) ^ (N - 1) * s ≤
        Real.exp 1 * (4 * (P * D) + G₁) * R ^ (-M) := by
    calc
      _ = (1 + m * η) ^ (N - 1) * ((N : ℝ) * s) := by ring
      _ ≤ Real.exp 1 * (K * R ^ (-M)) :=
        mul_le_mul hpow h (by positivity) (Real.exp_nonneg _)
      _ ≤ Real.exp 1 * ((4 * (P * D) + G₁) * R ^ (-M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (by positivity)) (Real.exp_nonneg _)
      _ = _ := by ring
  exact ⟨hgraph, hdiff, hr.trans (hfinal (by positivity) (le_add_of_nonneg_right hG₁) hres),
    hcmp.trans (hfinal (by positivity) (le_add_of_nonneg_left (by positivity)) hcompare)⟩

end QG.Scalar.Records
