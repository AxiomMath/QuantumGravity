import QG.Scalar.BlackHoles.Binding.Pressure.FillingCount
import QG.Scalar.BlackHoles.Records.Memory.JoinOnlyEntropy

/-! Weighted occupation counting for an identified join complement. -/

noncomputable section
open Filter
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open QG.Scalar.Binding (affordableOccupations affordableOccupations_log_card_le)

/-- At inverse temperature `β ≥ 1`, the log partition function is bounded
by the heat trace at inverse temperature one and an explicit decaying factor. -/
theorem join_heat_partition_le {ι : Type*} [Fintype ι] (price : ι → ℝ)
    (hp : ∀ j, 1 ≤ price j) {β : ℝ} (hβ : 1 ≤ β) :
    (∑ j, -Real.log (1 - Real.exp (-(β * price j)))) ≤
      2 * Real.exp (1 - β) * ∑ j, Real.exp (-price j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let q := Real.exp (-(β * price j))
  have hq₀ : 0 < q := Real.exp_pos _
  have hq : q ≤ 1 / 2 := by
    have harg : -(β * price j) ≤ -1 :=
      neg_le_neg (one_le_mul_of_one_le_of_one_le hβ (hp j))
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by
      simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
    apply (Real.exp_le_exp.mpr harg).trans
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp
  have hden : 0 < 1 - q := by linarith only [hq]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hden)
  rw [Real.log_inv] at hlog
  have hsimple : (1 - q)⁻¹ - 1 ≤ 2 * q := by
    have hmult : 1 - (1 - q) ≤ (2 * q) * (1 - q) := by
      nlinarith only [mul_nonneg hq₀.le (show 0 ≤ 1 - 2 * q by linarith only [hq])]
    have hx := (div_le_iff₀ hden).mpr hmult
    simpa only [sub_div, div_self hden.ne', one_div] using hx
  have hweight : q ≤ Real.exp (1 - β) * Real.exp (-price j) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr (hp j))]
  exact hlog.trans (hsimple.trans (by linarith only [hweight]))

/-- A finite positive-weight heat cutoff on the nonprompt modes and a finite
prompt carrier give a common good set after an explicit embedding into the
actual charged join register. The embedding includes only accepted vectors. -/
def joinHeatGood {ι κ I : Type*} [Fintype ι] [Fintype κ] [Fintype I]
    {accepted : Finset (ι → ℕ)}
    (place : (↥accepted × κ) ↪ I) : Finset I := Finset.univ.map place

/-- The good support pays the heat cutoff and the prompt log dimension.
Accepted occupations may be a strict subset of the physical cutoff. -/
theorem joinHeatGood_log_card_le {ι κ I : Type*} [Fintype ι] [Fintype κ] [Fintype I]
    [Nonempty κ] {price : ι → ℝ} {W β : ℝ} {accepted : Finset (ι → ℕ)}
    (ha : accepted.Nonempty) (hsub : accepted ⊆ affordableOccupations price W)
    (hp : ∀ j, 1 ≤ price j) (hW : 0 ≤ W) (hβ : 1 ≤ β)
    (place : (↥accepted × κ) ↪ I) :
    Real.log (joinHeatGood place).card ≤
      β * W + 2 * Real.exp (1 - β) * ∑ j, Real.exp (-price j) + Real.log (Fintype.card κ) := by
  rw [joinHeatGood, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  have hcard : 0 < (accepted.card : ℝ) := Nat.cast_pos.mpr ha.card_pos
  have hk : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.log_mul hcard.ne' hk.ne']
  refine add_le_add_left ((Real.log_le_log hcard (Nat.cast_le.mpr (Finset.card_le_card hsub))).trans ?_) _
  exact (affordableOccupations_log_card_le (fun j => zero_lt_one.trans_le (hp j))
    (zero_lt_one.trans_le hβ) hW).trans (add_le_add_right (join_heat_partition_le price hp hβ) _)

/-- Restoring the whole finite prompt carrier needs at most `m` modes, each
with at most `n+1` digit values. This includes every admitted prompt section. -/
theorem joinPrompt_log_card_le {κ : Type*} [Fintype κ] [Nonempty κ] {m n : ℕ}
    (digits : κ ↪ (Fin m → Fin (n + 1))) :
    Real.log (Fintype.card κ) ≤ m * Real.log ((n : ℝ) + 1) := by
  have hc := Fintype.card_le_of_injective digits digits.injective
  simp only [Fintype.card_fun, Fintype.card_fin] at hc
  have hpos : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : (Fintype.card κ : ℝ) ≤ ((n : ℝ) + 1) ^ m := by exact_mod_cast hc
  have hd := Real.log_le_log hpos hcast
  rwa [Real.log_pow] at hd

/-- The prompt section index and restored number index can carry different
caps on the same finite prompt modes. Total-number caps embed in these boxes. -/
theorem joinPromptSections_log_card_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {m sectionCap restoreCap : ℕ}
    (digits : κ ↪ ((Fin m → Fin (sectionCap + 1)) × (Fin m → Fin (restoreCap + 1)))) :
    Real.log (Fintype.card κ) ≤
      m * (Real.log ((sectionCap : ℝ) + 1) + Real.log ((restoreCap : ℝ) + 1)) := by
  have hc := Fintype.card_le_of_injective digits digits.injective
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
  have hpos : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : (Fintype.card κ : ℝ) ≤
      ((sectionCap : ℝ) + 1) ^ m * ((restoreCap : ℝ) + 1) ^ m := by exact_mod_cast hc
  have hd := Real.log_le_log hpos hcast
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← mul_add] at hd

/-- A fixed heat-trace density bound suffices for an arbitrarily small
scaled log rank. Choose `β` before the positive cutoff margin, keeping the
prompt dimension as a separate measured charge. -/
theorem joinHeat_select_cutoff {K η : ℝ} (hη : 0 < η) :
    ∃ β ≥ (1 : ℝ), ∃ w > (0 : ℝ),
      ∀ {ι κ I : Type} [Fintype ι] [Fintype κ] [Fintype I] [Nonempty κ]
        {price : ι → ℝ} {R W : ℝ} {accepted : Finset (ι → ℕ)},
        accepted.Nonempty → accepted ⊆ affordableOccupations price W →
        (∀ j, 1 ≤ price j) → 0 ≤ W → W ≤ w * R ^ 2 →
        (∑ j, Real.exp (-price j)) ≤ K * R ^ 2 →
        Real.log (Fintype.card κ) ≤ η / 3 * R ^ 2 →
        ∀ (place : (↥accepted × κ) ↪ I),
          Real.log (joinHeatGood place).card ≤ η * R ^ 2 := by
  have hexp : Tendsto (fun β : ℝ => 2 * Real.exp (1 - β) * K) atTop (𝓝 0) := by
    have h : Tendsto (fun β : ℝ => Real.exp (-β)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hf := (h.const_mul (2 * Real.exp 1)).mul_const K
    simp only [mul_zero, zero_mul] at hf
    refine hf.congr' (Eventually.of_forall fun β => ?_)
    change 2 * Real.exp 1 * Real.exp (-β) * K = 2 * Real.exp (1 - β) * K
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have hev := (eventually_ge_atTop (1 : ℝ)).and (hexp.eventually_lt_const (show 0 < η / 3 by positivity))
  obtain ⟨β, hβ, hb⟩ := hev.exists
  let w := η / (3 * β)
  refine ⟨β, hβ, w, by positivity, ?_⟩
  intro ι κ I _ _ _ _ price R W accepted ha hs hp hW hcut htrace hprompt place
  have hterm₁ : β * W ≤ η / 3 * R ^ 2 := by
    have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
    calc
      _ ≤ β * (w * R ^ 2) := mul_le_mul_of_nonneg_left hcut hβ₀.le
      _ = _ := by dsimp only [w]; field_simp
  have hterm₂ : 2 * Real.exp (1 - β) * (∑ j, Real.exp (-price j)) ≤ η / 3 * R ^ 2 := by
    calc
      _ ≤ (2 * Real.exp (1 - β)) * (K * R ^ 2) := mul_le_mul_of_nonneg_left htrace (by positivity)
      _ = _ * R ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb.le (sq_nonneg R)
  exact (joinHeatGood_log_card_le ha hs hp hW hβ place).trans
    (by linarith only [hterm₁, hterm₂, hprompt, mul_nonneg hη.le (sq_nonneg R)])

private theorem mounted_basis_projection_norm_le {I : Type} [Fintype I] {H : Hilbert}
    (mount : Iso (Register I) H) (basis : OrthonormalBasis I ℂ (Register I).E)
    (bad : Finset I) :
    ‖oneKraus mount.toContinuousLinearMap.adjoint
      (∑ j ∈ bad, outer (basis j) (basis j))‖ ≤ 1 := by
  let P : Op (Register I) := ∑ j ∈ bad, outer (basis j) (basis j)
  have hcoord (x : (Register I).E) (j : I) :
      ⟪basis j, P x⟫_ℂ = if j ∈ bad then ⟪basis j, x⟫_ℂ else 0 := by
    let a (k : I) : ℂ := if k ∈ bad then ⟪basis k, x⟫_ℂ else 0
    have hPx : P x = ∑ k, a k • basis k := by
      simp only [P, sum_apply, ScalarModel.outer, InnerProductSpace.rankOne_apply, a, ite_smul,
        zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hPx]
    exact basis.orthonormal.inner_right_fintype a j
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← basis.sum_sq_norm_inner_right (P x), ← basis.sum_sq_norm_inner_right x]
    exact Finset.sum_le_sum fun j _ => by
      rw [hcoord]
      by_cases hj : j ∈ bad <;> simp [hj]
  let U := mount.toContinuousLinearMap
  have hU : ‖U‖ ≤ 1 := mount.norm_toContinuousLinearMap_le
  have hUa : ‖U.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hU
  change ‖U.adjoint.adjoint.comp (P.comp U.adjoint)‖ ≤ 1
  rw [ContinuousLinearMap.adjoint_adjoint]
  calc
    _ ≤ ‖U‖ * ‖P.comp U.adjoint‖ := U.opNorm_comp_le _
    _ ≤ 1 * (1 * 1) := mul_le_mul hU
      ((P.opNorm_comp_le _).trans (mul_le_mul hP hUa (norm_nonneg _) zero_le_one))
      (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- The rejection effect mounted in the actual charged join cut. It uses
the whole complement of the embedded support in the supplied basis.
Physical overflow vectors must be accounted for in that basis. -/
def joinHeatRejectedEffect (V : Run Q r) {ι κ : Type} [Fintype ι] [Fintype κ]
    {accepted : Finset (ι → ℕ)}
    (place : (↥accepted × κ) ↪ ↥(centralFinalCutLabels V (joinOnlyPart Q)))
    (basis : OrthonormalBasis ↥(centralFinalCutLabels V (joinOnlyPart Q)) ℂ
      (Register ↥(centralFinalCutLabels V (joinOnlyPart Q))).E) :
    Op (V.read.d.H (joinOnlyPart Q)) :=
  let S := joinOnlyPart Q
  let L := centralFinalCutLabels V S
  let I := occupiedIso V.occupiedRead.coords L
  letI : DecidableEq ↥L := Classical.decEq _
  oneKraus I.toContinuousLinearMap.adjoint
    (∑ j ∈ (joinHeatGood place)ᶜ, outer (basis j) (basis j))

/-- An identified heat and prompt support gives an entropy estimate on the
literal charged join register. The Born premise uses the centered mounted
effect on the whole input state. -/
theorem joinOnly_entropy_of_heat_support (V : Run Q r) (hc : V.charge ε)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ]
    {accepted : Finset (ι → ℕ)} (ha : accepted.Nonempty)
    (place : (↥accepted × κ) ↪ ↥(centralFinalCutLabels V (joinOnlyPart Q)))
    (basis : OrthonormalBasis ↥(centralFinalCutLabels V (joinOnlyPart Q)) ℂ
      (Register ↥(centralFinalCutLabels V (joinOnlyPart Q))).E)
    {e rank budget : ℝ}
    (hborn : (ρ.read (V.inverse.read 0
      (V.read.d.read (joinOnlyPart Q) (joinHeatRejectedEffect V place basis)))).re ≤ e)
    (hrank : Real.log (joinHeatGood place).card ≤ rank)
    (hbudget : (Real.log 2 + rank + (e + R ^ (-15/8 + ε)) *
      Real.log (centralFinalCutLabels V (joinOnlyPart Q)).card) / R ^ 2 ≤ budget) :
    ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧ t / R ^ 2 ≤ budget := by
  refine joinOnly_entropy_of_centered_rank V hc hν (budget := budget) ?_
  have hgood : (joinHeatGood place).Nonempty := by
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v⟩ := ‹Nonempty κ›
    exact ⟨place (⟨u, hu⟩, v), Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  refine ⟨basis, joinHeatGood place, e, hgood, ?_, ?_, ?_⟩
  · exact mounted_basis_projection_norm_le _ basis _
  · exact hborn
  · exact (div_le_div_of_nonneg_right
      (add_le_add (add_le_add le_rfl hrank) le_rfl) (sq_nonneg R)).trans hbudget

set_option maxHeartbeats 1500000 in
/-- The heat cutoff is chosen before the radius. At fixed refinement,
mesh and starting mass bound, the conclusion is uniform in the installed
plan, draw, accepted support and logical state. The prompt rank and the
Born probability on the mounted complement are the physical inputs. -/
theorem eventually_joinOnly_entropy_of_heat_support (U : Refinement)
    {M₀ K η : ℝ} (hM : 0 ≤ M₀) (hη : 0 < η) :
    ∃ w > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
        {r : Q.Settings} (V : Run Q r), Q.uniform U → V.charge ε → ε ≤ 1 / 8 →
        massLevel d R Q.start / R ≤ M₀ →
        ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ]
          {price : ι → ℝ} {W : ℝ} {accepted : Finset (ι → ℕ)},
          accepted.Nonempty → accepted ⊆ affordableOccupations price W →
          (∀ j, 1 ≤ price j) → 0 ≤ W → W ≤ w * R ^ 2 →
          (∑ j, Real.exp (-price j)) ≤ K * R ^ 2 →
          Real.log (Fintype.card κ) ≤ η / 2 / 3 * R ^ 2 →
          ∀ (place : (↥accepted × κ) ↪ ↥(centralFinalCutLabels V (joinOnlyPart Q)))
            (basis : OrthonormalBasis ↥(centralFinalCutLabels V (joinOnlyPart Q)) ℂ
              (Register ↥(centralFinalCutLabels V (joinOnlyPart Q))).E)
            (ρ : State Letters) (ν : State Q.tape.H), Reduced V.read.record.pull ρ ν →
            (ρ.read (V.inverse.read 0
              (V.read.d.read (joinOnlyPart Q) (joinHeatRejectedEffect V place basis)))).re ≤
                R ^ (-(1 / 2 : ℝ)) →
            ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧ t / R ^ 2 ≤ η := by
  obtain ⟨_, _, w, hw, hcutoff⟩ := joinHeat_select_cutoff (K := K)
    (show 0 < η / 2 by positivity)
  refine ⟨w, hw, ?_⟩
  let D := (U.bound + M₀ / d.δ) * (Real.log (U.bound + 1) + 8 * U.bound) + 2 * Real.log 2
  let e (R : ℝ) := R ^ (-(1 / 2 : ℝ)) + R ^ (-(7 / 4 : ℝ))
  have hconst : Tendsto (fun R : ℝ => Real.log 2 / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have htail : Tendsto (fun R : ℝ => e R * (D * R ^ (9 / 4 : ℝ)) / R ^ 2) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).add
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ)))).const_mul D
    simp only [add_zero, mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hs : R ^ (-(1 / 2 : ℝ)) * R ^ (9 / 4 : ℝ) / R ^ 2 = R ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hR, ← Real.rpow_natCast, ← Real.rpow_sub hR]
      norm_num
    have hc : R ^ (-(7 / 4 : ℝ)) * R ^ (9 / 4 : ℝ) / R ^ 2 = R ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hR, ← Real.rpow_natCast, ← Real.rpow_sub hR]
      norm_num
    rw [← hs, ← hc]
    dsimp only [e]
    ring
  have htotal : Tendsto (fun R => (Real.log 2 + e R * (D * R ^ (9 / 4 : ℝ))) / R ^ 2)
      atTop (𝓝 0) := by
    simp only [add_div]
    simpa only [add_zero] using hconst.add htail
  filter_upwards [eventually_ge_atTop (1 : ℝ), htotal.eventually_lt_const
    (show 0 < η / 2 by positivity)] with R hR hsmall
  intro h ε C δ Q r V hU hc hε hstart ι κ _ _ _ price W accepted ha hs hp hW hcut ht hprompt
    place basis ρ ν hν hborn
  have hR₀ := zero_lt_one.trans_le hR
  let L := centralFinalCutLabels V (joinOnlyPart Q)
  have hL : 0 ≤ Real.log (L.card : ℝ) := by
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v⟩ := ‹Nonempty κ›
    have hpos := Finset.card_pos.mpr (⟨(place (⟨u, hu⟩, v)).val,
      (place (⟨u, hu⟩, v)).property⟩ : L.Nonempty)
    exact Real.log_nonneg (by exact_mod_cast hpos)
  have hrank := centralFinalCutLabels_log_rank V (joinOnlyPart Q) U hU hc hR hε hM hstart
  have hclk : R ^ (-15 / 8 + ε) ≤ R ^ (-(7 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hε])
  have he : 0 ≤ e R := by dsimp only [e]; positivity
  have htail_le : (R ^ (-(1 / 2 : ℝ)) + R ^ (-15 / 8 + ε)) * Real.log (L.card : ℝ) ≤
      e R * (D * R ^ (9 / 4 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hclk) hL).trans
      (mul_le_mul_of_nonneg_left hrank he)
  refine joinOnly_entropy_of_heat_support V hc hν ha place basis hborn
    (hcutoff ha hs hp hW hcut ht hprompt place) ?_
  calc
    _ ≤ (Real.log 2 + η / 2 * R ^ 2 + e R * (D * R ^ (9 / 4 : ℝ))) / R ^ 2 :=
      div_le_div_of_nonneg_right (add_le_add le_rfl htail_le) (sq_nonneg R)
    _ = η / 2 + (Real.log 2 + e R * (D * R ^ (9 / 4 : ℝ))) / R ^ 2 := by
      rw [show Real.log 2 + η / 2 * R ^ 2 + e R * (D * R ^ (9 / 4 : ℝ)) =
        η / 2 * R ^ 2 + (Real.log 2 + e R * (D * R ^ (9 / 4 : ℝ))) by ring, add_div]
      rw [mul_div_cancel_right₀ _ (ne_of_gt (sq_pos_of_pos hR₀))]
    _ ≤ η := by linarith only [hsmall]

end QG.Scalar.Records
