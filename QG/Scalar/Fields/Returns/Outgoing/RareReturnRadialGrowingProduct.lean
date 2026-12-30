import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingSplice
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingShift
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration

/-! The two signs of the actual radial comparison on a growing joint clip. -/

noncomputable section
open Filter Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering QG.Spectral Recognition Canonical LogMass RadialGroup Boson

open private rareReturn_flow_displacement_le rareReturn_insert_displacement_in_low
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow
open private rareReturn_graph_pair_add rareReturn_shift_weight_registered
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialProductWeight
open private rareReturn_radialGrowingPrice_nonneg from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingSplice
open private rareReturn_group_symm from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWeightedFlow
open private rareReturn_full_collision_band_count rareReturn_cutoff_sup
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ} {w : ℕ → Option ℝ} {full : Bool}

private theorem rareReturn_growing_price_dominates {ρ h : ℝ} (_hh : 0 ≤ h) (N : ℕ) :
    h^(1-ρ) ≤ rareReturn_radialGrowingPrice ρ h N := by
  unfold rareReturn_radialGrowingPrice
  exact le_add_of_nonneg_right (by positivity)

private theorem rareReturn_lowerClock_insert_hilbert_growing (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w) (F : Flow x)
    (hF : F.entries (LowerClock.splice p A ϑ d B T.op)) {δ C ρ : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ η > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ (N : ℕ) {u : x.H.E}, boundedEnergy x h u → finiteCount x N u → ∀ {t : ℝ}, |t| ≤ 1 →
        ‖F.run t u - u‖ ≤ M * rareReturn_radialGrowingPrice ρ h N * ‖u‖ := by
  obtain ⟨η, hη, M, hM, hbound⟩ := rareReturn_lowerClock_spliceColumn_growing G hA hS hrows
    g T hscreen hδ hC (by norm_num : (0 : ℝ) ≤ 0) hsmall hρ hρ₁
  refine ⟨η, hη, M, hM, ?_⟩
  intro h hh N u hu hN t ht
  let a : collisionCoreSubmodule x := ⟨u, N, h, hu, hN⟩
  have ha := (hbound hh N a hu hN).2.1
  exact (rareReturn_flow_displacement_le F
    (rareReturn_lowerClock_insert_derivative G hA hS hrows g T F hF a) t).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ht).trans ha)

private theorem rareReturn_lowerClock_insert_weighted_growing (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w) (F : Flow x)
    (hF : F.entries (LowerClock.splice p A ϑ d B T.op))
    {δ C q K : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hsmall : LowerClockSmallGraph x δ C) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hW : ∀ t, |t| ≤ 1 → ∀ v, ‖rareReturn_lowerWeight x B q (F.run t v)‖ ≤
      K * ‖rareReturn_lowerWeight x B q v‖) :
    ∃ η > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ (N : ℕ) {u : x.H.E}, boundedEnergy x h u → finiteCount x N u → ∀ {t : ℝ}, |t| ≤ 1 →
        ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (F.run t u - u) z ∧
          ‖z‖ ≤ h^q * (M * rareReturn_radialGrowingPrice ρ h N * ‖u‖) := by
  obtain ⟨η, hη, M, hM, hbound⟩ := rareReturn_lowerClock_spliceColumn_growing G hA hS hrows
    g T hscreen hδ hC hq hsmall hρ hρ₁
  refine ⟨min η (B / Real.exp 1), lt_min hη (div_pos G.energy.1 (Real.exp_pos _)),
    K * (Real.exp 1)^q * M, by positivity, ?_⟩
  intro h hh N u hu hN t ht
  let a : collisionCoreSubmodule x := ⟨u, N, h, hu, hN⟩
  let y := lowerClock_spliceAction g T G a
  obtain ⟨hyE, _, z, hz, hzn⟩ := hbound ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ N a hu hN
  have hB : Real.exp 1 * h ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ (Real.exp_pos 1)).mp (hh.2.trans (min_le_right _ _))
  have hyGraph := rareReturn_lowerWeight_graph hq (boundedEnergy_mono hB hyE)
  have hyW : rareReturn_lowerWeight x B q y = z := graphUnique hyGraph hz
  let v := F.run t u - u
  have hv : boundedEnergy x B v := by
    have hl := rareReturn_insert_displacement_in_low G hA hS hrows g T F hF t u
    change LowerClock.low x B v = v at hl
    rw [← hl]
    exact LowerClock.low_boundedEnergy B v
  refine ⟨_, rareReturn_lowerWeight_graph hq hv, ?_⟩
  have hn := rareReturn_flow_weighted_displacement F (rareReturn_lowerWeight x B q) hW
    (rareReturn_lowerClock_insert_derivative G hA hS hrows g T F hF a) ht
  change ‖rareReturn_lowerWeight x B q v‖ ≤ |t| * (K * ‖rareReturn_lowerWeight x B q y‖) at hn
  rw [hyW] at hn
  refine hn.trans ((mul_le_of_le_one_left (mul_nonneg hK (norm_nonneg z)) ht).trans ?_)
  refine (mul_le_mul_of_nonneg_left hzn hK).trans_eq ?_
  change K * ((Real.exp 1 * h)^q * (M * rareReturn_radialGrowingPrice ρ h N * ‖u‖)) = _
  rw [Real.mul_rpow (Real.exp_nonneg _) hh.1.le]
  ring

theorem rareReturn_lowerClock_product_growing
    (R : LowerClock.Data p A ϑ d B) (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full)
    (hscreen : OccupationRadialRestScreen x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (hB : 0 < B) (hhalf : B ≤ c.mass/2) (hR : R.shifts = hardShiftData c hB hhalf)
    {δ C q D M : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hsmall : LowerClockSmallGraph x δ C) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hD : 0 ≤ D) (hcut : ∀ t, |ϑ.value t| ≤ D) (hM : 0 ≤ M)
    (hprice : ∀ n (u : collisionCoreSubmodule x) y, boundedEnergy x B u → finiteCount x n u →
      Graph x.K.operator u y → ‖y‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖) :
    ∃ η > (0 : ℝ), ∃ J ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ (N : ℕ) {u : x.H.E}, boundedEnergy x h u → finiteCount x N u →
      ∀ U ∈ [R.apply, R.apply.symm],
        let v := U u - u
        let P := J * rareReturn_radialGrowingPrice ρ h N * ‖u‖
        ‖v‖ ≤ P ∧ ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v z ∧
          ‖z‖ ≤ h^q * P := by
  obtain ⟨η₀, hη₀, J₀, hJ₀, hbase⟩ := rareReturn_lowerClock_insert_hilbert_growing
    G hA hS hrows g R.total hscreen R.insert R.lifted hδ hC hsmall hρ hρ₁
  obtain ⟨J₂, hJ₂, hshift⟩ := rareReturn_hardShift_flow_uniform (x := x) hB hhalf hq hρ hρ₁
  let ηBase := min η₀ (c.mass/2)
  have hηBase : 0 < ηBase := lt_min hη₀ (by positivity [planck_pos c])
  have hhil {h : ℝ} (hh : h ∈ Ioc 0 ηBase) (N : ℕ) {u : x.H.E} (hu : boundedEnergy x h u)
      (hN : finiteCount x N u) (U : Unitary x.H x.H) (hU : U ∈ [R.apply, R.apply.symm]) :
      ‖U u - u‖ ≤ (J₀+J₂) * rareReturn_radialGrowingPrice ρ h N * ‖u‖ := by
    have h₁ := hbase ⟨hh.1,hh.2.trans (min_le_left _ _)⟩ N hu hN (by norm_num : |(1 : ℝ)| ≤ 1)
    have hhhalf : 2*h ≤ c.mass := by linarith [hh.2.trans (min_le_right η₀ (c.mass/2))]
    have h₂ := (hshift hh.1 hhhalf (by norm_num : |(1 : ℝ)| ≤ 1) hu).1
    have h₂' : ‖R.shift.run 1 u-u‖ ≤ J₂ * rareReturn_radialGrowingPrice ρ h N * ‖u‖ := by
      rw [rareReturn_hardShift_flow_eq_of_data R hB hhalf hR]
      exact h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rareReturn_growing_price_dominates hh.1.le N) hJ₂) (norm_nonneg _))
    have hnorm : ‖U u-u‖ = ‖R.apply u-u‖ := by
      rcases List.mem_cons.mp hU with rfl | h
      · rfl
      · rw [List.mem_singleton.mp h, ← (R.apply.norm_map (R.apply.symm u - u)),
          map_sub, R.apply.apply_symm_apply, norm_sub_rev]
    rw [hnorm]
    calc
      _ ≤ ‖R.insert.run 1 (R.shift.run 1 u) - R.insert.run 1 u‖ + ‖R.insert.run 1 u-u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖R.shift.run 1 u-u‖ + ‖R.insert.run 1 u-u‖ := by rw [← map_sub, (R.insert.run 1).norm_map]
      _ ≤ _ := (add_le_add h₂' h₁).trans_eq (by ring)
  rcases eq_or_lt_of_le hq with hq₀ | hq₀
  · subst q
    refine ⟨ηBase, hηBase, J₀+J₂, by positivity, ?_⟩
    intro h hh N u hu hN U hU
    have hsym : radialFockEnergySymbol 0 0 = (1 : ℝ → ℂ) := by ext; simp [radialFockEnergySymbol]
    simp only [hsym, Real.rpow_zero, one_mul]
    exact ⟨hhil hh N hu hN U hU, _, graphOne _ _, hhil hh N hu hN U hU⟩
  obtain ⟨C₁, hC₁, hprop⟩ := rareReturn_lowerClock_splice_weight_propagation G hA hS hrows g
    R.total hscreen R.insert R.lifted hD hcut hq₀ hM hprice
  let K := Real.exp C₁
  have hK : 0 ≤ K := Real.exp_nonneg _
  have hK₃ : 0 ≤ K + 3 := by positivity
  have hW (t : ℝ) (ht : |t| ≤ 1) (u : x.H.E) :
      ‖rareReturn_lowerWeight x B q (R.insert.run t u)‖ ≤ K * ‖rareReturn_lowerWeight x B q u‖ :=
    (hprop t u).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hC₁ ht)) (norm_nonneg _))
  obtain ⟨η₁, hη₁, J₁, hJ₁, hins⟩ := rareReturn_lowerClock_insert_weighted_growing G hA hS hrows g
    R.total hscreen R.insert R.lifted hδ hC hq hK hsmall hρ hρ₁ hW
  let E := Real.exp ((2 : ℝ)^q * ‖hardShiftGatedSkew (x := x) hB hhalf‖)
  have hE : 0 ≤ E := Real.exp_nonneg _
  let J := (J₀ + (E+1)*J₁) + (K+4)*J₂
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  refine ⟨min ηBase η₁, lt_min hηBase hη₁, J, hJ, ?_⟩
  intro h hh N u hu hN U hU v P
  let R₀ := rareReturn_radialGrowingPrice ρ h N * ‖u‖
  have hR₀ : 0 ≤ R₀ := mul_nonneg (rareReturn_radialGrowingPrice_nonneg hh.1.le N) (norm_nonneg _)
  have hp0 : 0 ≤ h^q := Real.rpow_nonneg hh.1.le _
  have hh₀ : h ∈ Ioc 0 ηBase := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hh₁ : h ∈ Ioc 0 η₁ := ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
  have hhhalf : 2*h ≤ c.mass := by linarith [hh₀.2.trans (min_le_right η₀ (c.mass/2))]
  have hi {t : ℝ} (ht : |t| ≤ 1) :
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R.insert.run t u - u) z ∧
        ‖z‖ ≤ h^q * (J₁*R₀) := by
    obtain ⟨z, hz, hn⟩ := hins hh₁ N hu hN ht
    exact ⟨z, hz, hn.trans_eq (by dsimp only [R₀]; ring)⟩
  have hs {t : ℝ} (ht : |t| ≤ 1) :
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R.shift.run t u - u) z ∧
        ‖z‖ ≤ h^q * (J₂*R₀) := by
    rw [rareReturn_hardShift_flow_eq_of_data R hB hhalf hR]
    obtain ⟨_, z, hz, hn⟩ := hshift hh.1 hhhalf ht hu
    refine ⟨z, hz, hn.trans ?_⟩
    dsimp only [R₀]
    have hdom := rareReturn_growing_price_dominates (ρ := ρ) hh.1.le N
    calc
      _ ≤ h^q * (J₂ * rareReturn_radialGrowingPrice ρ h N * ‖u‖) := by gcongr
      _ = _ := by ring
  have hsize : P = J * R₀ := by dsimp only [P, R₀]; ring
  refine ⟨?_, ?_⟩
  · rw [hsize]
    refine (hhil hh₀ N hu hN U hU).trans ?_
    rw [show (J₀+J₂) * rareReturn_radialGrowingPrice ρ h N * ‖u‖ = (J₀+J₂)*R₀ by
      dsimp only [R₀]; ring]
    apply mul_le_mul_of_nonneg_right _ hR₀
    dsimp only [J]
    nlinarith only [mul_nonneg hE hJ₁, mul_nonneg hK hJ₂, hJ₁, hJ₂]
  rcases List.mem_cons.mp hU with rfl | hU
  · obtain ⟨z₁, hz₁, hn₁⟩ := hi (by norm_num : |(1 : ℝ)| ≤ 1)
    obtain ⟨z₂, hz₂, hn₂⟩ := hs (by norm_num : |(1 : ℝ)| ≤ 1)
    obtain ⟨z, hz, hn⟩ := rareReturn_lowerClock_splice_preserves_homogeneous G hA hS hrows g
      R.total R.insert R.lifted hq hK hW (by norm_num : |(1 : ℝ)| ≤ 1) hz₂
    have he : v = R.insert.run 1 (R.shift.run 1 u-u) + (R.insert.run 1 u-u) := by
      change R.insert.run 1 (R.shift.run 1 u) - u = _
      rw [map_sub]
      abel
    refine ⟨z+z₁, he.symm ▸ rareReturn_graph_pair_add hz hz₁, ?_⟩
    rw [hsize]
    refine (norm_add_le _ _).trans ((add_le_add
      (hn.trans (mul_le_mul_of_nonneg_left hn₂ (by positivity))) hn₁).trans ?_)
    have hj : (K+2)*J₂+J₁ ≤ J := by
      dsimp only [J]
      nlinarith [mul_nonneg hE hJ₁, hJ₂]
    calc
      _ = h^q * (((K+2)*J₂+J₁) * R₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj hR₀) hp0
  · have heU : U = R.apply.symm := List.mem_singleton.mp hU
    obtain ⟨z₁, hz₁, hn₁⟩ := hi (by norm_num : |(-1 : ℝ)| ≤ 1)
    obtain ⟨z₂, hz₂, hn₂⟩ := hs (by norm_num : |(-1 : ℝ)| ≤ 1)
    obtain ⟨z, hz, hn⟩ := rareReturn_shift_weight_registered R hB hhalf hR hq₀
      (by norm_num : |(-1 : ℝ)| ≤ 1) hz₁
    have he : v = R.shift.run (-1) (R.insert.run (-1) u-u) + (R.shift.run (-1) u-u) := by
      change U u - u = _
      rw [heU]
      change (R.shift.run 1).symm ((R.insert.run 1).symm u) - u = _
      rw [rareReturn_group_symm, rareReturn_group_symm, map_sub]
      abel
    refine ⟨z+z₂, he.symm ▸ rareReturn_graph_pair_add hz hz₂, ?_⟩
    rw [hsize]
    refine (norm_add_le _ _).trans ((add_le_add (hn.trans (mul_le_mul_of_nonneg_left hn₁ hE)) hn₂).trans ?_)
    have hj : E*J₁+J₂ ≤ J := by
      dsimp only [J]
      nlinarith [hJ₂, mul_nonneg hK hJ₂]
    calc
      _ = h^q * ((E*J₁+J₂)*R₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj hR₀) hp0

/-- A single threshold and coefficient control every occupation cutoff at a fixed loss exponent. -/
def RareReturnLowerGrowing {f : Factors x} (R : RadialProduct.Data p A f)
    (ρ a h₀ C : ℝ) : Prop :=
  ∀ {h : ℝ}, 0 < h → h ≤ h₀ → ∀ (N : ℕ) {v : x.H.E},
    boundedEnergy x h v → finiteCount x N v → ∀ U ∈ [R.low.apply, R.low.apply.symm],
      let d := U v - v
      let P := C * rareReturn_radialGrowingPrice ρ h N * ‖v‖
      ‖d‖ ≤ P ∧ ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 a)) d z ∧ ‖z‖ ≤ h^a * P

theorem rareReturn_radial_growing_of_prescribed_lower
    (h : FullCollisionCoreBounds p A)
    {f : Factors h.fullSignedRealization}
    (R : RadialProduct.Data h.fullSignedPackets A f)
    (G : LowerClockGatedOperator h.fullSignedPackets A R.ϑ R.bands (c.mass * R.M.B))
    (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    (hB : 0 < c.mass * R.M.B) (hhalf : c.mass * R.M.B ≤ c.mass/2)
    (hR : R.low.shifts = hardShiftData c hB hhalf)
    {δ C q : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hsmall : LowerClockSmallGraph h.fullSignedRealization δ C) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ η ∈ Ioo (0 : ℝ) (c.mass * R.M.B), ∃ J ≥ (0 : ℝ),
      RareReturnLowerGrowing R ρ q η J := by
  obtain ⟨M, hM, hprice⟩ := rareReturn_full_collision_band_count h (c.mass * R.M.B)
  obtain ⟨D, hD, hcut⟩ := rareReturn_cutoff_sup R.ϑ
  obtain ⟨η, hη, J, hJ, hbound⟩ := rareReturn_lowerClock_product_growing R.low G
    h.ratio_eq h.mark_radius hrows h.fullSignedRealization_generator
    (occupationRadialCarrier_restScreen h.fullSignedRealization R.ϑ _)
    hB hhalf hR hδ hC hq hsmall hρ hρ₁ hD hcut hM hprice
  refine ⟨min η (c.mass * R.M.B / 2), ⟨lt_min hη (by positivity), ?_⟩, J, hJ, ?_⟩
  · exact (min_le_right _ _).trans_lt (by linarith)
  · intro e he heη N u hu hN U hU
    exact hbound ⟨he, heη.trans (min_le_left _ _)⟩ N hu hN U hU

theorem rareReturn_radial_growing_comoving {p : Packets x} {A : CollisionData} {f : Factors x}
    (R : RadialProduct.Data p A f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N : ℕ} {ρ a h₀ C L D : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (hD : 0 < D)
    (h₀B : h₀ < c.mass * R.M.B) (hcut : D/L ≤ h₀)
    (hRate : RareReturnLowerGrowing R ρ a h₀ C) {v : x.H.E}
    (hvE : boundedEnergy x (D/L) v) (hvN : finiteCount x N v)
    (inv : Bool) :
    let U := if inv then f.radial.symm else f.radial
    x.F.energy.graphBound a ((x.F.scaling L).symm (U v - v))
      (2^a * (1 + D^a) * C * rareReturn_radialGrowingPrice ρ (D/L) N * ‖v‖) := by
  let U := if inv then f.radial.symm else f.radial
  let V := if inv then R.low.apply.symm else R.low.apply
  have hproj : x.F.energy.P (Iio (c.mass * R.M.B)) v = v := by
    have hmul : x.F.energy.P (Iio (c.mass * R.M.B)) * x.F.energy.P (Iic (D/L)) =
        x.F.energy.P (Iic (D/L)) := by
      rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iic,
        inter_eq_right.mpr (fun _ he => he.trans_lt (hcut.trans_lt h₀B))]
    have h := congrArg (fun P : Op x.H => P v) hmul
    change x.F.energy.P (Iio (c.mass * R.M.B)) (x.F.energy.P (Iic (D/L)) v) =
      x.F.energy.P (Iic (D/L)) v at h
    rwa [hvE] at h
  have hUV : U v = V v := by
    cases inv
    · exact rareReturn_radial_eq_lower R hproj
    · exact rareReturn_radial_symm_eq_lower R hproj
  have hV : V ∈ [R.low.apply, R.low.apply.symm] := by cases inv <;> simp [V]
  obtain ⟨hn, w, hw, hnw⟩ := hRate (div_pos hD hL) hcut N hvE hvN V hV
  change x.F.energy.graphBound a ((x.F.scaling L).symm (U v - v)) _
  rw [hUV]
  rw [hF] at hw ⊢
  obtain ⟨z, hz, hnz⟩ := rareReturn_radial_comoving_of_homogeneous c S hL ha hw
  refine ⟨z, hz, hnz.trans ?_⟩
  have hpow : L^a * (D/L)^a = D^a := by
    rw [← Real.mul_rpow hL.le (div_nonneg hD.le hL.le), mul_div_cancel₀ _ hL.ne']
  let K := C * rareReturn_radialGrowingPrice ρ (D/L) N * ‖v‖
  calc
    _ ≤ 2^a * (K + L^a * ((D/L)^a * K)) :=
      mul_le_mul_of_nonneg_left (add_le_add hn (mul_le_mul_of_nonneg_left hnw (by positivity))) (by positivity)
    _ = _ := by rw [← mul_assoc (L^a), hpow]; dsimp only [K]; ring


end QG.Scalar.Fields
