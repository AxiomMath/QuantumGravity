import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySeedSurvival
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstHitDate

/-! The residence and survivor tests on the same installed tuple
both pay the original outgoing comparison at the selected visit. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open private root_mass_le from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstHitDate

/-- The squared-debit visit fits inside the deterministic descent
count once the original logarithmic mesh is sufficiently fine. -/
theorem stationaryDebitVisit_le_descent {s : IdleLaw.Setting} {d : Mesh s} {initial : ℕ}
    (root : UpperLevel (d := d) initial) {c : ℝ} (hc : 0 < c)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    (hmesh : 4 * Real.pi ≤ c * (length₂ s) ^ 2) :
    stationaryDebitVisitBudget s root.val c ≤ root.val + 1 := by
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hM hL)
  let E := mass s root.val
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) hs.le
  have hh : E * spacing s ≤ c * length₂ s := calc
    _ ≤ (2 * s.2.1) * spacing s := mul_le_mul_of_nonneg_right (root_mass_le root hM.le) hs.le
    _ = 4 * Real.pi / length₂ s := by unfold spacing; field_simp; ring
    _ ≤ _ := (div_le_iff₀ hL).mpr (by nlinarith only [hmesh])
  have hdebit : E ^ 2 ≤ (root.val : ℝ) * (c * length₂ s) := calc
    _ = (root.val : ℝ) * (E * spacing s) := by simp only [E, IdleLaw.mass]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  exact Nat.succ_le_succ (Nat.ceil_le.mpr ((div_le_iff₀ (mul_pos hc hL)).mpr hdebit))

end QG.Scalar.Microscopic.StationaryFirstZeroTrace

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace StationaryFirstZeroSelection

variable {s : IdleLaw.Setting} {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {d : Mesh s} {initial n : ℕ} (root : UpperLevel (d := d) initial)
  {L : Canonical.BH.IdleLaw.Frames s n (dimension d root.val)} {D : PartnerFrame.Data s L.μ}
  {P : PartnerPorts.Data x H F d D} {W : PartnerSplit.Data P} {S : QG.Canonical.BH.OldSource.Sections x L}
  (admission : PartnerEntry.Admission W S)
  (G G' : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G' A F) m ^ n‖) atTop (𝓝 0))

/-- A single menu tuple passing the first-zero and strict survivor
tests gives both strong exits on the literal whole occupied ball,
after the supplied terminal reflections and physical prefix error. -/
theorem finished_of_occupiedFirstHitMenu
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {V : Hilbert} (enter : Iso V (Dits n)) {Q : Finset V.E} (hQ : Q.Nonempty)
    (hnet : ∀ v : V.E, ‖v‖ = 1 → ∃ u ∈ Q, ‖v-u‖ ≤ 1/2)
    (N k : ℕ) (hshort : N + 1 ≤ root.val + 1)
    (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)
    (z : MixerTuple (fun j : J => dimension d j.val)) (hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {t₀ t₁ ρ ε δ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁)
    (hfirst : letI : Nonempty Q := hQ.to_subtype
      logicalMenuError x H A root (F := F) G E J hJ (fun i : Q => L.enter (enter i)) z ≤ t₀)
    (hsurvival : letI : Nonempty Q := hQ.to_subtype
      survivalMenuError A root (F := F) G E N J hJ (fun i : Q => L.enter (enter i)) z ≤ t₁)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hbudget : ((N+1 : ℕ) : ℝ) * t₀ ≤ ε^2)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G' F hm j ≤ ρ)
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g)
    (hInvariant : ∀ u, (admission.rotate g a).symm (enter u) ∈ Set.range enter)
    (u : V.E) (hu : ‖u‖ ≤ 1)
    (hprefix : let Y := data G' A K E hmargin decay
      let v := PartnerEntry.seed admission Y g a (enter u)
      ‖Y.Uphys^[N+1+k] v - Y.U^[N+1+k] v‖ ≤ δ) :
    let Y := data G' A K E hmargin decay
    PartnerComparison.Finished Y (N + 1 + k)
      (2 * (δ + (Real.sqrt t₁ + ε + ρ^k))) (PartnerEntry.seed admission Y g a (enter u)) := by
  let Y := data G' A K E hmargin decay
  let v := PartnerEntry.seed admission Y g a (enter u)
  have hseed : v = (1 / 2 : ℂ) • placedSeed root admission a hg hroot (enter u) :=
    seed_eq_placedInitial root admission G' A K E hmargin decay g a (enter u)
  have hball : v ∈ PartnerComparison.initialBall Y root.val := by
    refine ⟨?_, ?_⟩
    · rw [hseed]
      exact Submodule.smul_mem _ _ (placedSeed_mem_initial root admission G' A K E hmargin decay
        a hg hroot (enter u))
    · rw [hseed]
      change ‖(1 / 2 : ℂ) • placedSeed root admission a hg hroot (enter u)‖ ≤ 1
      rw [norm_smul, LinearIsometry.norm_map, LinearIsometry.norm_map]
      norm_num only [norm_div, norm_one, Complex.norm_two]
      exact (mul_le_mul_of_nonneg_left hu (by norm_num)).trans (by norm_num)
  have hzero := literalSeed_firstZero_le_of_occupiedMenu root admission G G' A K E hmargin decay
    J hJ hsep hroot enter hQ hnet z hmix ht₀ hfirst a hg hInvariant u hu
  have htruncated :
      (∑ i ∈ Finset.range (N + 1), ‖firstUpperZero G' A K E hmargin decay v i‖ ^ 2) ≤ t₀ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hshort)
      (fun _ _ _ => sq_nonneg _)).trans hzero
  have hfirstBudget : ((N+1 : ℕ) : ℝ) *
      (∑ i ∈ Finset.range (N + 1), ‖firstUpperZero G' A K E hmargin decay v i‖ ^ 2) ≤ ε^2 :=
    (mul_le_mul_of_nonneg_left htruncated (Nat.cast_nonneg _)).trans hbudget
  have hstrictSq := literalSeed_strictUpper_le_of_occupiedMenu root admission G A K E hmargin decay
    hsep hroot enter hQ hnet N J hJ z hmix ht₁ hsurvival a hg hInvariant u hu
  have hstrict : ‖strictUpper G' A K E hmargin decay v (N + 1)‖ ≤ Real.sqrt t₁ :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt ht₁])
  have hfinished := finished_of_strictUpper G' A K E hmargin decay hρ hε hret
    root.val (N + 1) k (by omega) hball hfirstBudget hprefix
  have hprice : 2 * (δ + (‖strictUpper G' A K E hmargin decay v (N + 1)‖ + ε + ρ^k)) ≤
      2 * (δ + (Real.sqrt t₁ + ε + ρ^k)) := by gcongr
  exact ⟨hfinished.1.trans hprice, fun j hj =>
    ⟨(hfinished.2 j hj).1.trans hprice, (hfinished.2 j hj).2.trans hprice⟩⟩

end QG.Scalar.Microscopic.StationaryExterior
