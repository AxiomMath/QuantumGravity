import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentRealizedCubic
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentInstallation
import QG.Scalar.Scattering.Collision.Generators.FullCollisionLowerRows
import QG.Scalar.Scattering.Collision.Angular.PairHardCharge

/-! Joint choice of the reference charge, the two signed exit cutoffs and
the physical fixed point. The smallness threshold is fixed before the
last refinement of the two windows. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical
open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private zeta_le_of_scale_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryCollisionCeilings

/-- Shrinking the additional marked window preserves separation, including
at the endpoints of the closed supports. The original mark stays fixed. -/
theorem shrinkMarkedWindow (A : CollisionData) (c : Constants) (hsep : WindowSeparation A c)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ A.Rs) :
    WindowSeparation { A with Rs := r, decreasing := ⟨A.decreasing.1, A.decreasing.2.1, hr⟩ } c := by
  let B : CollisionData := { A with Rs := r, decreasing := ⟨A.decreasing.1, A.decreasing.2.1, hr⟩ }
  have hmark (a : Fin 3) : marks B c a ⊆ marks A c a := by
    refine Set.union_subset_union (Set.Subset.refl _) (closure_mono ?_)
    intro u hu
    change markedWindow B c u.val.1 u.val.2 a ≠ 0 at hu
    change markedWindow A c u.val.1 u.val.2 a ≠ 0
    let z := c.vertex * invariantMass (total u.val.1)
    have hz : 0 ≤ z := mul_nonneg (vertex_pos c).le (Real.sqrt_nonneg _)
    have hl : 0 ≤ A.zeta (z / r) := sub_nonneg.mpr (step_bounds A _).2
    simp only [markedWindow, mul_assoc] at hu ⊢
    have hne : A.zeta (z/r) ≠ 0 := left_ne_zero_of_mul hu
    have hp := (lt_of_le_of_ne hl hne.symm).trans_le (zeta_le_of_scale_le A hz hr hle)
    exact mul_ne_zero hp.ne' (right_ne_zero_of_mul hu)
  obtain ⟨ho,hp,t,ht,hzero,hcut⟩ := hsep
  exact ⟨fun a => (ho a).mono_left (hmark a), fun i j hij => (hp hij).mono (hmark i) (hmark j),
    t,ht,hzero,fun m hm h => hcut m hm (h.trans (max_le_max le_rfl hle))⟩

namespace RealizedMixedPicard
variable {c : Constants} {A : CollisionData} {T : ℝ}

/-- Use the same fixed-total groups at each positive rest mass. -/
def restGroups (D : RealizedMixedPicard A c T) : MixedAdjustmentGroups c T :=
  fun r t => D.group r (physicalRestCentre c t)

theorem solves (D : RealizedMixedPicard A c T) :
    ∀ t : PositiveMassParameter,
      fixedTotalMixedDeflection A c (mixedAdjustmentProfile D.contraction.fixedPoint)
        (continuousOn_mixedAdjustmentProfile _) (physicalRestCentre c t)
        (D.restGroups D.contraction.fixedPoint t) = deflection (orderedExponential c A t) t :=
  (D.fixed _).mp D.contraction.fixedPoint_isFixedPt

end RealizedMixedPicard

/-- The exact continuous solution with the budgets used by the physical
lifts. Its equation is imposed on *every* positive mass, including the
exterior of the adjustment interval. -/
structure MixedCollisionSolution (c : Constants) (A : CollisionData) (T : ℝ)
    extends RealizedMixedPicard A c T where
  range : T ∈ Ioo (0 : ℝ) 1
  margin : max (A.R 5) A.Rs < c.vertex * c.mass * Real.sqrt T
  threshold : ∀ m > (0 : ℝ), c.vertex * m ≤ max (A.R 5) A.Rs → c.G * m ^ 2 / c.hbar < T
  order : ∃ b B : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    |mixedAdjustmentProfile contraction.fixedPoint t| ≤ B * t^3 * (1 + |Real.log t|)^b
  chargePrice : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
    |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|)
  preparation : ∀ δ : Adjustment, WindowSeparation (adjusted A δ) c ∧
    OrderedChargeEquation c (adjusted A δ) ∧
    ∀ {x : Realized c} (p : Packets x),
      Ceilings p (adjusted A δ) ∧ FullCollisionCoreBounds p (adjusted A δ) ∧
        OrdinaryBandReserve p (adjusted A δ) ∧ LowerOrdinaryRows p (adjusted A δ)

/-- All budgets may be prescribed before selecting the reference charge.
Neither exit radius is needed as an input to the mass threshold. -/
theorem exists_mixedCollisionSolution_with (c : Constants) (T₀ L : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < L) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g : ℝ) (hμ : 0 < μ) (hg : 0 < g)
    (P : CollisionData → ℝ → Prop)
    (hP : ∀ base : CollisionData, base.χ = step → base.ratio = ratio →
      OrderedChargeEquation c base → ∃ R : ℕ → ℝ, (∀ n, 0 < R n) ∧ ∃ e > (0 : ℝ),
        ∀ T ∈ Ioo (0 : ℝ) e, ∀ widths : CollisionData, (∀ n, widths.R n ≤ R n) →
          widths.Rs ≤ 1/2 → P (withExitRadii base widths) T) :
    ∃ A : CollisionData, A.χ = step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < L ∧
      ∃ T < T₀, ∃ S : MixedCollisionSolution c A T, ‖(S.step 0).val‖ ≤ 1/2 ∧ P A T := by
  obtain ⟨R₁,_,hR₁,_,hrows⟩ := exists_lowerOrdinaryRows_ceiling budget hb
  obtain ⟨R₂,_,hR₂,h₂,hcubic⟩ := exists_mixedAdjustmentProfile_cubic_of_realization R₁ hR₁
  obtain ⟨R₃,_,hR₃,h₃,hpicard⟩ := exists_realizedMixedPicard_uniform_zero R₂ hR₂
  obtain ⟨A,hsep,hχ,hμA,hcontact,hgA,_,hbump,hzero,hratio,hbudget,hcap,_,ε,hε,hseed⟩ :=
    exists_initial_chargeSeed c T₀ L hT₀ hL budget hb μ contact g hμ hg
  obtain ⟨s⟩ := hseed (ε/2) (half_pos hε) (half_lt_self hε)
  let base := s.data
  obtain ⟨e,he,hsolve⟩ := hpicard c base hratio
  obtain ⟨Q,hQ,δ,hδ,hAfter⟩ := hP base hχ hratio s.orderedEquation
  obtain ⟨T,hT,hs⟩ := exists_between (lt_min (lt_min he hT₀.1) hδ)
  have hsmall := (lt_min_iff.mp hs).1
  obtain ⟨M,hM,_,hξ⟩ := exists_smallMass c T hT
  let z := c.vertex * c.mass * Real.sqrt T
  have hz : 0 < z := mul_pos (mul_pos (vertex_pos c) (planck_pos c)) (Real.sqrt_pos.mpr hT)
  let r := min (min base.Rs (1/2)) (min (c.vertex * M) (z/2))
  have hr : 0 < r := lt_min (lt_min base.decreasing.2.2 (by norm_num))
    (lt_min (mul_pos (vertex_pos c) hM) (half_pos hz))
  have hrA : r ≤ base.Rs := (min_le_left _ _).trans (min_le_left _ _)
  have hrhalf : r ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrz : r < z := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hz)
  let B : CollisionData := { base with Rs := r, decreasing :=
    ⟨base.decreasing.1, base.decreasing.2.1, hr⟩ }
  have hsepB : WindowSeparation B c := shrinkMarkedWindow base c (s.data_windows hsep) hr hrA
  obtain ⟨R,hanti,hpos,hR,hsepD,hbounds⟩ :=
    exists_collisionData_with_integrable_ordinary_lift B c hsepB (fun n => min (R₃ n) (min r (Q n)))
      (fun n => lt_min (hR₃ n) (lt_min hr (hQ n)))
  let D := withOrdinaryCeilings B R hanti hpos
  have hDrQ (n : ℕ) : D.R n ≤ min r (Q n) := (hR n).2.trans (min_le_right _ _)
  have hDr (n : ℕ) : D.R n ≤ r := (hDrQ n).trans (min_le_left _ _)
  have hD₃ (n : ℕ) : D.R n ≤ R₃ n := (hR n).2.trans (min_le_left _ _)
  have hD₂ (n : ℕ) := (hD₃ n).trans (h₃ n)
  have hmax : max (D.R 5) D.Rs ≤ r := max_le (hDr _) le_rfl
  have hT₀' := (lt_min_iff.mp hsmall).2
  refine ⟨D,hχ,hμA,hcontact,hgA,hbump,hzero,hratio,fun n => (hR n).1.trans_lt (hbudget n),
    (max_le_max (hR 5).1 hrA).trans_lt hcap, T,hT₀',?_⟩
  have hExtra : P D T := hAfter T ⟨hT,(lt_min_iff.mp hs).2⟩ D
    (fun n => (hDrQ n).trans (min_le_right _ _)) hrhalf
  obtain ⟨Z,hZero⟩ : ∃ Z : RealizedMixedPicard D c T, ‖(Z.step 0).val‖ ≤ 1/2 :=
    hsolve T hT (lt_min_iff.mp hsmall).1 D hD₃ hrhalf
      (fun n _ => (hDr n).trans hrz.le) hrz.le
  refine ⟨⟨Z,⟨hT,hT₀'.trans hT₀.2⟩,hmax.trans_lt hrz,?_,?_,?_,?_⟩,hZero,hExtra⟩
  · intro m hm hcut
    have hle : m ≤ M := le_of_mul_le_mul_left
      ((hcut.trans hmax).trans ((min_le_right _ _).trans (min_le_left _ _))) (vertex_pos c)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hle 2) c.gravity.le) c.quantum.le) hξ
  · refine hcubic D c hD₂ hratio hrhalf hT.le Z.restGroups Z.contraction.fixedPoint ?_ Z.solves
    intro t
    let Q := physicalRestCentre c t
    obtain ⟨hStone,_,hCore⟩ := Z.entry Z.contraction.fixedPoint Q
    exact ⟨_, hStone, hCore⟩
  · exact orderedCharge_ratio_log c (withSpectralStrength A (half_pos hε)) s.trial s.equation
  · intro δ
    have heq : OrderedChargeEquation c D := s.orderedEquation
    refine ⟨adjusted_windows D δ c hsepD, orderedChargeEquation_adjusted c D δ heq, ?_⟩
    intro x p
    obtain ⟨hCeil,hOrd⟩ := hbounds p
    have hreserve : OrdinaryBandReserve p D :=
      fun S N E u v hE hu hv => ((hOrd S).2 N E u v hE hu hv).2
    refine ⟨hCeil,⟨hratio,hrhalf,(hOrd univ).1,?_⟩,hreserve,
      hrows (adjusted D δ) (fun n => (hD₂ n).trans (h₂ n)) p⟩
    intro E hE
    refine ⟨∑' d, ordinaryDegreeBudget (c.vertex * E) 0 univ d,
      tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le hE) _ _),
      fun N u v hu hv => hreserve univ N E u v hE hu hv⟩

theorem exists_mixedCollisionSolution (c : Constants) (T₀ L : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < L) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ A : CollisionData, A.χ = step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < L ∧
      ∃ T < T₀, Nonempty (MixedCollisionSolution c A T) := by
  obtain ⟨A,hχ,hμA,hcontact,hgA,hbump,hzero,hratio,hbudget,hcap,T,hT,S,_,_⟩ :=
    exists_mixedCollisionSolution_with c T₀ L hT₀ hL budget hb μ contact g hμ hg
      (fun _ _ => True) (fun _ _ _ _ =>
        ⟨budget,hb,T₀,hT₀.1,fun _ _ _ _ _ => trivial⟩)
  exact ⟨A,hχ,hμA,hcontact,hgA,hbump,hzero,hratio,hbudget,hcap,T,hT,⟨S⟩⟩

/-- The remaining regularity input has to hold on the selected solution.
The installed kernel, generators and deflection all use this one profile. -/
theorem MixedCollisionSolution.install {c : Constants} {A : CollisionData} {T : ℝ}
    (D : MixedCollisionSolution c A T)
    (hsmooth : ∀ n : ℕ, ContDiffOn ℝ n (mixedAdjustmentProfile D.contraction.fixedPoint) (Ioi 0)) :
    ∃ α : Adjustment, α.β = mixedAdjustmentProfile D.contraction.fixedPoint ∧
      (∀ t ≥ T, α.β t = 0) ∧
      prescribedBlock (adjusted A α) c true = trialPrescribedBlock A c α.β ∧
      WindowSeparation (adjusted A α) c ∧ OrderedChargeEquation c (adjusted A α) ∧
      (∀ {x : Realized c} (p : Packets x), Ceilings p (adjusted A α) ∧
        FullCollisionCoreBounds p (adjusted A α) ∧ OrdinaryBandReserve p (adjusted A α) ∧
          LowerOrdinaryRows p (adjusted A α)) ∧
      ∀ t : PositiveMassParameter,
        fixedTotalMixedDeflection A c α.β ((α.smooth 0).continuousOn)
          (physicalRestCentre c t) (D.restGroups D.contraction.fixedPoint t) =
            deflection (orderedExponential c A t) t := by
  obtain ⟨α,hα,hzero,_,heq⟩ := exists_installedMixedAdjustment_of_picard A c D.range
    D.restGroups D.contraction D.update hsmooth D.order
  obtain ⟨hsep,hcharge,hfull⟩ := D.preparation α
  exact ⟨α,hα,hzero,(trialPrescribedBlock_adjusted A c α).symm,hsep,hcharge,hfull,heq⟩

end QG.Scalar.Scattering
