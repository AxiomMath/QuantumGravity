import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledPartnerBody
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStoredInteriorBlocks

/-! Uniform number graphs on the canonical full installed partner-body axes. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalInstalledStoredInterior

open QG.Canonical.BH.IdleLaw (Live)
open PhysicalFillingOpening (HighLevel)
open PhysicalInstalledStoredFrame (Family mass_pos)
open PhysicalInstalledPartnerBody (Assembly level)
open PhysicalHighBodyInstalled (FillingInput exists_hard_with_eventually_interior)
open PhysicalHighBodyRates (eventually_join_budget eventually_live_mass_levels stored_card dyad_one_le)
open PhysicalStoredInteriorBlocks (interior_of_blocks)
open PhysicalCopyTrueMarker (referenceRadius referenceScale)
open QG.Scalar.Laboratory (oneDateMarkerRadius_strict_eventually)
open private eventual_reference from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior
open private factors fillingEnergy from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInstalled
open private join_energy_support from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInterior
open private softHard softHard_outside hardMeas partnerMeas soft_region hard_region partner_region outside
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyProduct

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {b : Radius} {p : Body.Calibration b}
  {P : QG.Canonical.BH.IdleLaw.Opening B s}

private theorem occupied_support {W : QG.Canonical.BH.IdleLaw.Bodies p P}
    {T : Family P W.τ W.C} {Cf rate nCount ext : ℝ} {bd : ℕ → ℝ} (A : Assembly W T Cf)
    (i : HighLevel s) (V : FillingInput (level W i).filling p (mass s i.1) W.τ rate nCount ext bd)
    (hτ : W.τ ≤ 1/8) (hGuard : referenceRadius V.q W.τ ≤ (20*referenceScale V.q^(3/4:ℝ))⁻¹)
    (j : Fin (dimension P.d i.1)) (a : P.partnerFrame.Index) :
    BodyPlacement.Supported x (A.axis i.1 j a) (fun n k _ =>
      n = (V.shell.degree+3)+8+StoredPartnerColumns.count a.2.2 ∧
        Body.energy c k ≤ fillingEnergy V + (mass s i.1 + W.C*(mass s i.1)^(-1+W.τ)) +
          (P.d.partner + W.C*(mass s i.1)^(-1+W.τ))) := by
  let I := A.inputs i a
  let L := PhysicalLargeBodyProduct.large I (mass_pos i).le A.narrow
  let S := T.withIndex (d := dimension P.d i.1) i a
  let D := factors L V S I.separation hτ hGuard
  rw [A.axis_high i j, PhysicalLargeBodyProduct.column]
  exact join_energy_support (partnerMeas s W.C) (softHard_outside I j) (partner_region (I.stored j))
    (join_energy_support (hardMeas (mass s i.1))
      (outside (soft_region (I.filled j)) I.separation.soft_hard) (hard_region I.phased)
      (D.filling_support j) D.hard_support)
    (D.partner_support a)

/-- The data at one selected opening. The fixed stage controls remain explicit
so the mass threshold in the uniform estimate has a single meaning. -/
structure Stage (p : Body.Calibration b) (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (τ C rate nCount ext : ℝ) (bd : ℕ → ℝ) (hard : ℝ → x.H.E) where
  bodies : QG.Canonical.BH.IdleLaw.Bodies p P
  narrowness : bodies.τ = τ
  bandBudget : bodies.C = C
  storedFrame : Family P bodies.τ bodies.C
  fillingBudget : ℝ
  assembly : Assembly bodies storedFrame fillingBudget
  fillingRead : ∀ i : HighLevel s,
    FillingInput (level bodies i).filling p (mass s i.1) bodies.τ rate nCount ext bd
  hard_eq : ∀ i : HighLevel s, (level bodies i).hard = hard (mass s i.1)

/-- One common hard family suffices for the canonical stored interior estimate
at all original live levels. The same stored frame is used at every decay power. -/
theorem exists_hard_with_live_interior (p : Body.Calibration b)
    {τ C rate nCount ext : ℝ} {bd : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hC : 0 < C) (hCount : 0 ≤ nCount)
    (hExt : 0 < ext) (hInside : ext < dagger b.b) :
    ∃ hard : ℝ → x.H.E, (∀ m > 0, BodyPlacement.Hard x b m τ C (hard m)) ∧
      ∀ σ > (0:ℝ), ∀ N > (0:ℝ), ∀ l : ℕ, ∀ᶠ j : ℕ in atTop,
        ∀ s : Live B, s.val.1 = j → ∀ k : ℕ,
          σ*r j ≤ mass s.val k → threshold s.val < mass s.val k → mass s.val k ≤ 2*s.val.2.1 →
          ∀ (P : QG.Canonical.BH.IdleLaw.Opening B s.val)
            (U : Stage p P τ C rate nCount ext bd hard),
            U.assembly.install.interior k (dagger b.b*mass s.val k) (r j^(1/4:ℝ)) (r j^(-N)) l := by
  have hτ₈ := hτ'.trans (by norm_num : (1/2048:ℝ) ≤ 1/8)
  obtain ⟨hard, hHard, hBody⟩ := exists_hard_with_eventually_interior x p (rate := rate) (bd := bd)
    hτ hτ₈ hC hCount hExt hInside (M := 21/5) (by norm_num)
  refine ⟨hard, hHard, fun σ hσ N hN l => ?_⟩
  let K : ℝ := N + ((2*(l+15)+6:ℕ):ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let A (s : IdleLaw.Setting) (m : ℝ) : Prop :=
    ∀ (P : QG.Canonical.BH.IdleLaw.Opening B s) (U : Stage p P τ C rate nCount ext bd hard)
      (i : HighLevel s), mass s i.1 = m →
      U.assembly.install.interior i.1 (dagger b.b*m) (r s.1^(1/4:ℝ)) (r s.1^(-N)) l
  have hAt : ∀ᶠ m : ℝ in atTop, ∀ s : IdleLaw.Setting,
      0 < m → threshold s ≤ m → m ≤ (21/5:ℝ)*r s.1 → A s m := by
    filter_upwards [hBody K hK 0, eventually_join_budget (N := N) hCount (M := 21/5) (by norm_num) l,
      eventual_reference (oneDateMarkerRadius_strict_eventually hτ₈)] with m hOne hBudget hRef
    intro s hm ht hM P U i hi
    subst m
    obtain ⟨W, hWT, hWC, T, Cf, G, VAll, hHAll⟩ := U
    subst τ C
    let V := VAll i
    obtain ⟨_, _, hGuard⟩ := hRef V.q V.scale_eq
    let ε := r s.1^(-K)
    have hε : 0 ≤ ε := Real.rpow_nonneg (zero_le_one.trans (dyad_one_le s)) _
    have hBlock (a : P.partnerFrame.Index) : BodyPlacement.InteriorGraph x
      (fun j => G.axis i.1 j a) (dagger b.b*mass s i.1) (r s.1^(1/4:ℝ)) ε 0 := by
      let I := G.inputs i a
      let L := PhysicalLargeBodyProduct.large I hm.le G.narrow
      have h := hOne P hm ht hM L (hHAll i) I.separation V (T.withIndex i a)
      simpa only [G.axis_high i] using h
    have hNC : ((V.shell.degree+3:ℕ):ℝ) ≤ nCount*(mass s i.1)^2 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using V.shell.count_with_marker
    have hCost := hBudget s hM _ _ hNC (stored_card P.partnerFrame P.frame.uniform ht)
    have hA : 1 ≤ (1+((V.shell.degree+3+15:ℕ):ℝ))^15 :=
      one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hLoss : ε ≤ 3*(1+((V.shell.degree+3+15:ℕ):ℝ))^15*ε :=
      le_mul_of_one_le_left hε (by linarith only [hA])
    have hRate : (1+((V.shell.degree+3+15:ℕ):ℝ))^l * ((Fintype.card P.partnerFrame.Index : ℝ)*ε) ≤
        r s.1^(-N)/2 := calc
      _ ≤ (1+((V.shell.degree+3+15:ℕ):ℝ))^l *
          ((Fintype.card P.partnerFrame.Index : ℝ)*(3*(1+((V.shell.degree+3+15:ℕ):ℝ))^15*ε)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLoss (Nat.cast_nonneg _)) (by positivity)
      _ ≤ _ := hCost
    exact interior_of_blocks (fun j a => G.axis i.1 j a) (fun a => a.2.2) hε l
      (occupied_support G i V hτ₈ hGuard.le) hBlock hRate
  filter_upwards [eventually_live_mass_levels x (B := B) hAt hσ] with j hj s hs k hk ht hTop P U
  simpa only [hs] using hj s hs k hk ht hTop P U ⟨k, ht⟩ rfl

end QG.Scalar.Microscopic.PhysicalInstalledStoredInterior
