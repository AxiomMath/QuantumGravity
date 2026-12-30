import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySeedPlacement
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryPlacedExit

/-! On a rotation-invariant logical entrance, the original body basis
pays the residence test before any angular frame is drawn. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroEffect StationaryFirstZeroTrace StationaryFirstZeroSelection
open private U Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private canonical_terminal_retention terminal_arrival_budget from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryTerminalSlots
open private jointInitial ordinary_loss_form from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer

variable {s : IdleLaw.Setting} {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {d : Mesh s} {initial n : ℕ} (root : UpperLevel (d := d) initial)
  {L : Canonical.BH.IdleLaw.Frames s n (dimension d root.val)} {D : PartnerFrame.Data s L.μ}
  {P : PartnerPorts.Data x H F d D} {W : PartnerSplit.Data P} {S : QG.Canonical.BH.OldSource.Sections x L}
  (admission : PartnerEntry.Admission W S)
  (G' : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G' A F) m ^ n‖) atTop (𝓝 0))

private theorem quadratic_complex_smul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ)
    (a : ℂ) (v : Fin k → ℂ) :
    (dotProduct (star (a • v)) (M *ᵥ (a • v))).re =
      ‖a‖ ^ 2 * (dotProduct (star v) (M *ᵥ v)).re := by
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc,
    show star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow],
    Complex.re_ofReal_mul]

/-- The normalized physical partner contributes exactly one unit of
weight. At each proper frame and sign the first-zero mass is the
ordinary body quadratic form at the rotated logical input. -/
theorem placedSeed_loss_eq
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g) (v : (Dits n).E) (N : ℕ) :
    let u := WithLp.ofLp (L.enter ((admission.rotate g a).symm v))
    (∑ i ∈ Finset.range N,
      ‖firstUpperZero G' A K E hmargin decay (placedSeed root admission a hg hroot v) i‖ ^ 2) =
      (dotProduct (star u) (effect x H G' A F E root.val N *ᵥ u)).re := by
  let u := WithLp.ofLp (L.enter ((admission.rotate g a).symm v))
  change (∑ i ∈ Finset.range N,
    ‖firstUpperZero G' A K E hmargin decay
      (jointInitial (x := x) root (seedCoefficients root admission g a v)) i‖ ^ 2) =
      (dotProduct (star u) (effect x H G' A F E root.val N *ᵥ u)).re
  simp_rw [jointInitial_firstUpperZero_norm_sq G' A K E hmargin decay root hsep hroot]
  rw [Finset.sum_comm]
  simp_rw [← ordinary_loss_form G' A E root]
  have hu (j : D.Index) : seedCoefficients root admission g a v j = D.partner L.χ g a j • u := by
    funext i
    change u i * D.partner L.χ g a j = D.partner L.χ g a j * u i
    exact mul_comm _ _
  simp_rw [hu, quadratic_complex_smul]
  rw [← Finset.sum_mul, seed_partner_norm_sq L D a hg, one_mul]

variable (G : StationaryContactData d) (J : Finset ℕ)
  (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)

/-- A single body test on the fixed finite entrance bounds the original
normalized seed on every proper frame and sign preserving that entrance.
The menu is set before the angular data enter the seed. -/
theorem residual_of_fixedSeedMenu
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {V : Hilbert} {ι : Type} [Fintype ι] [Nonempty ι] (e : OrthonormalBasis ι ℂ V.E)
    (enter : Iso V (Dits n))
    (z : MixerTuple (fun j : J => dimension d j.val)) (hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {t ρ ε : ℝ}
    (hpass : logicalMenuError x H A root (F := F) G E J hJ (fun i => L.enter (enter (e i))) z ≤ t)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hret : ∀ l (hl : boundary d l) j, terminalRetention G' F hl j ≤ ρ)
    (hbudget : (Fintype.card ι : ℝ) * t ≤ ε^2 / ((root.val + 1 : ℕ) : ℝ))
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g)
    (hInvariant : ∀ u, (admission.rotate g a).symm (enter u) ∈ Set.range enter)
    (k : ℕ) (u : V.E) (hu : ‖u‖ ≤ 1) :
    let T := U G' A K E hmargin decay
    ‖(1 - projector (partnerEmpty x d D))
        (T^[root.val+1+k] (placedSeed root admission a hg hroot (enter u)))‖ ≤ ε + ρ^k := by
  let I := placedSeed root admission a hg hroot
  let place : Iso V (Body (x := x) (d := d) (D := D)) :=
    I.comp ((admission.rotate g a).toLinearIsometry.comp enter)
  have hplace (v : V.E) : place v = I (admission.rotate g a (enter v)) := rfl
  have hspan (v : V.E) : place v ∈ PartnerComparison.initial (data G' A K E hmargin decay) root.val := by
    rw [hplace]
    exact placedSeed_mem_initial root admission G' A K E hmargin decay a hg hroot _
  have htrace :
      (∑ i, ∑ n ∈ Finset.range (root.val+1),
        ‖firstUpperZero G' A K E hmargin decay (place (e i)) n‖ ^ 2) ≤
        ε ^ 2 / ((root.val + 1 : ℕ) : ℝ) := by
    apply le_trans _ hbudget
    rw [show (Fintype.card ι : ℝ) * t = ∑ _i : ι, t by simp]
    apply Finset.sum_le_sum
    intro i _
    simp_rw [hplace]
    change (∑ n ∈ Finset.range (root.val+1), ‖firstUpperZero G' A K E hmargin decay
      (placedSeed root admission a hg hroot (admission.rotate g a (enter (e i)))) n‖ ^ 2) ≤ t
    rw [placedSeed_loss_eq root admission G' A K E hmargin decay hsep hroot a hg,
      (admission.rotate g a).symm_apply_apply]
    exact logicalEffect_le_of_menuError x H A root G E J hJ hsep
      (fun j => L.enter (enter (e j))) z G' hmix hpass i
  obtain ⟨v,hv⟩ := hInvariant u
  have hvnorm : ‖v‖ ≤ 1 := by
    rw [← enter.norm_map v, hv, (admission.rotate g a).symm.norm_map, enter.norm_map]
    exact hu
  have hval : place v = I (enter u) := by
    rw [hplace, hv, (admission.rotate g a).apply_symm_apply]
  have hres := residual_of_logical_trace G' A K E hmargin decay e place hρ hε hret
    root.val k hspan htrace v hvnorm
  rwa [hval] at hres

/-- The same body test controls both strong exits of the literal seed
and all its later residuals. The prefix comparison is taken on that
seed with its original sign normalization. -/
theorem finished_of_fixedSeedMenu
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {V : Hilbert} {ι : Type} [Fintype ι] [Nonempty ι] (e : OrthonormalBasis ι ℂ V.E)
    (enter : Iso V (Dits n))
    (z : MixerTuple (fun j : J => dimension d j.val)) (hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {t R B ε : ℝ}
    (hpass : logicalMenuError x H A root (F := F) G E J hJ (fun i => L.enter (enter (e i))) z ≤ t)
    (hprice : (Fintype.card ι : ℝ) * t ≤ stationaryResidenceThreshold R / ((root.val + 1 : ℕ) : ℝ))
    (hR : 2 ≤ R) (hlog : 1 ≤ Real.log R) (hll : 1 ≤ Real.log (Real.log R))
    (hB : 1 + d.A * d.C ^ 2 / 2 ≤ B) (hB₀ : 0 ≤ B)
    (ht : 1 ≤ Real.log s.2.1) (hcompare : Real.log R / 2 ≤ Real.log s.2.1)
    (hlarge : ((25 : ℝ) * B ^ 3) ^ 2 ≤ Real.log R)
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g)
    (hInvariant : ∀ u, (admission.rotate g a).symm (enter u) ∈ Set.range enter)
    (u : V.E) (hu : ‖u‖ ≤ 1)
    (hprefix : let W := data G' A K E hmargin decay
      let v := PartnerEntry.seed admission W g a (enter u)
      let k := root.val + 1 + terminalExtraSlots R
      ‖W.Uphys^[k] v - W.U^[k] v‖ ≤ ε) :
    let W := data G' A K E hmargin decay
    PartnerComparison.Finished W (root.val + 1 + terminalExtraSlots R)
      (2 * ε + R ^ (-Real.log (Real.log R))) (PartnerEntry.seed admission W g a (enter u)) := by
  let W := data G' A K E hmargin decay
  let ρ := (Real.log R) ^ (-1/4 : ℝ)
  let δ := R ^ (-Real.log (Real.log R)) / 2
  let k := root.val + 1 + terminalExtraSlots R
  let v : W.K.E := placedSeed root admission a hg hroot (enter u)
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (by linarith) _
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hret m (hm : boundary d m) j : terminalRetention G' F hm j ≤ ρ :=
    canonical_terminal_retention G' F hB hB₀ ht hcompare hlog hlarge hm j
  have htail : ρ ^ terminalExtraSlots R ≤ δ := by
    simpa only [Real.rpow_zero, mul_one] using
      (terminal_arrival_budget hR hlog (by simpa only [zero_add] using hll : (0 : ℝ) + 1 ≤ _)
        hρ le_rfl (k := terminalExtraSlots R) le_rfl)
  have hres : ‖(1 - projector W.empty) (W.U^[k] v)‖ ≤ δ + ρ ^ terminalExtraSlots R :=
    residual_of_fixedSeedMenu root admission G' A K E hmargin decay G J hJ hsep hroot
      e enter z hmix hpass hρ hδ hret hprice a hg hInvariant (terminalExtraSlots R) u hu
  have hseed : PartnerEntry.seed admission W g a (enter u) = (1 / 2 : ℂ) • v :=
    seed_eq_placedInitial root admission G' A K E hmargin decay g a (enter u)
  have hspan := placedSeed_mem_initial root admission G' A K E hmargin decay a hg hroot (enter u)
  have hSeedSpan : PartnerEntry.seed admission W g a (enter u) ∈ PartnerComparison.initial W root.val := by
    rw [hseed]
    exact Submodule.smul_mem _ _ hspan
  have hliteral : ‖(1 - projector W.empty) (W.U^[k] (PartnerEntry.seed admission W g a (enter u)))‖ ≤ δ := by
    have hsmul (l : ℕ) : W.U^[l] ((1 / 2 : ℂ) • v) = (1 / 2 : ℂ) • W.U^[l] v := by
      induction l with
      | zero => rfl
      | succ l ih =>
        simp only [Function.iterate_succ_apply']
        rw [ih, map_smul]
    rw [hseed, hsmul, map_smul, norm_smul]
    norm_num only [norm_div, norm_one, Complex.norm_two]
    nlinarith only [hres, htail]
  have hfinished := finished_of_prefix G' A K E hmargin decay root.val k
    (by dsimp [k]; omega) (PartnerEntry.seed admission W g a (enter u)) hSeedSpan hprefix hliteral
  convert hfinished using 2
  dsimp [δ]
  ring

end QG.Scalar.Microscopic.StationaryExterior
