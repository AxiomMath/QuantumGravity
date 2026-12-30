import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHaarLift
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingRealInsert
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingVacancyBanks

/-! Orthogonal Haar and energy insertions into the actual framed vacancy banks. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.BindingFrameBankInsert

/-- A bank selection for one input spectral piece. The coefficient reference uses the
whole strip and the energy profile is supported in the specified bin of that strip. -/
structure Plan (ι : Type*) where
  strip : ℕ
  label : ι ↪ ℕ
  even : Bool
  radius : ℝ
  bin : Set ℝ
  in_strip : bin ⊆ stripWindow strip
  measured : MeasurableSet bin
  bounded : Bornology.IsBounded bin
  positive : 0 < volume bin
  recoil : bin ×ˢ Metric.ball (0 : Space3) radius ⊆ vacancyRegion (stripWindow strip)

open private VacancyFrameFamily.sideInsert VacancyFrameFamily.mateInsert
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingRealInsert
open private bindingReal_cut_mate bindingReal_momentum_preimage bindingReal_energy_preimage
  bindingReal_cut_congr from QG.Scalar.BlackHoles.Binding.Vacancies.BindingRealInsert

private def family : (p : Bool) → VacancyFrameFamily (if p then 4 else 3)
  | false => vacancyFrameFive
  | true => vacancyFrameSix

private theorem side_reads {c : Constants} (x : Realized c) (p : Bool) (j : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) {b : ℝ} (hb : ∀ d ∈ I, d ≤ b)
    (f : VacancyFrameL2 I) :
    (vacancyFramePatch x I j).reads (VacancyFrameFamily.sideInsert (family p) j x hI hb f) := by
  cases p
  · exact vacancyFrameFockFive_reads x j hI hb (Or.inl rfl) f
  · exact vacancyFrameFockSix_reads x j hI hb (Or.inl rfl) f

private theorem reflected_reads {c : Constants} (x : Realized c) (p : Bool) (j : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) {b : ℝ} (hb : ∀ d ∈ I, d ≤ b)
    (f : VacancyFrameL2 I) :
    (vacancyFramePatch x I j).reads (VacancyFrameFamily.mateInsert (family p) j x hI hb f) := by
  cases p
  · exact vacancyFrameFockFive_reads x j hI hb (Or.inr rfl) f
  · exact vacancyFrameFockSix_reads x j hI hb (Or.inr rfl) f

namespace Plan

variable {ι : Type*} (P : Plan ι) {c : Constants} (x : Realized c)

abbrev window := stripWindow P.strip

private theorem window_measurable : MeasurableSet P.window := measurableSet_Ico

private theorem window_upper (d : ℝ) (hd : d ∈ P.window) : d ≤ (P.strip : ℝ) + 1 :=
  hd.2.le

/-- The exact normalized energy insertion shared by all the slots. -/
def profile : VacancyMomentumFrameL2 P.radius →ₗᵢ[ℂ] VacancyFrameL2 P.window :=
  vacancyFrameEnergyLift P.measured P.bounded P.positive P.recoil

/-- Put one coefficient on the physical side of its selected slot. -/
def side (k : ι) : VacancyMomentumFrameL2 P.radius →ₗᵢ[ℂ] x.H.E :=
  (VacancyFrameFamily.sideInsert (family P.even) (P.label k) x P.window_measurable P.window_upper).comp P.profile

/-- The physical conjugate mate of one side coefficient. -/
def reflected (k : ι) (f : VacancyMomentumFrameL2 P.radius) : x.H.E :=
  x.θ.boundary.symmetry.mate (P.side x k f)

private theorem reflected_eq (k : ι) (f : VacancyMomentumFrameL2 P.radius) :
    P.reflected x k f =
      VacancyFrameFamily.mateInsert (family P.even) (P.label k) x P.window_measurable P.window_upper
        (vacancyFrameCoefficientMate P.window_measurable (P.profile f)) :=
  (family P.even).frameFockInsert_mate (P.label k) x P.window_measurable P.window_upper (P.profile f)

theorem side_slot_reads (k : ι) (f : VacancyMomentumFrameL2 P.radius) :
    (vacancyFramePatch x P.window (P.label k)).reads (P.side x k f) :=
  side_reads x P.even (P.label k) P.window_measurable P.window_upper (P.profile f)

theorem reflected_slot_reads (k : ι) (f : VacancyMomentumFrameL2 P.radius) :
    (vacancyFramePatch x P.window (P.label k)).reads (P.reflected x k f) := by
  rw [reflected_eq]
  exact reflected_reads x P.even (P.label k) P.window_measurable P.window_upper _

private theorem slots_orthogonal :
    OrthogonalFamily ℂ (fun _ : ι => VacancyMomentumFrameL2 P.radius) (P.side x) := by
  intro k l hkl f g
  exact VacancyPatchBanks.inner_eq_zero_of_apart x _ _
    (vacancyFramePatch_apart x P.window P.window (fun h => hkl (P.label.injective h)))
    (P.side_slot_reads x k f) (P.side_slot_reads x l g)

/-- The strong orthogonal sum of the physical side embeddings. -/
def sideSum : lp (fun _ : ι => VacancyMomentumFrameL2 P.radius) 2 →ₗᵢ[ℂ] x.H.E :=
  (P.slots_orthogonal x).linearIsometry

theorem sideSum_hasSum (f : lp (fun _ : ι => VacancyMomentumFrameL2 P.radius) 2) :
    HasSum (fun k => P.side x k (f k)) (P.sideSum x f) :=
  (P.slots_orthogonal x).hasSum_linearIsometry f

theorem reflected_hasSum (f : lp (fun _ : ι => VacancyMomentumFrameL2 P.radius) 2) :
    HasSum (fun k => P.reflected x k (f k)) (x.θ.boundary.symmetry.mate (P.sideSum x f)) := by
  let M := bindingRealFockMate x.θ.boundary.symmetry
  exact (P.sideSum_hasSum x f).map M.toLinearEquiv.toLinearMap.toAddMonoidHom M.continuous

private theorem side_reflected_slot_orthogonal (k l : ι)
    (f g : VacancyMomentumFrameL2 P.radius) : ⟪P.side x k f, P.reflected x l g⟫_ℂ = 0 := by
  by_cases h : k = l
  · subst l
    rw [reflected_eq]
    exact (family P.even).frameFockInsert_side_mate_orthogonal (P.label k) x
      P.window_measurable P.window_upper _ _
  · exact VacancyPatchBanks.inner_eq_zero_of_apart x _ _
      (vacancyFramePatch_apart x P.window P.window (fun he => h (P.label.injective he)))
      (P.side_slot_reads x k f) (P.reflected_slot_reads x l g)

private theorem inner_eq_zero_of_sums {κ : Type*}
    {f : ι → x.H.E} {g : κ → x.H.E} {u v : x.H.E}
    (hf : HasSum f u) (hg : HasSum g v) (hApart : ∀ k l, ⟪f k, g l⟫_ℂ = 0) : ⟪u, v⟫_ℂ = 0 := by
  have hslot (k : ι) : ⟪f k, v⟫_ℂ = 0 := by
    have h := hg.mapL (innerSL ℂ (f k))
    exact (h.congr_fun (fun l => (hApart k l).symm)).unique
      (hasSum_zero : HasSum (fun _ : κ => (0 : ℂ)) 0)
  have h := hf.mapL (innerSL ℂ v)
  apply inner_eq_zero_symm.mp
  exact (h.congr_fun (fun k => (inner_eq_zero_symm.mp (hslot k)).symm)).unique
    (hasSum_zero : HasSum (fun _ : ι => (0 : ℂ)) 0)

/-- Even the full summed side space is orthogonal to the conjugate-mate space. -/
theorem sideSum_reflected_orthogonal
    (f g : lp (fun _ : ι => VacancyMomentumFrameL2 P.radius) 2) :
    ⟪P.sideSum x f, x.θ.boundary.symmetry.mate (P.sideSum x g)⟫_ℂ = 0 :=
  inner_eq_zero_of_sums x (P.sideSum_hasSum x f) (P.reflected_hasSum x g)
    (fun k l => P.side_reflected_slot_orthogonal x k l (f k) (g l))

section Real

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (J : K ≃ₛₗᵢ[starRingEnd ℂ] K)
variable (C : K →ₗᵢ[ℂ] lp (fun _ : ι => VacancyMomentumFrameL2 P.radius) 2)

/-- The real bank insertion, normalized after forming the whole orthogonal side sum. -/
def insert : K →ₗᵢ[ℂ] x.H.E :=
  bindingRealInsert J (bindingRealFockMate x.θ.boundary.symmetry) ((P.sideSum x).comp C)
    (fun u v => P.sideSum_reflected_orthogonal x (C u) (C v))

theorem insert_hasSum (v : K) :
    HasSum (fun k => bindingRealWeight • (P.side x k (C v k) + P.reflected x k (C (J v) k)))
      (P.insert x J C v) := by
  change HasSum (fun k => bindingRealWeight • (P.side x k (C v k) + P.reflected x k (C (J v) k)))
    (bindingRealWeight • (P.sideSum x (C v) + x.θ.boundary.symmetry.mate (P.sideSum x (C (J v)))))
  exact ((P.sideSum_hasSum x (C v)).add (P.reflected_hasSum x (C (J v)))).const_smul bindingRealWeight

theorem insert_mate (hJ : Function.Involutive J) (v : K) :
    x.θ.boundary.symmetry.mate (P.insert x J C v) = P.insert x J C (J v) :=
  bindingRealInsert_mate J (bindingRealFockMate x.θ.boundary.symmetry) ((P.sideSum x).comp C)
    (fun u v => P.sideSum_reflected_orthogonal x (C u) (C v)) hJ x.θ.boundary.symmetry.involutive v

private theorem real_slot_reads (k : ι) (f g : VacancyMomentumFrameL2 P.radius) :
    (vacancyFramePatch x P.window (P.label k)).reads
      (bindingRealWeight • (P.side x k f + P.reflected x k g)) := by
  let V := vacancyFramePatch x P.window (P.label k)
  let S := VacancyPatchBanks.readSubspace x V P.window_measurable
  have h := VacancyPatchBanks.mem_readSubspace x V P.window_measurable
  exact (h _).mp (S.smul_mem _ (S.add_mem
    ((h _).mpr (P.side_slot_reads x k f)) ((h _).mpr (P.reflected_slot_reads x k g))))

/-- Every slot has the canonical physical reads, and closure gives the full bank reads. -/
theorem insert_reads (V : Vacancy x P.window)
    (hV : ∀ k v, (vacancyFramePatch x P.window (P.label k)).reads v → V.reads v) (v : K) :
    V.reads (P.insert x J C v) :=
  VacancyPatchBanks.reads_hasSum x V P.window_measurable (P.insert_hasSum x J C v)
    (fun k => hV k _ (P.real_slot_reads x k (C v k) (C (J v) k)))

/-- Separated physical labels make the completed insertions orthogonal at any windows. -/
theorem insert_orthogonal_of_labels {κ K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    (Q : Plan κ) (J' : K' ≃ₛₗᵢ[starRingEnd ℂ] K')
    (D : K' →ₗᵢ[ℂ] lp (fun _ : κ => VacancyMomentumFrameL2 Q.radius) 2)
    (h : ∀ k l, P.label k ≠ Q.label l) (u : K) (v : K') :
    ⟪P.insert x J C u, Q.insert x J' D v⟫_ℂ = 0 :=
  inner_eq_zero_of_sums x (P.insert_hasSum x J C u) (Q.insert_hasSum x J' D v)
    (fun k l => VacancyPatchBanks.inner_eq_zero_of_apart x _ _
      (vacancyFramePatch_apart x P.window Q.window (h k l))
      (P.real_slot_reads x k (C u k) (C (J u) k))
      (Q.real_slot_reads x l (D v l) (D (J' v) l)))

private theorem insert_operator (A : x.H.E →L[ℂ] x.H.E) (F : K → K)
    (hSide : ∀ k v, A (P.side x k (C v k)) = P.side x k (C (F v) k))
    (hMate : ∀ k v, A (P.reflected x k (C (J v) k)) = P.reflected x k (C (J (F v)) k))
    (v : K) : A (P.insert x J C v) = P.insert x J C (F v) := by
  have h := (P.insert_hasSum x J C v).mapL A
  exact (h.congr_fun (fun k => by rw [map_smul, map_add, hSide, hMate])).unique
    (P.insert_hasSum x J C (F v))

end Real

section Laws

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (J : K ≃ₛₗᵢ[starRingEnd ℂ] K)
variable (C : K →ₗᵢ[ℂ] lp (fun _ : ι => VacancyMomentumFrameL2 P.radius) 2)

/-- Strong-sum covariance for a charge cut and its reflected source cut. -/
theorem insert_chargeCut {B : Set Four} (hB : MeasurableSet B)
    (F G : K → K) (hJ : Function.Semiconj J F G)
    (hF : ∀ k v, P.profile (C (F v) k) =
      vacancyFrameCoefficientCut (vacancyChargeCoordinates_measurable c hB) (P.profile (C v k)))
    (hG : ∀ k v, P.profile (C (G v) k) = vacancyFrameCoefficientCut
      (vacancyReflectTotals_measurePreserving.measurable (vacancyChargeCoordinates_measurable c hB))
      (P.profile (C v k))) (v : K) :
    x.F.charge.P B (P.insert x J C v) = P.insert x J C (F v) := by
  apply P.insert_operator x J C (x.F.charge.P B) F _ _ v
  · intro k w
    change x.F.charge.P B (VacancyFrameFamily.sideInsert (family P.even) (P.label k) x P.window_measurable
      P.window_upper (P.profile (C w k))) = VacancyFrameFamily.sideInsert (family P.even) (P.label k) x
        P.window_measurable P.window_upper (P.profile (C (F w) k))
    rw [hF]
    exact ((family P.even).frameFockInsert_intertwines (P.label k) x
      P.window_measurable P.window_upper (Or.inl rfl) hB _).symm
  · intro k w
    rw [reflected_eq, reflected_eq, hJ w, hG, ← bindingReal_cut_mate]
    exact ((family P.even).frameFockInsert_intertwines (P.label k) x
      P.window_measurable P.window_upper (Or.inr rfl) hB _).symm

/-- Every measurable momentum mask is preserved in actual physical momentum units. -/
theorem insert_momentumCut {A : Set Space3} (hA : MeasurableSet A)
    (F G : K → K) (hJ : Function.Semiconj J F G)
    (hF : ∀ k v, C (F v) k = vacancyMomentumFrameCut hA (C v k))
    (hG : ∀ k v, C (G v) k = vacancyMomentumFrameCut
      ((measurable_neg : Measurable fun p : Space3 => -p) hA) (C v k)) (v : K) :
    BindingSourceCoefficients.momentumCut x.F A (P.insert x J C v) = P.insert x J C (F v) := by
  let B := BindingSourceCoefficients.physicalMomentum c ⁻¹' A
  have hB : MeasurableSet B := ((measurable_const_smul (c.length / c.hbar)).comp measurable_snd) hA
  apply P.insert_chargeCut x J C hB F G hJ _ _ v
  · intro k w
    rw [hF]
    exact (vacancyFrameEnergyLift_momentumCut P.measured P.bounded P.positive P.recoil hA _).trans
      (bindingReal_cut_congr (bindingReal_momentum_preimage c A).symm _ _ _)
  · intro k w
    rw [hG]
    refine (vacancyFrameEnergyLift_momentumCut P.measured P.bounded P.positive P.recoil
      ((measurable_neg : Measurable fun p : Space3 => -p) hA) _).trans ?_
    exact bindingReal_cut_congr
      (congrArg (fun D => vacancyReflectTotals ⁻¹' D) (bindingReal_momentum_preimage c A).symm) _ _ _

private theorem profile_energyWindow {U : Set ℝ} (hU : MeasurableSet U) (hSub : P.bin ⊆ U)
    (f : VacancyMomentumFrameL2 P.radius) :
    vacancyFrameCoefficientCut (measurable_fst hU) (P.profile f) = P.profile f := by
  apply Lp.ext
  filter_upwards [vacancyFrameCoefficientCut_ae (measurable_fst hU) (P.profile f),
    vacancyFrameEnergyLift_vanishes P.measured P.bounded P.positive P.recoil f] with z hc hz
  rw [hc]
  by_cases hu : z ∈ Prod.fst ⁻¹' (Prod.fst ⁻¹' U : Set VacancyTotals)
  · exact indicator_of_mem hu _
  · rw [indicator_of_notMem hu]
    exact (hz (fun j => hu (hSub j))).symm

/-- The physical energy cut of any containing window fixes the whole strong sum. -/
theorem insert_energyWindow {U : Set ℝ} (hU : MeasurableSet U) (hSub : P.bin ⊆ U) (v : K) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' U) (P.insert x J C v) =
      P.insert x J C v := by
  let D := (fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' U
  have hD : MeasurableSet D := (measurable_const.mul measurable_id) hU
  change x.F.energy.P D _ = _
  rw [x.F.totalEnergy D hD]
  apply P.insert_chargeCut x J C (measurable_fst hD) id id (fun _ => rfl) _ _ v
  · intro k w
    exact (P.profile_energyWindow hU hSub _).symm.trans
      (bindingReal_cut_congr (bindingReal_energy_preimage c U).symm _ _ _)
  · intro k w
    exact (P.profile_energyWindow hU hSub _).symm.trans
      (bindingReal_cut_congr
        (congrArg (fun D => vacancyReflectTotals ⁻¹' D) (bindingReal_energy_preimage c U).symm) _ _ _)

/-- The exact physical energy-bin cut, including at refined bin endpoints. -/
theorem insert_energyBin (v : K) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' P.bin) (P.insert x J C v) =
      P.insert x J C v :=
  P.insert_energyWindow x J C P.measured subset_rfl v

/-- The containing unrefined strip cut fixes the same insert. -/
theorem insert_strip (v : K) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' P.window) (P.insert x J C v) =
      P.insert x J C v :=
  P.insert_energyWindow x J C P.window_measurable P.in_strip v

/-- Rest-Lorentz covariance of the entire real bank insertion. -/
theorem insert_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (F : K → K)
    (hJ : Function.Commute J F)
    (hF : ∀ k v, C (F v) k =
      vacancyMomentumFrameCoefficientRotation (vacancyLorentzRotation A hA) (C v k)) (v : K) :
    x.F.boost A (P.insert x J C v) = P.insert x J C (F v) := by
  let R := vacancyLorentzRotation A hA
  have hProfile (k : ι) (w : K) : P.profile (C (F w) k) =
      vacancyFrameCoefficientRotation P.window_measurable R (P.profile (C w k)) := by
    rw [hF]
    exact vacancyFrameEnergyLift_rotation P.window_measurable P.measured P.bounded P.positive P.recoil R _
  apply P.insert_operator x J C (x.F.boost A).toLinearIsometry.toContinuousLinearMap F _ _ v
  · intro k w
    change x.F.boost A (VacancyFrameFamily.sideInsert (family P.even) (P.label k) x P.window_measurable
      P.window_upper (P.profile (C w k))) = VacancyFrameFamily.sideInsert (family P.even) (P.label k) x
        P.window_measurable P.window_upper (P.profile (C (F w) k))
    rw [hProfile]
    exact (family P.even).frameFockInsert_rotation (P.label k) x
      P.window_measurable P.window_upper (Or.inl rfl) A hA _
  · intro k w
    change x.F.boost A (P.reflected x k (C (J w) k)) = P.reflected x k (C (J (F w)) k)
    rw [reflected_eq, reflected_eq, hJ w, hProfile, vacancyFrameCoefficientMate_rotation]
    exact (family P.even).frameFockInsert_rotation (P.label k) x
      P.window_measurable P.window_upper (Or.inr rfl) A hA _

/-- The parity eigenvalue is positive on six particles and negative on five. -/
def parity : ℂ := if P.even then 1 else -1

private theorem parity_of_count : ((-1 : ℂ) ^ ((if P.even then 4 else 3) + 2 : ℕ)) = P.parity := by
  cases h : P.even <;> norm_num [parity, h]

private theorem parity_conj : (starRingEnd ℂ) P.parity = P.parity := by
  cases h : P.even <;> simp [parity, h]

private theorem side_sign (k : ι) (f : VacancyMomentumFrameL2 P.radius) :
    x.θ.boundary.symmetry.sign (P.side x k f) = P.parity • P.side x k f := by
  rw [← P.parity_of_count]
  exact (family P.even).frameFockInsert_sign (P.label k) x
    P.window_measurable P.window_upper (Or.inl rfl) _

private theorem reflected_sign (k : ι) (f : VacancyMomentumFrameL2 P.radius) :
    x.θ.boundary.symmetry.sign (P.reflected x k f) = P.parity • P.reflected x k f := by
  rw [P.reflected_eq, ← P.parity_of_count]
  exact (family P.even).frameFockInsert_sign (P.label k) x
    P.window_measurable P.window_upper (Or.inr rfl) _

/-- The real strong sum has the intended physical scalar sign. -/
theorem insert_sign (v : K) :
    x.θ.boundary.symmetry.sign (P.insert x J C v) = P.parity • P.insert x J C v := by
  rw [← map_smul]
  apply P.insert_operator x J C x.θ.boundary.symmetry.sign.toLinearIsometry.toContinuousLinearMap
    (fun w => P.parity • w) _ _ v
  · intro k w
    change x.θ.boundary.symmetry.sign (P.side x k (C w k)) = P.side x k (C (P.parity • w) k)
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, map_smul, P.side_sign]
  · intro k w
    change x.θ.boundary.symmetry.sign (P.reflected x k (C (J w) k)) =
      P.reflected x k (C (J (P.parity • w)) k)
    rw [map_smulₛₗ, P.parity_conj, map_smul, lp.coeFn_smul, Pi.smul_apply, P.reflected_sign]
    change _ = bindingRealFockMate x.θ.boundary.symmetry
      (P.side x k (P.parity • C (J w) k))
    rw [map_smul, map_smulₛₗ, P.parity_conj]
    rfl

theorem insert_sign_intertwines (S : K → K) (hS : ∀ v, S v = P.parity • v) (v : K) :
    x.θ.boundary.symmetry.sign (P.insert x J C v) = P.insert x J C (S v) := by
  rw [P.insert_sign, hS, map_smul]

end Laws

section Haar

variable [Countable ι] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (ρ : VacancySO3 →* (K ≃ₗᵢ[ℂ] K))
variable (hρ : ∀ v : K, Continuous fun g => ρ g v)
variable (basis : HilbertBasis ι ℂ K)
variable (J : BindingHaarMomentumL2 K P.radius ≃ₛₗᵢ[starRingEnd ℂ] BindingHaarMomentumL2 K P.radius)

/-- The Haar scalar lift supplies the slotwise mask intertwining automatically. -/
theorem insert_haar_momentumCut {A : Set Space3} (hA : MeasurableSet A)
    (hJ : ∀ v, J (bindingHaarIndicator hA v) =
      bindingHaarIndicator ((measurable_neg : Measurable fun p : Space3 => -p) hA) (J v))
    (v : BindingHaarMomentumL2 K P.radius) :
    BindingSourceCoefficients.momentumCut x.F A (P.insert x J (bindingHaarScalarLift ρ hρ basis) v) =
      P.insert x J (bindingHaarScalarLift ρ hρ basis) (bindingHaarIndicator hA v) :=
  P.insert_momentumCut x J (bindingHaarScalarLift ρ hρ basis) hA _ _ hJ
    (fun k w => bindingHaarScalarLift_momentumCut ρ hρ basis hA w k)
    (fun k w => bindingHaarScalarLift_momentumCut ρ hρ basis
      ((measurable_neg : Measurable fun p : Space3 => -p) hA) w k) v

/-- Only the source mate's commutation with the supplied Haar action is needed for rotation. -/
theorem insert_haar_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (hJ : Function.Commute J (bindingHaarMomentumRotation ρ (vacancyLorentzRotation A hA)))
    (v : BindingHaarMomentumL2 K P.radius) :
    x.F.boost A (P.insert x J (bindingHaarScalarLift ρ hρ basis) v) =
      P.insert x J (bindingHaarScalarLift ρ hρ basis)
        (bindingHaarMomentumRotation ρ (vacancyLorentzRotation A hA) v) :=
  P.insert_rotation x J (bindingHaarScalarLift ρ hρ basis) A hA _ hJ
    (fun k w => bindingHaarScalarLift_rotation ρ hρ basis (vacancyLorentzRotation A hA) w k) v

end Haar

end Plan

private def slotAt {α β ι : Type*} (label : (α × β) ↪ ℕ) (a : α) (slots : ι ↪ β) : ι ↪ ℕ where
  toFun k := label (a, slots k)
  inj' _ _ h := slots.injective (congrArg Prod.snd (label.injective h))

private theorem strip_bounded (i : ℕ) : Bornology.IsBounded (stripWindow i) :=
  (isCompact_Icc : IsCompact (Icc (i : ℝ) ((i : ℝ) + 1))).isBounded.subset Ico_subset_Icc_self

private theorem strip_positive (i : ℕ) : 0 < volume (stripWindow i) := by
  rw [stripWindow, Real.volume_Ico, ENNReal.ofReal_pos]
  linarith

private theorem refined_subset (i : ℕ) (k : Fin (BindingMesh.count i)) :
    BindingMesh.bin i k ⊆ stripWindow i := by
  rw [← BindingMesh.bin_cover]
  exact subset_iUnion (BindingMesh.bin i) k

private theorem refined_positive (i : ℕ) (k : Fin (BindingMesh.count i)) :
    0 < volume (BindingMesh.bin i k) := by
  rw [BindingMesh.bin, Real.volume_Ico, ENNReal.ofReal_pos]
  exact sub_pos.mpr (Real.log_lt_log (BindingMesh.endpoint_pos i k)
    (BindingMesh.endpoint_strictMono i (Nat.lt_succ_self _)))

/-- Select internal slots in a canonical first-chain vacancy using the full first strip. -/
def first {ι : Type*} (m j : ℕ) (slots : ι ↪ ℕ) (even : Bool) (r : ℝ)
    (hRecoil : stripWindow (BindingHeadSupport.firstStrip m) ×ˢ Metric.ball (0 : Space3) r ⊆
      vacancyRegion (stripWindow (BindingHeadSupport.firstStrip m))) : Plan ι where
  strip := BindingHeadSupport.firstStrip m
  label := slotAt BindingVacancyBanks.firstLabel (m, j) slots
  even := even
  radius := r
  bin := stripWindow (BindingHeadSupport.firstStrip m)
  in_strip := subset_rfl
  measured := measurableSet_Ico
  bounded := strip_bounded _
  positive := strip_positive _
  recoil := hRecoil

/-- Select internal slots in exactly one refined bin of the canonical assigned-chain vacancy. -/
def assigned {ι : Type*} (i m j : ℕ) (k : Fin (BindingMesh.count i)) (slots : ι ↪ ℕ)
    (even : Bool) (r : ℝ)
    (hRecoil : BindingMesh.bin i k ×ˢ Metric.ball (0 : Space3) r ⊆
      vacancyRegion (stripWindow i)) : Plan ι where
  strip := i
  label := slotAt BindingVacancyBanks.assignedLabel (i, m, j)
    (slotAt (BindingVacancyBanks.assignedSlot i) k slots)
  even := even
  radius := r
  bin := BindingMesh.bin i k
  in_strip := refined_subset i k
  measured := measurableSet_Ico
  bounded := (strip_bounded i).subset (refined_subset i k)
  positive := refined_positive i k
  recoil := hRecoil

/-- Refined bins use distinct canonical shape labels even at the same row and depth. -/
theorem assigned_labels_ne {ι κ : Type*} (i m j : ℕ) {k l : Fin (BindingMesh.count i)} (hkl : k ≠ l)
    (slots : ι ↪ ℕ) (slots' : κ ↪ ℕ) (even even' : Bool) (r r' : ℝ)
    (hk : BindingMesh.bin i k ×ˢ Metric.ball (0 : Space3) r ⊆ vacancyRegion (stripWindow i))
    (hl : BindingMesh.bin i l ×ˢ Metric.ball (0 : Space3) r' ⊆ vacancyRegion (stripWindow i))
    (a : ι) (b : κ) :
    (assigned i m j k slots even r hk).label a ≠ (assigned i m j l slots' even' r' hl).label b := by
  intro h
  exact hkl (congrArg Prod.fst ((BindingVacancyBanks.assignedSlot i).injective
    (congrArg Prod.snd (BindingVacancyBanks.assignedLabel.injective h))))

/-- The real first-chain insertion has exactly the reads of its canonical bank. -/
theorem first_reads {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {c : Constants} (x : Realized c) (m j : ℕ) (slots : ι ↪ ℕ) (even : Bool) (r : ℝ)
    (hRecoil : stripWindow (BindingHeadSupport.firstStrip m) ×ˢ Metric.ball (0 : Space3) r ⊆
      vacancyRegion (stripWindow (BindingHeadSupport.firstStrip m)))
    (J : K ≃ₛₗᵢ[starRingEnd ℂ] K) (C : K →ₗᵢ[ℂ] lp (fun _ : ι => VacancyMomentumFrameL2 r) 2)
    (v : K) :
    (BindingVacancyBanks.firstVacancy x m j).reads
      ((first m j slots even r hRecoil).insert x J C v) :=
  (first m j slots even r hRecoil).insert_reads x J C (BindingVacancyBanks.firstVacancy x m j)
    (fun a _ h => BindingVacancyBanks.first_reads_copy x m j (slots a) h) v

/-- The real refined-bin insertion has the reads of the canonical assigned bank. -/
theorem assigned_reads {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {c : Constants} (x : Realized c) (i m j : ℕ) (k : Fin (BindingMesh.count i)) (slots : ι ↪ ℕ)
    (even : Bool) (r : ℝ)
    (hRecoil : BindingMesh.bin i k ×ˢ Metric.ball (0 : Space3) r ⊆ vacancyRegion (stripWindow i))
    (J : K ≃ₛₗᵢ[starRingEnd ℂ] K) (C : K →ₗᵢ[ℂ] lp (fun _ : ι => VacancyMomentumFrameL2 r) 2)
    (v : K) :
    (BindingVacancyBanks.assignedVacancy x i m j).reads
      ((assigned i m j k slots even r hRecoil).insert x J C v) :=
  (assigned i m j k slots even r hRecoil).insert_reads x J C (BindingVacancyBanks.assignedVacancy x i m j)
    (fun a _ h => BindingVacancyBanks.assigned_reads_copy x i m j (k, slots a) h) v

end QG.Scalar.Binding.BindingFrameBankInsert
