import QG.Scalar.Scattering.DatedPackets.DatedFlightLegCut
import QG.Scalar.Scattering.DatedPackets.DatedFlightDaughters
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularWindows

/-! Exclusion of a closed momentum ball in every occupation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

/-- Project to configurations with every leg strictly above the given
Cartesian radius. This is the vacuum event on the closed low ball. -/
def datedLegFloor {H : Hilbert} (S : Sectors H) (R : ℝ) : Op H :=
  ((relativeEntry_countBandNumber {k : Space3 | ‖k‖ ≤ R}
    (measurableSet_Iic.preimage continuous_norm.measurable)).spectral S).P (Iio 1)

open private sharpBandCount_eq_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
open private sharpOffBand_projection_expVec amplitude_offBand
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private orderedCount_wave from QG.Scalar.Scattering.Products.OrderedPower
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert}

private theorem floor_wave (S : Sectors H) (R : ℝ) (n : ℕ) (u : H.E) :
    ∀ᵐ k ∂volume, S.wave n (datedLegFloor S R u) k =
      if ∀ i, R < ‖k i‖ then S.wave n u k else 0 := by
  let V := {k : Space3 | ‖k‖ ≤ R}
  have hV : MeasurableSet V := measurableSet_Iic.preimage continuous_norm.measurable
  let N := relativeEntry_countBandNumber V hV
  filter_upwards [N.spectral_event S (Iio 1) measurableSet_Iio n u] with k hk
  have he : N.value n k ∈ Iio (1 : ℝ) ↔ ∀ i, R < ‖k i‖ := by
    change (∑ i : Fin n, if k i ∈ V then (1 : ℝ) else 0) < 1 ↔ _
    constructor
    · intro h i
      by_contra! hi
      have h₁ := Finset.single_le_sum (f := fun j => if k j ∈ V then (1 : ℝ) else 0)
        (fun j _ => by split <;> norm_num) (Finset.mem_univ i)
      exact h.not_ge ((ite_eq_left (show k i ∈ V from hi)).symm.trans_le h₁)
    · intro h
      have hv (i) : k i ∉ V := not_le.mpr (h i)
      simp [hv]
  exact hk.trans (if_congr he rfl rfl)

theorem datedLegFloor_iff {S : Sectors H} {R : ℝ} {u : H.E} :
    datedLegFloor S R u = u ↔
      ∀ n, ∀ᵐ k ∂volume, S.wave n u k ≠ 0 → ∀ i, R < ‖k i‖ := by
  constructor
  · intro h n
    filter_upwards [floor_wave S R n u] with k hk hn
    rw [h] at hk
    exact of_not_not fun hno => hn (hk.trans (ite_eq_right hno))
  · intro h
    apply S.ext
    intro n
    filter_upwards [floor_wave S R n u,h n] with k hk hs
    by_cases h₀ : S.wave n u k = 0
    · simp only [hk,h₀,ite_self]
    exact hk.trans (ite_eq_left (hs h₀))

theorem datedLegFloor_mono {S : Sectors H} {r R : ℝ} {u : H.E} (hr : r ≤ R)
    (h : datedLegFloor S R u = u) : datedLegFloor S r u = u := by
  apply datedLegFloor_iff.mpr
  intro n
  filter_upwards [datedLegFloor_iff.mp h n] with k hk hv i
  exact hr.trans_lt (hk hv i)

theorem datedLegFloor_count (S : Sectors H) (R : ℝ) (n : ℕ) (u : H.E) :
    datedLegFloor S R (orderedCount S n u) = orderedCount S n (datedLegFloor S R u) := by
  apply S.ext
  intro m
  filter_upwards [floor_wave S R m (orderedCount S n u), floor_wave S R m u,
    orderedCount_wave S n m u,orderedCount_wave S n m (datedLegFloor S R u)]
    with k hk hv hn hm
  rw [hk,hm,hn,hv]
  by_cases h : m = n <;> simp [h]

private theorem floor_exp (S : Sectors H) (R : ℝ) {g : Amp} (hg : Amplitude g) :
    datedLegFloor S R (S.expVec g) =
      S.expVec ({k : Space3 | ‖k‖ ≤ R}ᶜ.indicator g) := by
  let V := {k : Space3 | ‖k‖ ≤ R}
  have hV : MeasurableSet V := measurableSet_Iic.preimage continuous_norm.measurable
  rw [← sharpOffBand_projection_expVec S hV hg, ← sharpBandCount_zero_projection S hV]
  apply S.ext
  intro n
  filter_upwards [floor_wave S R n (S.expVec g),
    (sharpBandCount V hV).spectral_event S {0} (measurableSet_singleton _) n (S.expVec g)]
    with k hk hn
  rw [hk,hn,Set.mem_singleton_iff,sharpBandCount_eq_zero hV]
  simp only [V,mem_ofPred_eq,not_le]

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}

private theorem floor_config (p : Packets x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (R : ℝ) (h : realFrameSpace) :
    ∃ b, datedLegFloor S R (S.expVec (configuration h)) = S.expVec (configuration b) ∧
      orderedPower S 1 b = orderedPower S 1 h -
        x.F.energy.P (Iic (c.hbar * R)) (orderedPower S 1 h) := by
  obtain ⟨u,hu,he⟩ := datedFlight_power_mask p S hF R h
  refine ⟨h-u,?_,?_⟩
  · rw [floor_exp S R (config_valid h)]
    refine S.expVec_congr (amplitude_offBand
      (measurableSet_Iic.preimage continuous_norm.measurable) (config_valid h))
      (config_valid _) ?_
    refine ((Boson.undo_congr (datedFlight_frame_compl R h u hu)).trans ?_).symm
    filter_upwards with y
    by_cases hy : ‖y‖ ≤ R
    · rw [indicator_of_notMem (notMem_compl_iff.mpr (show y ∈ {k : Space3 | ‖k‖ ≤ R} from hy))]
      funext i
      simp [undoScalar,hy]
    · rw [indicator_of_mem (mem_compl (show y ∉ {k : Space3 | ‖k‖ ≤ R} from hy))]
      funext i
      simp [configuration,undoScalar,hy]
  · rw [he]
    apply eq_sub_of_add_eq
    rw [← orderedPower_add, sub_add_cancel]

theorem datedLegFloor_projection (p : Packets x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (R : ℝ) :
    let P := datedLegFloor S R
    P.adjoint = P ∧ (∀ v, P (P v) = P v) ∧ P S.vac = S.vac ∧
      (∀ k v, orderedSplit S 1 k (P v) = orderedTensorMap P P (orderedSplit S 1 k v)) ∧
      ∀ v, P (orderedCount S 1 v) =
        orderedCount S 1 v - x.F.energy.P (Iic (c.hbar * R)) (orderedCount S 1 v) := by
  intro P
  let F := (relativeEntry_countBandNumber {k : Space3 | ‖k‖ ≤ R}
    (measurableSet_Iic.preimage continuous_norm.measurable)).spectral S
  have hPP : P * P = P := by
    change F.P (Iio 1) * F.P (Iio 1) = F.P (Iio 1)
    rw [← F.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  refine ⟨(F.symm _ measurableSet_Iio).adjoint_eq, fun v => DFunLike.congr_fun hPP v, ?_, ?_, ?_⟩
  · change datedLegFloor S R (S.expVec 0) = S.expVec 0
    rw [floor_exp S R zero_amplitude]
    change S.expVec ({k : Space3 | ‖k‖ ≤ R}ᶜ.indicator (fun _ => 0)) = S.expVec 0
    rw [indicator_zero]
    rfl
  · intro k
    have he : orderedSplit S 1 k ∘L P = orderedTensorMap P P ∘L orderedSplit S 1 k := by
      apply onTotal (config_total S)
      intro h
      obtain ⟨b,hb,_⟩ := floor_config p S hF R h
      have hp (m) : P (orderedPower S m h) = orderedPower S m b := by
        rw [orderedPower, show P = datedLegFloor S R from rfl, datedLegFloor_count, hb]
        rfl
      simp only [ContinuousLinearMap.comp_apply, show P (S.expVec (configuration h)) = _ from hb,
        orderedSplit_exp, orderedTensorMap_pure, hp]
    exact fun v => DFunLike.congr_fun he v
  · let C := orderedCount S 1
    have he : P ∘L C = C - x.F.energy.P (Iic (c.hbar * R)) ∘L C := by
      apply onTotal (config_total S)
      intro h
      obtain ⟨b,hb,hb'⟩ := floor_config p S hF R h
      simp only [C,P,ContinuousLinearMap.comp_apply,sub_apply,datedLegFloor_count,hb]
      exact hb'
    exact fun v => DFunLike.congr_fun he v

end QG.Scalar.Scattering
