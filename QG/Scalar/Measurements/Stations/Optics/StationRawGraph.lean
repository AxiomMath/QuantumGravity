import QG.Scalar.Measurements.Stations.Optics.StationRawGraphGrowth
import QG.Scalar.Measurements.Stations.Optics.StationRawGraphClosed
import QG.Scalar.Measurements.Stations.Optics.StationRawGraphInitial
import QG.Scalar.Measurements.Stations.Pulses.StationArrayMixProfiles
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed
import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

/-! Raw synthesis from columnwise comoving errors, uniformly for every injected sublist. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry (boundedReal_congr lower_X)
open QG.Scalar.Geometry.DifferenceProof (amplitudeSum amplitudeReal mapValid mapRealSum normCongr)
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open private weightedLinear from QG.Scalar.Geometry.Normalization.DifferenceCalculus
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private prefixNorm_add prefixNorm_sum from QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem stationRawGraph_sum_extend {α β M : Type} [Fintype α] [Fintype β]
    [AddCommMonoid M] {e : α → β} (he : Function.Injective e) (v : α → ℝ)
    (F : β → ℝ → M) (hzero : ∀ j, F j 0 = 0) :
    (∑ j, F j (Function.extend e v (fun _ => 0) j)) = ∑ i, F (e i) (v i) := by
  classical
  let s := Finset.univ.image e
  calc
    _ = ∑ j ∈ s, F j (Function.extend e v (fun _ => 0) j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun j _ hj => ?_
      rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ =>
        hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)), hzero]
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ h => he h)]
      exact Finset.sum_congr rfl fun i _ => by rw [he.extend_apply]

private theorem stationRawGraph_perturb {α : Type} [Fintype α] {g u : α → Amp}
    (v : α → ℝ) {η : ℝ} (hη : 0 ≤ η) (hcount : (Fintype.card α : ℝ)*η ≤ 1)
    (hu : Amplitude (∑ i, v i • u i))
    (herr : ∀ i, Amplitude (g i - u i) ∧ normAmp (g i - u i) ≤ η) :
    normAmp (∑ i, v i • g i) ≤ normAmp (∑ i, v i • u i) + Real.sqrt (∑ i, (v i)^2) := by
  let r := Real.sqrt (∑ i, (v i)^2)
  let E (i : α) := v i • (g i - u i)
  have hE (i : α) : Amplitude (E i) := amplitudeReal _ (herr i).1
  have hsum : (∑ i, v i • g i) = (∑ i, v i • u i) + ∑ i, E i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [E, smul_sub]; abel
  rw [hsum]
  refine (prefixNorm_add hu (amplitudeSum _ (fun i _ => hE i))).trans (add_le_add_right ?_ _)
  refine (prefixNorm_sum _ E (fun i _ => hE i)).trans ?_
  calc
    _ ≤ ∑ _ : α, η*r := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hv : |v i| ≤ r := Real.abs_le_sqrt
        (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
      change normAmp (v i • (g i - u i)) ≤ η*r
      rw [normAmp_real_smul _ (herr i).1, mul_comm η]
      exact (mul_le_mul_of_nonneg_left (herr i).2 (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hv hη)
    _ = ((Fintype.card α : ℝ)*η)*r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcount (Real.sqrt_nonneg _)

theorem stationRawGraph {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {p : Param}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ G > (0:ℝ), ∃ m ≥ (1:ℝ), ∀ {N : ℕ}, 1 ≤ (N:ℝ)/b → 0 < N →
    ∀ θ ∈ Metric.closedBall p B.r, ∀ t ∈ Set.Icc 0 (τ/2),
    ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] (f : ι → Bool → Amp), stationBoundedAxesOn N b G f →
    ∀ (a : ι' → ι), Function.Injective a →
    let ideal := fun j : AxisIndex ι' => (S [(B.z θ,t)]).direct (f (a j.1) j.2)
    ∀ (g : AxisIndex ι' → Amp) {η : ℝ}, 0 ≤ η → (Fintype.card (AxisIndex ι'):ℝ)*η ≤ 1 →
    (∀ j, Amplitude (g j) ∧ normAmp (g j - ideal j) ≤ η ∧
      X 3 (toEnergy c (g j - ideal j)) ∧ xNorm 3 (toEnergy c (g j - ideal j)) ≤ η) →
    let ω := (N:ℝ)/b
    stationSynthesisBound g m ∧
      ∀ v : AxisIndex ι' → ℝ, let q := toEnergy c (∑ j, v j • g j)
        ∀ l : ℕ, l ≤ 3 → xNorm l q ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2) := by
  have hHalf : 0 < τ/2 := half_pos hτ
  obtain ⟨d, hd, _, K, hK, hGrowth⟩ :=
    stationRawGraph_growth F (R := 1) hHalf zero_lt_one
  obtain ⟨L, hL, hMatch⟩ := hF.singletons
  refine ⟨d, hd, ?_⟩
  intro χ hχ b p B hsmall G hG
  let M := K*(16*Real.sqrt c.hbar*G)
  let m := max (L*G) M + 1
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨m, le_add_of_nonneg_left (hM.trans (le_max_right _ _)), ?_⟩
  intro N hω hN θ hθ t ht ι ι' _ _ f hf a ha ideal g η hη hcount herr ω
  let z := B.z θ
  let A := S [(z,t)]
  have hA : BoundedReal A.direct := A.continuous.1
  have hReg : Canonical.Regular e [(z,τ/2)] := by
    apply (B.D θ).regular.2.2.2.2.2.2.2
    rw [B.slab]
    exact ⟨by linarith only [hτ], by linarith only [hτ]⟩
  obtain ⟨R, hR, _⟩ := hMatch hReg
  rw [uIcc_of_le hHalf.le] at hR
  obtain ⟨hBound, hOrd, hCore⟩ := hR t ht
  have hDirect (u : Amp) (hu : Amplitude u) : normAmp (A.direct u) ≤ L*normAmp u :=
    (normCongr (hOrd u hu)).le.trans (hBound.2 u hu).1
  have hFlow := hGrowth (Canonical.CarrierLabels.smoothLabels c z) (hsmall θ hθ).le t
    ((abs_of_nonneg ht.1).trans_le ht.2)
  have hGraph (l : ℕ) (hl : l ≤ 3) (u : Amp) (hu : Amplitude u)
      (hU : X l (toEnergy c u)) :
      X l (toEnergy c (A.direct u)) ∧
        xNorm l (toEnergy c (A.direct u)) ≤ K*xNorm l (toEnergy c u) := by
    refine stationRawGraph_extend c l hA (zero_lt_one.trans_le hK) (fun w hw hSmooth => ?_) hu hU
    let v := toEnergy c w
    have hv := QG.Scalar.Fields.toAmp_toEnergy c w
    have hAmp := (amplitude_congr hv).mpr hw
    have hEq : A.direct w =ᵐ[volume] toAmp c (F.tangent (energyData c z) v t) :=
      (boundedReal_congr hA hw hAmp hv.symm).trans (hCore v ⟨hSmooth, hAmp⟩)
    have hToEnergy : toEnergy c (A.direct w) =ᵐ[volume]
        toEnergy c (toAmp c (F.tangent (energyData c z) v t)) :=
      hEq.mono (fun _ hk => by simp only [toEnergy, weightedAmp, hk])
    have hEnergy := hToEnergy.trans (toEnergy_toAmp c _)
    have hWeighted := xWeight_congr (m := l) hEnergy
    exact ⟨(amplitude_congr hWeighted).mpr ((hFlow.2.2 hSmooth).1 l),
      (normCongr hWeighted).le.trans ((hFlow.2.2 hSmooth).2 l hl)⟩
  let embed (j : AxisIndex ι') : AxisIndex ι := (a j.1, j.2)
  have hEmbed : Function.Injective embed := fun _ _ h =>
    Prod.ext (ha (congrArg Prod.fst h)) (congrArg (fun j : AxisIndex ι => j.2) h)
  let column (j : AxisIndex ι') := f (a j.1) j.2
  have hColumn (j : AxisIndex ι') : Amplitude (column j) := by
    rcases j with ⟨i, s⟩
    cases s with
    | false => exact (hf.1.1 (a i)).1
    | true => exact (hf.1.1 (a i)).2
  have hIdeal (v : AxisIndex ι' → ℝ) :
      let r := Real.sqrt (∑ j, (v j)^2)
      let u := ∑ j, v j • ideal j
      Amplitude u ∧ normAmp u ≤ (L*G)*r ∧
        ∀ l : ℕ, l ≤ 3 → X l (toEnergy c u) ∧
          xNorm l (toEnergy c u) ≤ M*ω^l*Real.sqrt ω*r := by
    intro r u
    let vFull := Function.extend embed v (fun _ => 0)
    let input := ∑ j, v j • column j
    have hSq : (∑ i : ι, ∑ s : Bool, (vFull (i,s))^2) = ∑ j, (v j)^2 := by
      simpa only [Fintype.sum_prod_type] using
        stationRawGraph_sum_extend hEmbed v (fun _ x => x^2) (fun _ => by norm_num)
    have hInput : (∑ i : ι, ∑ s : Bool, vFull (i,s) • f i s) = input := by
      simpa only [input, Fintype.sum_prod_type, vFull, embed, column] using
        stationRawGraph_sum_extend hEmbed v (fun i x => x • f i.1 i.2) (fun _ => by simp)
    have hInit := (hf.2 (fun i s => vFull (i,s))).2.2.2
    dsimp only at hInit
    rw [hSq, hInput] at hInit
    have h₀ : Amplitude input ∧ normAmp input ≤ G*r := by
      have hOne : weightedAmp input (fun _ => 1) = input := by
        funext k
        exact one_smul ℝ (input k)
      simpa only [pow_zero, mul_one, hOne] using hInit 0 (by omega)
    have h₄ : Amplitude (weightedAmp input (fun k => (1+b*‖k‖)^4)) ∧
        normAmp (weightedAmp input (fun k => (1+b*‖k‖)^4)) ≤ (N:ℝ)^4*(G*r) := by
      exact ⟨(hInit 4 (by omega)).1, (hInit 4 (by omega)).2.trans_eq (by ring)⟩
    have hEq : A.direct input =ᵐ[volume] u := mapRealSum hA _ v (fun j _ => hColumn j)
    refine ⟨(amplitude_congr hEq).mp (mapValid hA h₀.1), ?_, ?_⟩
    · rw [← normCongr hEq, mul_assoc]
      exact (hDirect input h₀.1).trans (mul_le_mul_of_nonneg_left h₀.2 (zero_le_one.trans hL))
    · intro l hl
      have hStart := stationRawGraph_initial c B.spans.1 (by exact_mod_cast hN) hω
        h₀.1 h₀.2 h₄.1 h₄.2 l hl
      have hEnd := hGraph l hl input h₀.1 hStart.1
      have hEnergy : toEnergy c (A.direct input) =ᵐ[volume] toEnergy c u :=
        hEq.mono (fun _ hk => by simp only [toEnergy, weightedAmp, hk])
      have hWeighted := xWeight_congr (m := l) hEnergy
      refine ⟨(amplitude_congr hWeighted).mp hEnd.1, ?_⟩
      rw [xNorm, ← normCongr hWeighted]
      exact (hEnd.2.trans (mul_le_mul_of_nonneg_left hStart.2 (zero_le_one.trans hK))).trans_eq
        (by unfold M; ring)
  constructor
  · intro v
    have h := hIdeal v
    refine (stationRawGraph_perturb v hη hcount h.1 (fun j => ⟨?_, (herr j).2.1⟩)).trans ?_
    · exact amplitude_sub (herr j).1 (mapValid hA (hColumn j))
    · unfold m
      rw [add_mul, one_mul]
      exact add_le_add (h.2.1.trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.sqrt_nonneg _))) le_rfl
  · intro v q l hl
    let W : Amp →ₗ[ℝ] Amp := ((weightedLinear (fun k => bracket k^l)).comp
      (weightedLinear (fun k => Real.sqrt (c.hbar*‖k‖)))).restrictScalars ℝ
    have hW (u : Amp) : W u = xWeight l (toEnergy c u) := rfl
    have hIdealGraph := (hIdeal v).2.2 l hl
    have hSum (u : AxisIndex ι' → Amp) :
        (∑ j, v j • W (u j)) = xWeight l (toEnergy c (∑ j, v j • u j)) := by
      rw [← hW]
      simp only [map_sum, map_smul]
    have hValid : Amplitude (∑ j, v j • W (ideal j)) :=
      (hSum ideal).symm ▸ hIdealGraph.1
    have hError (j : AxisIndex ι') : Amplitude (W (g j) - W (ideal j)) ∧
        normAmp (W (g j) - W (ideal j)) ≤ η := by
      rw [← map_sub, hW]
      have h := lower_X hl (herr j).2.2.1
      exact ⟨h.1, h.2.trans (herr j).2.2.2⟩
    have hPerturb := stationRawGraph_perturb v hη hcount hValid hError
    have hScaled : 1 ≤ ω^l*Real.sqrt ω := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hω) (Real.one_le_sqrt.mpr hω)
    have hErrScale : Real.sqrt (∑ j, (v j)^2) ≤
        1*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2) := by
      simpa only [one_mul] using le_mul_of_one_le_left (Real.sqrt_nonneg _) hScaled
    have hLimit : M*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2) ≤
        max (L*G) M*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans hω) _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    rw [hSum, hSum] at hPerturb
    exact hPerturb.trans ((add_le_add (hIdealGraph.2.trans hLimit) hErrScale).trans_eq
      (by unfold m; ring))

end QG.Scalar.Measurements.Stations
