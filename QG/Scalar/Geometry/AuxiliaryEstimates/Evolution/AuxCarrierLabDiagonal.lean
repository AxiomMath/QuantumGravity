import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformEstimates
import QG.Scalar.Laboratory.Controls.LabDiagonal
import QG.Scalar.Laboratory.Controls.ScoreScale

/-! The physical carrier price on the laboratory tolerance diagonal. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Lab QG.Canonical
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The physical part of the laboratory comparison on all admissible
profiles and offer dates. The price is chosen before the given restart
tolerance sequence, and the output tolerance tends to zero from above. -/
theorem exists_carrierEstimates_on_lab_diagonal (c : Constants) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B > A, ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop, η j ≤ ε j ∧
          let S := physicalS j
          let Q := S * carrier j
          ∀ u : CarrierData, CarrierInput S Q A u → ∃ Z : ℝ → Development,
            ∀ t ∈ Icc (-2 : ℝ) 5, ∀ v : CarrierData, RestartInput S (η j) v →
              ∃ Z' : ℝ → Development, QG.Canonical.CarrierEstimates c S Q B (ε j) t u v Z Z' := by
  obtain ⟨B,hB,hUniform⟩ := exists_uniform_carrierEstimates c hA
  refine ⟨B,hB,fun η hη => ?_⟩
  have hη₀ : Tendsto η atTop (𝓝 0) := hη.mono_right nhdsWithin_le_nhds
  let δ (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹ / 2
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ₁ (k : ℕ) : δ k < 1 := by
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have h := (inv_le_one₀ (by positivity)).mpr hk
    dsimp [δ]
    linarith
  have hS : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  let ready (j k : ℕ) : Prop :=
    min (δ k / 8) (1/8000) ≥ η j ∧
    let S := physicalS j
    let Q := S * carrier j
    ∀ u : CarrierData, CarrierInput S Q A u → ∃ Z : ℝ → Development,
      ∀ t ∈ Icc (-2 : ℝ) 5, ∀ v : CarrierData, RestartInput S (η j) v →
        ∃ Z' : ℝ → Development, QG.Canonical.CarrierEstimates c S Q B (δ k) t u v Z Z'
  have hReady (k : ℕ) : ∀ᶠ j in atTop, ready j k := by
    have hPrice := hS.eventually (hUniform (δ k) (hδ k) (hδ₁ k))
    have hηSmall := hη₀.eventually_le_const
      (lt_min (div_pos (hδ k) (by norm_num : (0 : ℝ) < 8)) (by norm_num : 0 < (1/8000 : ℝ)))
    filter_upwards [hPrice,QG.Scalar.Laboratory.eventually_carrierSlope,hηSmall,
      hS.eventually (eventually_ge_atTop (1 : ℝ))] with j hPrice hQ hηSmall hj
    refine ⟨hηSmall,fun u hu => ?_⟩
    obtain ⟨Z,hZ⟩ := hPrice _ hQ.1 hQ.2 u hu
    exact ⟨Z,fun t ht v hv => hZ t ht v (restartInput_mono_exponent hj hηSmall hv)⟩
  obtain ⟨k,_,_,hq,_,_,hk⟩ := QG.Scalar.Laboratory.exists_labDiagonal ready hReady
  refine ⟨fun j => δ (k j),?_,hk.mono fun j hj => ?_⟩
  · apply tendsto_nhdsWithin_iff.mpr
    have hInv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop.comp hq)
    exact ⟨by simpa only [δ,zero_div,Function.comp_apply] using hInv.div_const 2,.of_forall fun j => hδ (k j)⟩
  · refine ⟨hj.1.trans ((min_le_left _ _).trans ?_),hj.2⟩
    linarith [hδ (k j)]

end QG.Scalar.Geometry.AuxiliaryPrice
