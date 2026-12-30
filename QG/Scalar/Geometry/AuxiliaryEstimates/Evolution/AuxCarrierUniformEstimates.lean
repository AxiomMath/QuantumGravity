import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightChargedSecondSlab
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierDiagonalWaitComparison

/-! A common carrier price for every small positive tolerance exponent. -/

noncomputable section
open Filter Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- At scales at least one, increasing the exponent enlarges the set of restart inputs. -/
theorem restartInput_mono_exponent {S ξ η : ℝ} {v : CarrierData} (hS : 1 ≤ S)
    (hξη : ξ ≤ η) (hv : RestartInput S ξ v) : RestartInput S η v := by
  obtain ⟨⟨hq,hp,hConst,hPrice⟩,hDecay⟩ := hv
  exact ⟨⟨hq,hp,hConst,fun i => (hPrice i).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS hξη) (sq_nonneg _)))⟩,hDecay⟩

private theorem globalSlab_mono_margin {c : Constants} {F : Development} {I : Set ℝ}
    {S B ε ε' : ℝ} (hε : ε ≤ ε') (h : Lab.GlobalSlab c F I S B ε) :
    Lab.GlobalSlab c F I S B ε' := by
  intro p hp
  obtain ⟨hEq,hGauge,hPos,hDet,hN,hShift,hRows,hCone⟩ := h p hp
  exact ⟨hEq,hGauge,hPos,hDet,hN.trans hε,fun i => (hShift i).trans hε,
    fun i j => ⟨(hRows i j).1.trans hε,(hRows i j).2⟩,
    fun v => ⟨fun hv => (hCone v).1 (hv.trans (sub_le_sub_left hε 1)),
      fun hv => ((hCone v).2 hv).trans (add_le_add_right hε 1)⟩⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 7000 in
/-- The common constant is fixed by a reference comparison at exponent one
half. The stricter comparison is used on the same stationary entrance and
changed offer for the pointwise weak margins and the cubic energy increment. -/
theorem exists_uniform_carrierEstimates (c : Constants) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > B, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
        ∀ d : CarrierData, CarrierInput S Q B d → ∃ Z : ℝ → Development,
          ∀ t ∈ Icc (-2 : ℝ) 5, ∀ v, RestartInput S (min (δ/8) (1/8000)) v →
            ∃ Z' : ℝ → Development, QG.Canonical.CarrierEstimates c S Q C δ t d v Z Z' := by
  let β : ℝ := 1/8000
  have hβ : 0 < β := by norm_num [β]
  obtain ⟨A,K₀,L,J,_,_,_,_,_,hJ,hReference⟩ :=
    eventually_exists_carrierFirstFlight_chargedSecondSlab_selected c
      (η := β) (δ := 1/2) (α := β) (ξ := β) (κ := 4*β) (ε := 1)
      hB hβ (by norm_num [β]) (by norm_num) hβ (by norm_num [β]) le_rfl
      (by linarith) (by norm_num [β]) (by norm_num [β]) zero_lt_one
  let K₁ := max L 1
  let C := max (max (B+1) A) (max (K₀+K₁) K₁)
  have hK₁ : 1 ≤ K₁ := le_max_right _ _
  have hLC : L ≤ K₁ := le_max_left _ _
  have hBC : B < C := (lt_add_of_pos_right B zero_lt_one).trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
  have hAuxEq := eventually_carrierReopening_graph_eq_of_offer_germs c hJ
    (ξ := β) (α := β) (κ := 4*β) le_rfl hβ.le (by linarith) (by norm_num [β])
  refine ⟨C,hBC,fun δ hδ hδOne => ?_⟩
  let α := min (δ/8) β
  let δₛ := 3*δ/4
  have hα : 0 < α := lt_min (by positivity) hβ
  have hαβ : α ≤ β := min_le_right _ _
  have hαδ : α ≤ δ/8 := min_le_left _ _
  have hδα : 4*α ≤ δₛ := by dsimp [δₛ]; linarith
  have hδGap : 0 < δ - δₛ := by dsimp [δₛ]; linarith
  obtain ⟨_,_,K₁ₛ,Jₛ,_,_,_,_,_,hJₛ,hStrict⟩ :=
    eventually_exists_carrierFirstFlight_chargedSecondSlab_selected c
      (η := α) (δ := δₛ) (α := α) (ξ := α) (κ := 4*α) (ε := 1)
      hB hα (by dsimp [δₛ]; linarith) (by dsimp [δₛ]; linarith) hα
      (by dsimp [β] at hαβ; linarith) le_rfl (by linarith)
      (by dsimp [β] at hαβ; linarith) hδα zero_lt_one
  have hSmallMetric : ∀ᶠ S : ℝ in atTop, S^(-1+δ) < 1 := by
    have h := tendsto_rpow_neg_atTop (sub_pos.mpr hδOne)
    simpa only [show -(1-δ) = -1+δ by ring] using h.eventually_lt_const zero_lt_one
  have hAbsorb : ∀ᶠ S : ℝ in atTop, K₁ₛ ≤ S^(δ-δₛ) :=
    (tendsto_rpow_atTop hδGap).eventually (eventually_ge_atTop K₁ₛ)
  filter_upwards [hReference,hStrict,hAuxEq,hSmallMetric,hAbsorb,eventually_ge_atTop (1 : ℝ)]
    with S hReference hStrict hAuxEq hSmallMetric hAbsorb hS
  intro Q hSQ hQ d hd
  obtain ⟨_,_,hReference⟩ := hReference Q hSQ hQ
  obtain ⟨_,_,hStrict⟩ := hStrict Q hSQ hQ
  obtain ⟨a,Z,hSolve,hPrice,_,_,hFirst,⟨E,G,rfl,hKey,hG⟩,hOffer⟩ := hReference d hd
  obtain ⟨aₛ,Zₛ,_,_,_,_,hFirstₛ,⟨Eₛ,Gₛ,rfl,hKeyₛ,hGₛ⟩,hOfferₛ⟩ := hStrict d hd
  have hOld := carrierCanonical_wait_germs_of_same_selection
    (carrierStationaryWindow c B hB) hKey hKeyₛ hG hGₛ
  have hTol : S^(-1+δₛ) ≤ S^(-1+δ) :=
    Real.rpow_le_rpow_of_exponent_le hS (by linarith)
  refine ⟨fun θ => carrierCanonicalDevelopment (G θ),fun t ht v hv => ?_⟩
  have hvβ := restartInput_mono_exponent hS hαβ hv
  obtain ⟨R,F₀,F,hF,_,_,hSecond,_⟩ := hOffer t ht v hvβ
  obtain ⟨Rₛ,F₀ₛ,Fₛ,hFₛ,_,_,hSecondₛ,_⟩ := hOfferₛ t ht v hv
  have hGraph := hAuxEq (mul_le_mul_of_nonneg_left hαβ (by norm_num)) hJₛ hvβ
    (fun θ x => hOld θ (t,x) ht) R Rₛ
  have hAuxiliary : R.auxiliary = Rₛ.auxiliary :=
    congrArg (fun z : AuxiliaryModeGraph Q => reconstructedAux Q (fun j => graphDensity 20 (z j))) hGraph
  have hNew := carrierReopened_wait_germs_of_same_graph F₀ F₀ₛ
    (fun θ x => hOld θ (t,x) ht) hGraph ht hF hFₛ
  have hPriceₛ : auxPrice Q 20 R.auxiliary (weakScale S^3*S^(4*α)) :=
    hAuxiliary.symm ▸ Rₛ.auxiliary_price
  have hFactor : K₁ₛ*S^δₛ ≤ K₁*S^δ := by
    calc
      K₁ₛ*S^δₛ ≤ S^(δ-δₛ)*S^δₛ :=
        mul_le_mul_of_nonneg_right hAbsorb (by positivity)
      _ = S^δ := by
        rw [← Real.rpow_add (by linarith : 0 < S), sub_add_cancel]
      _ ≤ K₁*S^δ := le_mul_of_one_le_left (by positivity) hK₁
  refine ⟨fun θ => carrierReopenedAtDate t (F θ),carrierEstimates_of_conserved_flights (C := C) hS hBC.le
    ((le_max_right _ _).trans (le_max_left _ _)) (by linarith)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    (by linarith : α ≤ δ) (by linarith : 4*α ≤ δ) hd hv hSolve hPrice hPriceₛ hSmallMetric
    fun θ => ?_⟩
  obtain ⟨hBefore,p,hP,hFlight⟩ := hFirst θ
  obtain ⟨hBeforeₛ,pₛ,hPₛ,hFlightₛ⟩ := hFirstₛ θ
  obtain ⟨hReopened,hAfter,hCharge⟩ := hSecond θ
  obtain ⟨_,hAfterₛ,hChargeₛ⟩ := hSecondₛ θ
  obtain ⟨q,hq,hQ,_,_,hEnd⟩ := hCharge p hFlight hP
  obtain ⟨qₛ,hqₛ,_,hIncrement,_,_⟩ := hChargeₛ pₛ hFlightₛ hPₛ
  have hp : p = pₛ := (endCharge_of_development_germs (fun x => hOld θ (t,x) ht)
    (hFlight.conserved t ht)).unique (hFlightₛ.conserved t ht)
  have hqEq : q = qₛ := (endCharge_of_development_germs
    (fun x => hNew θ (t,x) ⟨le_rfl,ht.2⟩) hq).unique hqₛ
  refine ⟨globalSlab_mono_margin hTol
      (globalSlab_margin_of_metric_eq hBefore hBeforeₛ fun p hp => (hOld θ p hp).1.eq_of_nhds),
    hReopened,globalSlab_mono_margin hTol
      (globalSlab_margin_of_metric_eq hAfter hAfterₛ fun p hp => (hNew θ p hp).1.eq_of_nhds),
    p,q,hFlight,hEnd,hP,
    hQ.trans (mul_le_mul_of_nonneg_right (add_le_add_right hLC K₀) (sq_nonneg _)),?_⟩
  rw [hp,hqEq]
  calc
    |qₛ.1-pₛ.1| ≤ K₁ₛ*weakScale S^3*S^δₛ := hIncrement
    _ = (K₁ₛ*S^δₛ)*weakScale S^3 := by ring
    _ ≤ (K₁*S^δ)*weakScale S^3 :=
      mul_le_mul_of_nonneg_right hFactor (pow_nonneg (weakScale_nonneg hS) _)
    _ = K₁*weakScale S^3*S^δ := by ring

end QG.Scalar.Geometry.AuxiliaryPrice
