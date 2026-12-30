import QG.Scalar.Laboratory.Controls.PhysicalApertureFirstWait

/-! Score and Einstein first wait on the eventually installed apertures. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Lab QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry QG.Scalar.Geometry.AuxiliaryPrice

/-- Keep the entire reachability property of the chosen aperture on the
same tail as the carrier score, restart score and their simultaneous read
bounds. Finite indices require no fictitious apertures. -/
theorem eventually_installedApertureInputs {c : Constants} {x : Realized c} {w : Field x}
    {d n q steps : ℕ → ℕ} {ξ : ℕ → ℝ} (P : ∀ j, Aperture w j (d j) → Prop)
    (hmesh : ∀ᶠ j in atTop, ∃ A : Aperture w j (d j),
      pricedMesh A (n j) (q j) (steps j) (ξ j) ∧ P j A)
    (hq : Tendsto q atTop atTop) {price : ℝ} (hprice : 0 < price) :
    ∀ᶠ j : ℕ in atTop, ∃ A : Aperture w j (d j),
      pricedMesh A (n j) (q j) (steps j) (ξ j) ∧ P j A ∧ readBounds A price ∧
      ∀ z : Readings (d j), radiusSq z ≤ A.R ^ 2 →
        (∃ u, liftScores A z false u ∧ CarrierInput (physicalS j) (physicalS j * carrier j) price u) ∧
        ∀ y : Readings (d j), radiusSq y ≤ A.R ^ 2 →
          ∀ ε ≥ (0 : ℝ), ∃ v, liftScores A (y-z) true v ∧ RestartInput (physicalS j) ε v := by
  classical
  obtain ⟨j₀, hZ⟩ := eventually_atTop.mp hmesh
  let A (j : ℕ) (h : j₀ ≤ j) : Aperture w j (d j) := (hZ j h).choose
  let N (j : ℕ) := if h : j₀ ≤ j then 1 + (A j h).R + (d j : ℝ) else 1
  have hN : ∀ᶠ j in atTop, 1 ≤ N j ∧ N j ^ q j ≤ (j : ℝ) := by
    filter_upwards [eventually_ge_atTop j₀] with j hj
    rw [show N j = 1 + (A j hj).R + (d j : ℝ) by simp [N, hj]]
    have hA := (hZ j hj).choose_spec.1
    have hR := (A j hj).finite.1
    have hsteps : (1 : ℝ) ≤ steps j := by
      cases he : steps j with
      | zero => simpa [he] using hA.2.1
      | succ k => exact_mod_cast Nat.succ_pos k
    have hD : (0 : ℝ) ≤ d j := Nat.cast_nonneg _
    have hpos : 1 ≤ 1 + (A j hj).R + (d j : ℝ) := by linarith
    have hle : 1 + (A j hj).R + (d j : ℝ) ≤ (A j hj).R + (d j : ℝ) + steps j := by
      linarith
    exact ⟨hpos, (pow_le_pow_left₀ (zero_le_one.trans hpos) hle _).trans hA.2.2⟩
  obtain ⟨C, hC, hpoly⟩ := apertureCarrier_prices_poly c 45
  obtain ⟨D, hD, hrest⟩ := apertureRestart_price_poly c 25
  have hhigh := eventually_score_price_scales (45+6) hN hq hC.le hprice
  have hlow := eventually_score_price_scales (25+6) hN hq hD.le zero_lt_one
  filter_upwards [hhigh, hlow, eventually_ge_atTop j₀, eventually_carrierSlope,
    eventually_ge_atTop (1 : ℕ)] with j hhigh hlow hj hQ hj₁
  simp only [N, dite_eq_left hj] at hhigh hlow
  let Z := A j hj
  have hInput (z : Readings (d j)) (hz : radiusSq z ≤ Z.R ^ 2) :
      (∃ u, liftScores Z z false u ∧ CarrierInput (physicalS j) (physicalS j * carrier j) price u) ∧
      ∀ y : Readings (d j), radiusSq y ≤ Z.R ^ 2 →
        ∀ ε ≥ (0 : ℝ), ∃ v, liftScores Z (y-z) true v ∧ RestartInput (physicalS j) ε v := by
    obtain ⟨U⟩ := exists_apertureScoreQuadratures Z z false
    have hprice' (a : Component) :
        aNorm 45 (U.data.q a) + aNorm 45 (U.data.p a) (physicalS j * carrier j) true +
          aNorm 45 (U.data.p a) 0 false true ≤ ENNReal.ofReal (price * weakScale (physicalS j)^2) ∧
        aNorm 45 (U.data.p a) + ∑ m, aNorm 45 (modulationD (physicalS j * carrier j) (U.data.q a) m) ≤
          ENNReal.ofReal (price * weakScale (physicalS j)) := by
      obtain ⟨hsmall, hlarge⟩ := hpoly U hj₁ hz a
      exact ⟨hsmall.trans (ENNReal.ofReal_le_ofReal hhigh.1),
        hlarge.trans (ENNReal.ofReal_le_ofReal hhigh.2.1)⟩
    refine ⟨⟨U.data, U.physical.1, scoreData_carrierInput _ _ _ hQ.1 hQ.2 hprice'⟩, ?_⟩
    intro y hy ε hε
    obtain ⟨V,hV⟩ := exists_muted_apertureScoreQuadratures Z (y-z)
    have hread := apertureReading_sub_norm_le (zero_le_one.trans Z.finite.1) hy hz
    have hprice (a : Component) := (hrest V hV hread a).trans (ENNReal.ofReal_le_ofReal (hlow.2.2 ε hε))
    exact ⟨V.data, V.physical.1, scoreData_restartInput _ _ hprice⟩
  refine ⟨Z, (hZ j hj).choose_spec.1, (hZ j hj).choose_spec.2, ?_, hInput⟩
  intro z hz
  obtain ⟨⟨u, hu, hcu⟩, hrestart⟩ := hInput z hz
  refine ⟨⟨u, hu, hcu.1⟩, fun y hy => ?_⟩
  obtain ⟨v, hv, hrv⟩ := hrestart y hy _ (Real.rpow_nonneg (Nat.cast_nonneg j) _)
  exact ⟨v, hv, hrv.1⟩

/-- The first signed Einstein wait is chosen on the installed aperture
tail before the later bounded restart reading, on the same aperture. -/
theorem eventually_installedApertureFirstWait {c : Constants} {x : Realized c} {w : Field x}
    {d n q steps : ℕ → ℕ} {ξ : ℕ → ℝ} (P : ∀ j, Aperture w j (d j) → Prop)
    (hmesh : ∀ᶠ j in atTop, ∃ A : Aperture w j (d j),
      pricedMesh A (n j) (q j) (steps j) (ξ j) ∧ P j A)
    (hq : Tendsto q atTop atTop) {price η δ : ℝ} (hprice : 0 < price)
    (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ B ≥ 0, ∃ K ≥ 0, ∀ᶠ j : ℕ in atTop,
      let S := physicalS j
      let Q := S * carrier j
      ∃ A : Aperture w j (d j),
        pricedMesh A (n j) (q j) (steps j) (ξ j) ∧ P j A ∧ readBounds A price ∧
        ∀ z : Readings (d j), radiusSq z ≤ A.R ^ 2 →
          ∃ u, liftScores A z false u ∧ CarrierInput S Q price u ∧
            ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q u a) (Z : ℝ → Development),
              QG.Canonical.solvesCarrier c Q u a Z ∧ auxPrice Q 12 a (B * weakScale S ^ 2) ∧
              CarrierEntranceGraph Q S B a ∧ S ^ (-1 + δ) < 1 ∧
              (∃ D ≥ (0 : ℝ), ∀ θ : ℝ, ∀ p : Four, p.1 ∈ Icc (-2) 5 →
                ∀ (i : ReducedComponent) (L : List Index), L ≠ [] → L.length ≤ 2 →
                  ‖exteriorD4Word L (carrierField (Z θ) i) p‖ ≤ D) ∧
              (∀ θ, QG.Canonical.Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B (S ^ (-1 + δ)) ∧
                developsFrom (Z θ) (-1) c (E.amplitude θ) (a θ) ∧
                (∀ y, CarrierCauchyJetEq (Z θ) (E.development θ) (-1,y) (-1,y)) ∧
                ∃ p : Four, QG.Canonical.Lab.EndCharge c (Z θ) (-1) p ∧
                  ‖p‖ ≤ K * weakScale S ^ 2) ∧
              ∀ y : Readings (d j), radiusSq y ≤ A.R ^ 2 →
                ∀ ε ≥ (0 : ℝ), ∃ v, liftScores A (y - z) true v ∧ RestartInput S ε v := by
  obtain ⟨B, hB, K, hK, hWait⟩ :=
    eventually_exists_carrierFirstWait_withCharge_andJetCap c hprice.le hη hηδ hδ
  have hScale : Tendsto physicalS atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨B, hB, K, hK, ?_⟩
  filter_upwards [hScale.eventually hWait, eventually_carrierSlope,
    eventually_installedApertureInputs P hmesh hq hprice] with j hWait hCarrier hSupply
  intro S Q
  obtain ⟨A,hm,hP,hr,hs⟩ := hSupply
  refine ⟨A,hm,hP,hr,fun z hz => ?_⟩
  obtain ⟨⟨u,hu,hInput⟩,hRestart⟩ := hs z hz
  obtain ⟨a,E,Z,hSolve,hAux,hGraph,hSmall,hJet,hSlab⟩ := hWait Q hCarrier.1 hCarrier.2 u hInput
  exact ⟨u,hu,hInput,a,E,Z,hSolve,hAux,hGraph,hSmall,hJet,hSlab,hRestart⟩

end QG.Scalar.Laboratory
