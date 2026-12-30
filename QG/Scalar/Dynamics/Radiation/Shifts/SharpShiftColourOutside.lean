import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourOutsideTail

/-! Simultaneous active interval and exterior ceiling for a signed colour. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private boundedAdd from QG.Spectral.Continuous
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private colour_window_inter from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColour
open private impulseActiveObservable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

variable {H : Hilbert} {c : Constants}

private theorem colour_joint_window (E O : Spectrum H) {l u b : ℝ} (hlu : l ≤ u)
    (hComm : ∀ z : H.E, E.P (Icc l u) (O.P (Iic b) z) = O.P (Iic b) (E.P (Icc l u) z))
    (z : H.E) :
    let y := E.P (Icc l u) (O.P (Iic b) z)
    E.P (Icc l u) y = y ∧ O.P (Iic b) y = y ∧
      ‖z-y‖ ≤ ‖E.P (Iio l) z‖ + ‖E.P (Ioi u) z‖ + ‖O.P (Ioi b) z‖ := by
  intro y
  let P := E.P (Icc l u)
  let Q := O.P (Iic b)
  have hP (v : H.E) : P (P v) = P v :=
    colour_window_inter E measurableSet_Icc measurableSet_Icc Subset.rfl v
  have hQ (v : H.E) : Q (Q v) = Q v :=
    colour_window_inter O measurableSet_Iic measurableSet_Iic Subset.rfl v
  have hActiveSymbol : ind (Iio l) + ind (Ioi u) = ind (Icc l u)ᶜ := by
    funext e
    by_cases he₁ : e < l
    · have he₂ : ¬u < e := not_lt_of_ge (he₁.le.trans hlu)
      simp [ind, he₁, he₂, not_le_of_gt he₁]
    · by_cases he₂ : u < e
      · simp [ind, he₁, he₂, not_le_of_gt he₂]
      · simp [ind, he₁, he₂, le_of_not_gt he₁, le_of_not_gt he₂]
  have hActiveTail : z - P z = E.P (Iio l) z + E.P (Ioi u) z := by
    have he := outer_projection_compl E (measurableSet_Icc (a := l) (b := u)) z
    have hSum : E.P (Iio l) z + E.P (Ioi u) z = E.P (Icc l u)ᶜ z := by
      rw [← boundedInd E measurableSet_Iio, ← boundedInd E measurableSet_Ioi,
        ← boundedAdd E (indBB measurableSet_Iio) (indBB measurableSet_Ioi), hActiveSymbol,
        boundedInd E measurableSet_Icc.compl]
    rw [hSum]
    exact sub_eq_of_eq_add (he.symm.trans (add_comm _ _))
  have hOutsideTail : z - Q z = O.P (Ioi b) z := by
    have he := outer_projection_compl O (measurableSet_Iic (a := b)) z
    rw [compl_Iic] at he
    exact sub_eq_of_eq_add (he.symm.trans (add_comm _ _))
  have hEquation : z-y = (z-P z) + P (z-Q z) := by
    change z-P (Q z) = _
    rw [map_sub]
    abel
  refine ⟨hP _, ?_, ?_⟩
  · change Q (P (Q z)) = P (Q z)
    exact (hComm (Q z)).symm.trans (congrArg P (hQ z))
  · rw [hEquation, hActiveTail, hOutsideTail]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
    exact (fromSpectral E).toEvents.contract measurableSet_Icc _

/-- Keep one literal pair of colour groups. On the same incident
column, discard the two active-energy tails and the exterior upper tail
by a single commuting spectral cutoff. -/
theorem sharp_signed_inner_colour_joint_shell {n : ℕ} (C : WickVertexCubeFamily n)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows n c) (hd : 25 ≤ w.d)
    (hcap : ∀ j, w.cap j ≤ 2*⌊((2 : ℝ)^(w.d+j))^2*(w.J j)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (Z : Unitary H H) (hZ : w.Rotation C R ρ S Z) {A : ℝ} :
    ∃ V : Fin 2 → ℝ → Unitary H H, Z = (V 0 1).trans (V 1 1) ∧
      (∀ i, (V i 1).symm = V i (-1)) ∧
      ∃ B ≥ (1 : ℝ), ∀ {α β : ℝ}, 0 < α → α < β →
        ∀ N : ℕ, ∃ K > (0 : ℝ), ∀ᶠ d : ℝ in atTop,
          ∀ (i : Fin 2) (t : ℝ), t = 1 ∨ t = -1 →
          ∀ (Bₐ : Set ℝ) (hBₐ : MeasurableSet Bₐ),
            (∀ j : ℕ, Nat.sqrt (w.d+j) % 2 = i.val →
              wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)) ⊆
                {k | ‖k‖ ∈ Bₐ} ∨
              Disjoint (wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)))
                {k | ‖k‖ ∈ Bₐ}) →
            ∀ {l u : ℝ}, d^(9/10 : ℝ) ≤ l → l ≤ u → ∀ v : H.E,
              (∀ m, ∀ᵐ k ∂volume, (∃ j : Fin m, ‖k j‖ ∈ Bₐ ∧ A*d^(-14/100 : ℝ) < ‖k j‖) →
                S.wave m v k = 0) →
              let E := impulseActiveEnergy S c.hbar (hBₐ.preimage continuous_norm.measurable)
              let O := impulseActiveEnergy S c.hbar (hBₐ.compl.preimage continuous_norm.measurable)
              E.P (Icc l u) v = v → O.P (Iic (d^α)) v = v →
              let z := V i t v
              let y := E.P (Icc (l/B) (B*u)) (O.P (Iic (d^β)) z)
              ‖E.P (Iio (l/B)) z‖ ≤ K/d^N * ‖v‖ ∧
              ‖E.P (Ioi (B*u)) z‖ ≤ K/d^N * ‖v‖ ∧
              ‖O.P (Ioi (d^β)) z‖ ≤ K/d^N * ‖v‖ ∧
              E.P (Icc (l/B) (B*u)) y = y ∧ O.P (Iic (d^β)) y = y ∧
              ‖z-y‖ ≤ K/d^N * ‖v‖ := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  obtain ⟨hInv,B,hB,hActive⟩ := sharp_signed_inner_colour_active_shell_of_limits
    C R hρ hρ₀ hρ₁ w hd hcap S (A := A) U W V hU hW hV
  obtain ⟨θ,hθ,q,hq,hOutside⟩ := sharp_colour_whole_band_exp
    C R hρ hρ₀ hρ₁ w hd hcap S U W V hU hW hV
  refine ⟨V,rfl,hInv,B,hB,?_⟩
  intro α β hα hαβ N
  obtain ⟨K,hK,hN⟩ := hActive N
  refine ⟨2*K+1, by positivity, ?_⟩
  have hβ := hα.trans hαβ
  filter_upwards [eventually_gt_atTop (0 : ℝ), hN, colour_exp_ratio_rapid hθ hq hαβ hβ N]
    with d hd₀ hdAct hdOut
  intro i t ht Bₐ hBₐ hBand l u hl hlu v hvLeg E O hvE hvO z y
  have hComp (j : ℕ) (hj : Nat.sqrt (w.d+j) % 2 = i.val) :
      wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)) ⊆
        {k | ‖k‖ ∈ Bₐᶜ} ∨
      Disjoint (wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)))
        {k | ‖k‖ ∈ Bₐᶜ} := by
    rcases hBand j hj with hIn | hOff
    · exact Or.inr (disjoint_left.mpr fun _ hp hOut => hOut (hIn hp))
    · exact Or.inl fun _ hp hIn => disjoint_left.mp hOff hp hIn
  have ht₁ : |t| ≤ 1 := by rcases ht with rfl | rfl <;> norm_num
  have hTails := hdAct i t ht Bₐ hBₐ hBand hl hlu v hvLeg hvE
  have hOut : ‖O.P (Ioi (d^β)) z‖ ≤ 1/d^N * ‖v‖ :=
    (hOutside i t ht₁ Bₐᶜ hBₐ.compl hComp _ _ (Real.rpow_nonneg hd₀.le _) v hvO).trans
      (mul_le_mul_of_nonneg_right hdOut (norm_nonneg _))
  have hComm (v' : H.E) :
      E.P (Icc (l/B) (B*u)) (O.P (Iic (d^β)) v') =
        O.P (Iic (d^β)) (E.P (Icc (l/B) (B*u)) v') :=
    DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S
      (impulseActiveObservable c.hbar (hBₐ.preimage continuous_norm.measurable))
      (impulseActiveObservable c.hbar (hBₐ.compl.preimage continuous_norm.measurable))
      measurableSet_Icc measurableSet_Iic) v'
  have hl₀ : 0 ≤ l := (Real.rpow_nonneg hd₀.le _).trans hl
  have hlu' : l/B ≤ B*u := ((div_le_self hl₀ hB).trans hlu).trans
    (le_mul_of_one_le_left (hl₀.trans hlu) hB)
  obtain ⟨hyE,hyO,hy⟩ := colour_joint_window E O hlu' hComm z
  have hs₁ : K/d^N * ‖v‖ ≤ (2*K+1)/d^N * ‖v‖ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg _)
  have hs₂ : 1/d^N * ‖v‖ ≤ (2*K+1)/d^N * ‖v‖ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg _)
  refine ⟨hTails.1.trans hs₁, hTails.2.trans hs₁, hOut.trans hs₂, hyE, hyO, hy.trans ?_⟩
  calc
    _ ≤ K/d^N * ‖v‖ + K/d^N * ‖v‖ + 1/d^N * ‖v‖ :=
      add_le_add (add_le_add hTails.1 hTails.2) hOut
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
