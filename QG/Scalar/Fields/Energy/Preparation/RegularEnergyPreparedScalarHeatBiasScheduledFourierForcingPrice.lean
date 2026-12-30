import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledFourierTracePrice

/-! Joint trace bounds for the physical scalar forcing of the radial constraint. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open QG.Canonical.BH.RegularFlow (coordinates)

open private positionWeightedMoments velocityWeightedMoments spatialWeight_memLp
  from QG.Scalar.Geometry.Dirichlet.Fourier

/-- The original velocity and the three spatial position derivatives
have one joint coefficient-by-radius jet price from the weighted Fourier
coordinates at order `n + 5`. The constant is chosen before the chart
and works at every real radius. -/
theorem regularHeatScheduled_fourierForcing_jet_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {I : Set X}, IsOpen I → ∀ {y : X → Amp},
      (∀ p ∈ I, SmoothEnergy (y p)) →
      ContDiffOn ℝ n (fun p => coordinates (n + 5) (y p)) I →
      ∀ {A B : ℝ}, 0 ≤ A → 1 ≤ B →
      (∀ m ≤ n, ∀ p ∈ I,
        ‖iteratedFDeriv ℝ m (fun q => coordinates (n + 5) (y q)) p‖ ≤ A * B ^ m) →
      let v := fun p : X × ℝ => velocity (y p.1) sc (radialPoint p.2)
      let g := fun i (p : X × ℝ) => partialD (position (y p.1) sc) i (radialPoint p.2)
      (ContDiffOn ℝ n v (I ×ˢ (univ : Set ℝ)) ∧
        ∀ m ≤ n, ∀ p : X × ℝ, p.1 ∈ I → ‖iteratedFDeriv ℝ m v p‖ ≤ C * A * B ^ m) ∧
      ∀ i : Axis, ContDiffOn ℝ n (g i) (I ×ˢ (univ : Set ℝ)) ∧
        ∀ m ≤ n, ∀ p : X × ℝ, p.1 ∈ I → ‖iteratedFDeriv ℝ m (g i) p‖ ≤ C * A * B ^ m := by
  classical
  let N := n + 5
  let w (i : Axis) := spatialWeight [i] (energyFourierWeight N positionFourierWeight)
  have hVel (j : ℕ) (hj : j ≤ n + 2) :
      MemLp (QG.Scalar.Geometry.moment j (energyFourierWeight N velocityFourierWeight)) 2 volume :=
    velocityWeightedMoments (show j + 2 ≤ n + 5 by omega)
  have hGrad (i : Axis) (j : ℕ) (hj : j ≤ n + 2) :
      MemLp (QG.Scalar.Geometry.moment j (w i)) 2 volume :=
    spatialWeight_memLp (fun l hl => positionWeightedMoments (show l + 2 ≤ n + 5 by
      simp only [List.length_singleton] at hl
      omega))
  obtain ⟨V, hV, hv⟩ := regularHeatScheduled_fourierTrace_jet_le n hVel (fourierSlot (-1) sc)
  choose G hG hg using fun i : Axis =>
    regularHeatScheduled_fourierTrace_jet_le n (hGrad i) (fourierSlot 1 sc)
  let C := max V (∑ i, G i)
  refine ⟨C, hV.trans (le_max_left _ _), ?_⟩
  intro X _ _ I hI y hy hyDiff A B hA hB hJet v g
  let O := I ×ˢ (univ : Set ℝ)
  have hO : IsOpen O := hI.prod isOpen_univ
  have hScale (m : ℕ) {K : ℝ} (hK : K ≤ C) : K * A * B ^ m ≤ C * A * B ^ m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hA)
      (pow_nonneg (zero_le_one.trans hB) _)
  have hTransfer {f actual : X × ℝ → ℝ} {K : ℝ} (hK : K ≤ C)
      (hEq : ∀ p ∈ O, f p = actual p) (hReg : ContDiffOn ℝ n f O)
      (hPrice : ∀ m ≤ n, ∀ p : X × ℝ, p.1 ∈ I → ‖iteratedFDeriv ℝ m f p‖ ≤ K * A * B ^ m) :
      ContDiffOn ℝ n actual O ∧
        ∀ m ≤ n, ∀ p : X × ℝ, p.1 ∈ I → ‖iteratedFDeriv ℝ m actual p‖ ≤ C * A * B ^ m := by
    refine ⟨hReg.congr fun p hp => (hEq p hp).symm, fun m hm p hp => ?_⟩
    have hEv : f =ᶠ[𝓝 p] actual := by
      filter_upwards [hO.mem_nhds ⟨hp, mem_univ p.2⟩] with q hq
      exact hEq q hq
    rw [← (hEv.iteratedFDeriv ℝ m).eq_of_nhds]
    exact (hPrice m hm p hp).trans (hScale m hK)
  obtain ⟨hvReg, hvPrice⟩ := hv hI hyDiff hA hB hJet
  refine ⟨hTransfer (le_max_left _ _) ?_ hvReg hvPrice, ?_⟩
  · intro p hp
    exact velocityEvaluation_eq (by omega : 2 ≤ n + 5) (hy p.1 hp.1 (n + 5)) sc (radialPoint p.2)
  · intro i
    obtain ⟨hgReg, hgPrice⟩ := hg i hI hyDiff hA hB hJet
    refine hTransfer ((Finset.single_le_sum (fun i _ => hG i) (Finset.mem_univ i)).trans
      (le_max_right _ _)) ?_ hgReg hgPrice
    intro p hp
    exact positionDerivativeEvaluation_eq (m := n + 5) (a := [i])
      (by simp) (hy p.1 hp.1) sc (radialPoint p.2)

/-- In the max product norm the radius and the physical Fourier traces
give the forcing tuple used in the radial constraint. On a radius
interval with `|r| ≤ M`, the tuple has one uniform derivative bound. -/
theorem regularHeatScheduled_fourierForcing_tuple_price (n : ℕ) {A M : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {I : Set X}, IsOpen I → ∀ {y : X → Amp},
      (∀ p ∈ I, SmoothEnergy (y p)) →
      ContDiffOn ℝ n (fun p => coordinates (n + 5) (y p)) I →
      ∀ {B : ℝ}, 1 ≤ B →
      (∀ m ≤ n, ∀ p ∈ I,
        ‖iteratedFDeriv ℝ m (fun q => coordinates (n + 5) (y q)) p‖ ≤ A * B ^ m) →
      let G := fun p : X × ℝ => (p.2, velocity (y p.1) sc (radialPoint p.2),
        fun i : Axis => partialD (position (y p.1) sc) i (radialPoint p.2))
      ContDiffOn ℝ n G (I ×ˢ (univ : Set ℝ)) ∧
      ∀ m ≤ n, ∀ p : X × ℝ, p.1 ∈ I → ‖p.2‖ ≤ M →
        ‖iteratedFDeriv ℝ m G p‖ ≤ C * B ^ m := by
  obtain ⟨D, _, hBound⟩ := regularHeatScheduled_fourierForcing_jet_le n
  let C := max (max M 1) (D * A)
  have hC₁ : 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0 ≤ C := zero_le_one.trans hC₁
  refine ⟨C, hC, ?_⟩
  intro X _ _ I hI y hy hY B hB hYJet G
  obtain ⟨⟨hv, hvJet⟩, hg⟩ := hBound hI hy hY hA hB hYJet
  let O := I ×ˢ (univ : Set ℝ)
  let v (p : X × ℝ) := velocity (y p.1) sc (radialPoint p.2)
  let g (p : X × ℝ) (i : Axis) := partialD (position (y p.1) sc) i (radialPoint p.2)
  have hgReg : ContDiffOn ℝ n g O := contDiffOn_pi.mpr fun i => (hg i).1
  have hO : IsOpen O := hI.prod isOpen_univ
  refine ⟨contDiffOn_snd.prodMk (hv.prodMk hgReg), ?_⟩
  intro m hm p hp hpR
  have hmN : (m : ℕ∞ω) ≤ n := by exact_mod_cast hm
  have hpO := hO.mem_nhds (show p ∈ O from ⟨hp, mem_univ _⟩)
  have hB₀ := zero_le_one.trans hB
  have hCB : 0 ≤ C * B ^ m := mul_nonneg hC (pow_nonneg hB₀ _)
  have hScale : D * A * B ^ m ≤ C * B ^ m :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hB₀ _)
  have hvPrice : ‖iteratedFDeriv ℝ m v p‖ ≤ C * B ^ m :=
    (hvJet m hm p hp).trans hScale
  have hGAt := hgReg.contDiffAt hpO
  have hgPrice : ‖iteratedFDeriv ℝ m g p‖ ≤ C * B ^ m := by
    refine ContinuousMultilinearMap.opNorm_le_bound hCB fun t => ?_
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    let P : (Axis → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hComponent :=
      congrArg (fun L : (X × ℝ) [×m]→L[ℝ] ℝ => L t) (P.iteratedFDeriv_comp_left hGAt hmN)
    change iteratedFDeriv ℝ m (fun q => g q i) p t = iteratedFDeriv ℝ m g p t i at hComponent
    rw [← hComponent]
    exact ((iteratedFDeriv ℝ m (fun q => g q i) p).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right (((hg i).2 m hm p hp).trans hScale) (by positivity))
  let R := ContinuousLinearMap.snd ℝ X ℝ
  have hRPrice : ‖iteratedFDeriv ℝ m R p‖ ≤ C * B ^ m := by
    obtain _ | _ | m := m
    · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
      change ‖p.2‖ ≤ C
      exact hpR.trans ((le_max_left _ _).trans (le_max_left _ _) : M ≤ C)
    · rw [norm_iteratedFDeriv_one, R.fderiv, pow_one]
      exact (ContinuousLinearMap.norm_snd_le _ _ _).trans (one_le_mul_of_one_le_of_one_le hC₁ hB)
    · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ R = fun _ => R from funext fun _ => R.fderiv,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _]
      simpa only [Pi.zero_apply, norm_zero] using hCB
  change ‖iteratedFDeriv ℝ m (fun q => (R q, v q, g q)) p‖ ≤ _
  rw [iteratedFDeriv_prodMk (R.contDiff.contDiffAt) ((hv.prodMk hgReg).contDiffAt hpO) hmN,
    ContinuousMultilinearMap.opNorm_prod,
    iteratedFDeriv_prodMk (hv.contDiffAt hpO) hGAt hmN, ContinuousMultilinearMap.opNorm_prod]
  exact max_le hRPrice (max_le hvPrice hgPrice)

end QG.Scalar.Fields
