import QG.Scalar.Scattering.DatedPackets.DatedGapSpectator
import QG.Scalar.Scattering.DatedPackets.DatedGapSymmetry

/-! The coherent spectator factor in the literal projected shell. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition

open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

private theorem datedGap_activeCount {H : Hilbert} (S : Sectors H) {B : Set Space3}
    (hB : MeasurableSet B) (n : ℕ) {v : H.E} (hv : ∀ j, j ≠ n → S.wave j v =ᵐ[volume] 0) :
    ((relativeEntry_countBandNumber B hB).spectral S).P (Iio ((n : ℝ) + 1)) v = v := by
  let N := relativeEntry_countBandNumber B hB
  change (N.spectral S).P (Iio ((n : ℝ) + 1)) v = v
  apply S.ext
  intro j
  have hEvent := N.spectral_event S (Iio ((n : ℝ) + 1)) measurableSet_Iio j v
  by_cases hj : j = n
  · subst j
    filter_upwards [hEvent] with k hk
    have hCount : N.value n k ∈ Iio ((n : ℝ) + 1) := by
      change (∑ i : Fin n, if k i ∈ B then (1 : ℝ) else 0) < (n : ℝ) + 1
      calc
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split <;> norm_num
        _ < _ := by simp
    rw [hk, ite_eq_left hCount]
  · filter_upwards [hEvent, hv j hj] with k hk hz
    simp only [hk, hz, Pi.zero_apply, ite_self]

/-- On the upward block with any fixed spectator count, a plateau through
that count gives the sharp energy compression of the spatially projected
Cartesian contact. Both spectral averages are included in the shell. -/
theorem datedGap_projectedShell_contact {H : Hilbert} {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    (S : Sectors H) (m cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0) (hPlateau : ∀ a ≤ m, F a = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {D : ℝ} (hD : 0 ≤ D) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let Q := (S.fock c.hbar).energy.P (Iic D)
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint)
    let K (x y : H.E) := ∫ p, cartesianShellContact c R ρ ℓ s
      (S.wave (2+m) x) (S.wave (1+m) y) p ∂relativeEntry_wickShellMeasure m
    ∃ L : Op H,
      (∀ u v : H.E, ⟪u, L v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + star (K v u))) ∧
      ∀ {u v : H.E}, (∀ n, n ≠ 2+m → S.wave n u =ᵐ[volume] 0) →
        (∀ n, n ≠ 1+m → S.wave n v =ᵐ[volume] 0) →
        ⟪u, M v⟫_ℂ = ⟪Q u, wickVertexDyadic_physicalSymmetry S L (Q v)⟫_ℂ := by
  intro Q M K
  let e := c.hbar/(24*s*ℓ)
  have he : 0 < e := div_pos c.quantum (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (D/e) (m : ℝ))
  have hkm : m < k := by exact_mod_cast (le_max_right (D/e) (m : ℝ)).trans_lt hk
  have hk' : D < e*((k : ℝ)+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp ((le_max_left (D/e) (m : ℝ)).trans_lt (hk.trans_le (by linarith)))
  let G (a : ℕ) : ℝ := if a ≤ k then 1 else 0
  have hG (a : ℕ) : |G a| ≤ 1 := by unfold G; split <;> norm_num
  have hCapG (a : ℕ) (ha : k < a) : G a = 0 := ite_eq_right (not_le_of_gt ha)
  have hOne (a : ℕ) (ha : (a : ℝ) < (k : ℝ)) : G a = 1 :=
    ite_eq_left (Nat.cast_le.mp ha.le)
  have hEq (a : ℕ) (ha : (a : ℝ) < ((1+m : ℕ) : ℝ)) : F a = G a := by
    have ha' : a < 1+m := by exact_mod_cast ha
    exact (hPlateau a (by omega)).trans (ite_eq_left (by omega : a ≤ k)).symm
  obtain ⟨_, _, hRef⟩ := wickVertexDyadic_windowOperator C c R hρ hρ₀ hρ₁
  obtain ⟨V, _, hV, _⟩ := hRef hs hℓ I hI hCover S hD k G hG hCapG
    (div_le_div_of_nonneg_right hC₁ hs.le) (div_le_div_of_nonneg_right hC₂ (sq_nonneg s))
  obtain ⟨hDefect, _, _, _⟩ := wickVertexDyadic_projectedWindowDefect C c R ρ hs hℓ I hI S cap k
    F G hF hG hCap hCapG hEq D (C₁/s) (C₂/s^2) U V hU hV
  obtain ⟨L, hL, hBlock⟩ := wickVertexDyadic_projectedReferencePlane C c R hρ hρ₀ hρ₁
    hs hℓ I hI hCover S m k G hG hCapG (k : ℝ) hOne hC₁ hC₂ D hk' V hV
  have hK (x y : H.E) :
      (∫ p : RegularWickShellCoordinates m, wickVertexShellFramedKernel C c R ρ ℓ s I
        (S.wave (2+m) x) (S.wave (1+m) y) p ∂relativeEntry_wickShellMeasure m) = K x y :=
    integral_congr_ae (rareReturn_framedShell_cartesianContact C c R ρ hρ₀ hρ₁
      (by linarith : 0 < ℓ) hs I hCover (S.wave (2+m) x) (S.wave (1+m) y))
  refine ⟨L, fun u v => by simpa only [hK, starRingEnd_apply] using hL u v, ?_⟩
  intro u v hu hv
  let B := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  have hB : MeasurableSet B := measurableSet_Icc.preimage continuous_norm.measurable
  have hP := datedGap_activeCount S hB (1+m) hv
  let Vproj := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (V + V.adjoint)
  have hDefectV := DFunLike.congr_fun hDefect v
  change (M - Vproj) (((relativeEntry_countBandNumber B hB).spectral S).P
    (Iio (((1+m : ℕ) : ℝ) + 1)) v) = 0 at hDefectV
  rw [hP, sub_apply, sub_eq_zero] at hDefectV
  let Pu := countNumberSector S (2+m)
  have hu' : Pu u = u := rareReturn_ordered_physical_pure S (2+m) hu
  have hv' : countNumberSector S (1+m) v = v := rareReturn_ordered_physical_pure S (1+m) hv
  have hEval : Pu (Vproj v) = Pu (Q (wickVertexDyadic_physicalSymmetry S L (Q v))) := by
    simpa only [ContinuousLinearMap.comp_apply, hv'] using
      DFunLike.congr_fun (hBlock (2+m) (1+m) (Or.inl ⟨rfl, rfl⟩)) v
  have hMove (v : H.E) : ⟪u, Pu v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [← Pu.adjoint_inner_left, show Pu.adjoint = Pu from countNumberSector_adjoint S (2+m), hu']
  have hQ : Q.adjoint = Q := (S.fock c.hbar).energy.symm (Iic D) measurableSet_Iic
  calc
    ⟪u, M v⟫_ℂ = ⟪u, Pu (Vproj v)⟫_ℂ := by rw [hDefectV, hMove]
    _ = ⟪u, Pu (Q (wickVertexDyadic_physicalSymmetry S L (Q v)))⟫_ℂ := by rw [hEval]
    _ = _ := by rw [hMove, ← Q.adjoint_inner_left, hQ]

/-- The same literal shell operator has the coherent spectator factorization
on each adjacent pair of fixed-count powers inside its sharp energy cap. -/
theorem datedGap_plane {H : Hilbert} {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    (S : Sectors H) (m cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0) (hPlateau : ∀ a ≤ m, F a = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {D : ℝ} (hD : 0 ≤ D) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let Q := (S.fock c.hbar).energy.P (Iic D)
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint)
    ∀ {f g : Amp}, Amplitude f → Amplitude g →
      Q (datedGapPower S (2+m) f) = datedGapPower S (2+m) f →
      Q (datedGapPower S (1+m) g) = datedGapPower S (1+m) g →
      Q (datedGapPower S 2 f) = datedGapPower S 2 f →
      Q (datedGapPower S 1 g) = datedGapPower S 1 g →
      ⟪datedGapPower S (2+m) f, M (datedGapPower S (1+m) g)⟫_ℂ =
        ⟪datedGapPower S m f, datedGapPower S m g⟫_ℂ *
          ⟪datedGapPower S 2 f, M (datedGapPower S 1 g)⟫_ℂ := by
  intro Q M f g hf hg hQf hQg hQf₀ hQg₀
  obtain ⟨L, hL, hEval⟩ := datedGap_projectedShell_contact C c R hρ hρ₀ hρ₁
    hs hℓ I hI hCover S m cap F hF hCap hPlateau hC₁ hC₂ hD U hU
  obtain ⟨L₀, hL₀, hEval₀⟩ := datedGap_projectedShell_contact C c R hρ hρ₀ hρ₁
    hs hℓ I hI hCover S 0 cap F hF hCap (fun a ha => hPlateau a (ha.trans (Nat.zero_le m)))
    hC₁ hC₂ hD U hU
  let P := datedGapPower S
  let K (n : ℕ) (x y : H.E) := ∫ p, cartesianShellContact c R ρ ℓ s
    (S.wave (2+n) x) (S.wave (1+n) y) p ∂relativeEntry_wickShellMeasure n
  have hSame (n : ℕ) {a : Amp} (ha : Amplitude a) :
      S.wave n (P n a) =ᵐ[volume] exponentialSector a n :=
    (orderedCount_wave_same S n _).trans (S.exponential ha n)
  have hOther (n : ℕ) (a : Amp) (j : ℕ) (hj : j ≠ n) :
      S.wave j (P n a) =ᵐ[volume] 0 := orderedCount_wave_other S hj _
  have hLift : DatedGapLift S m L L₀ := by
    intro a b ha hb
    have hForward : K m (P (2+m) a) (P (1+m) b) =
        sectorInner (exponentialSector a m) (exponentialSector b m) * K 0 (P 2 a) (P 1 b) :=
      datedGap_spectator c R ρ ℓ s m ha hb _ _ _ _ (hSame (2+m) ha) (hSame (1+m) hb)
        (hSame 2 ha) (hSame 1 hb)
    have hReverse (n : ℕ) : K n (P (1+n) b) (P (2+n) a) = 0 :=
      datedGap_spectator_zero c R ρ ℓ s _ _ (Or.inl (hOther (1+n) b (2+n) (by omega)))
    change ⟪P (2+m) a, L (P (1+m) b)⟫_ℂ =
      ⟪P m a, P m b⟫_ℂ * ⟪P 2 a, L₀ (P 1 b)⟫_ℂ
    rw [hL, hL₀]
    change (Real.sqrt s : ℂ) * (K m (P (2+m) a) (P (1+m) b) +
      star (K m (P (1+m) b) (P (2+m) a))) =
        ⟪P m a, P m b⟫_ℂ * ((Real.sqrt s : ℂ) * (K 0 (P 2 a) (P 1 b) +
          star (K 0 (P 1 b) (P 2 a))))
    rw [hForward, hReverse m, hReverse 0, datedGapPower_inner S m ha hb]
    simp only [star_zero, add_zero]
    ring
  change ⟪P (2+m) f, M (P (1+m) g)⟫_ℂ =
    ⟪P m f, P m g⟫_ℂ * ⟪P 2 f, M (P 1 g)⟫_ℂ
  rw [hEval (hOther (2+m) f) (hOther (1+m) g), hEval₀ (hOther 2 f) (hOther 1 g),
    hQf, hQg, hQf₀, hQg₀]
  exact hLift.symmetry f g hf hg

end QG.Scalar.Scattering
