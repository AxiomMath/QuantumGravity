import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionPaidQuartet
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWick

/-! The original translated Wick construction with quantitative prices
on the summands chosen in its finite expansion. -/
noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096

variable {Y E H S : Type} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [CompleteSpace S]
variable {ι : Type*} [Fintype ι]

/-- The translated fit in the amplitude chart and its actual Hessian
contracted along the energy chart. The two charts are required to agree
only at the background points under consideration. The deterministic
derivatives use the energy profile even where the amplitude chart is
unavailable. The white sum remains over the whole Hilbert basis. -/
theorem physicalTrace_paid_quartet_contracted (basis : OrthonormalBasis ι ℝ S)
    (β : S → ℝ) (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ s, ‖iteratedFDeriv ℝ m β s‖ ≤ B m)
    (Q : Y → E →L[ℝ] S) (hQMeas : AEStronglyMeasurable Q μ)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K)
    (QH : Y → H →L[ℝ] S) (hQHMeas : AEStronglyMeasurable QH μ)
    {KH : ℝ} (hKH : 0 ≤ KH) (hQH : ∀ y, ‖QH y‖ ≤ KH)
    (L : Fin 4 → E →L[ℝ] Lp ℝ 2 μ) (V : Fin 4 → E →L[ℝ] Lp ℝ ⊤ μ)
    (l : Fin 4 → E → Y → ℝ)
    (hL : ∀ a z, ⇑(L a z) =ᵐ[μ] l a z) (hV : ∀ a z, ⇑(V a z) =ᵐ[μ] l a z)
    (p : Fin 4 → PhysicalTraceReadout μ H)
    (LH : Fin 4 → H →L[ℝ] Lp ℝ 2 μ) (VH : Fin 4 → H →L[ℝ] Lp ℝ ⊤ μ)
    (hLH : ∀ i w, ⇑(LH i w) =ᵐ[μ] fun y => ⟪(p i).vector y, w⟫_ℝ)
    (hVH : ∀ i w, ⇑(VH i w) =ᵐ[μ] fun y => ⟪(p i).vector y, w⟫_ℝ)
    {R : ℝ} (hR : 1 ≤ R) (hKR : K ≤ R) (hKHR : KH ≤ R)
    (hBR : ∀ m ≤ 4, B m ≤ R)
    (hLprice : ∀ i, ‖L i‖ ≤ R) (hVprice : ∀ i, ‖V i‖ ≤ R)
    (hpPrice : ∀ i, (p i).price ≤ R)
    (U : E →L[ℝ] H →L[ℝ] H) (white : HilbertBasis ℕ ℝ H) :
    let F (w : H) := ∫ y, (∏ i, ⟪(p i).vector y, w⟫_ℝ) * β (QH y w) ∂μ
    ContDiff ℝ 2 F ∧ ∃ A : PhysicalTraceIndex ι → PhysicalTraceSummand μ E H,
      let C (z : E) := ∑ a, (A a).integral U z
      ContDiff ℝ 2 C ∧
      (∀ k, physicalTraceSummandPaid (A k) (physicalTracePaidCap R)) ∧
      (∀ (z : E) (w : H),
        (∀ y, Q y z = QH y w) →
        (∀ i y, l i z y = ⟪(p i).vector y, w⟫_ℝ) →
        HasSum (fun n => (4 : ℝ)⁻¹ *
          (fderiv ℝ (fderiv ℝ F) w (white n) (U z (white n)) +
            fderiv ℝ (fderiv ℝ F) w (U z (white n)) (white n) +
            fderiv ℝ (fderiv ℝ F) w (U z (white n)) (U z (white n)))) (C z)) ∧
      (∀ z, ‖C z‖ ≤ ∑ a, (A a).valuePrice U z) ∧
      (∀ z, ‖fderiv ℝ C z‖ ≤ ∑ a, (A a).slopePrice U z) ∧
      (∀ z, ‖iteratedFDeriv ℝ 2 C z‖ ≤ ∑ a, (A a).secondPriceBound U z) := by
  intro F
  let g (w : H) (y : Y) := (∏ i, ⟪(p i).vector y, w⟫_ℝ) * β (QH y w)
  have hβ₂ : ContDiff ℝ 2 β := hβ.of_le (by decide)
  obtain ⟨G, hG, hRep⟩ := physicalTrace_quartet_lift β hβ₂ B
    (fun m hm => hB m (hm.trans (by decide))) QH hQHMeas hKH hQH LH VH
    (fun i w y => ⟪(p i).vector y, w⟫_ℝ) hLH hVH
  have hg (y : Y) : ContDiff ℝ 2 (fun w => g w y) := by
    exact (contDiff_prod fun i _ => (innerSL ℝ ((p i).vector y)).contDiff).mul
      (hβ₂.comp (QH y).contDiff)
  have hI (w u v : H) := physicalTrace_integrated_hessian hG hRep (.of_forall hg) w u v
  refine ⟨(hI 0 0 0).1, ?_⟩
  obtain ⟨A, hPaid, hA⟩ := physicalTrace_paid_quartet_summands basis β hβ B hB Q hQMeas hK hQ
    QH hQHMeas hKH hQH L V l hL hV p hR hKR hKHR hBR hLprice hVprice hpPrice
  have hAssembly (z : E) := physicalTrace_finite_assembly A U white z _ (hA z)
  refine ⟨A, (hAssembly 0).1, hPaid, ?_, fun z => (hAssembly z).2.2.1,
    fun z => (hAssembly z).2.2.2.1, fun z => (hAssembly z).2.2.2.2⟩
  intro z w hQEq hlEq
  let D (y : Y) (u v : H) := fderiv ℝ (fderiv ℝ (fun w => g w y)) w v u
  have hD (y : Y) (u v : H) :
      fderiv ℝ (fderiv ℝ (fun h : H =>
        (∏ i, (l i z y + innerSL ℝ ((p i).vector y) h)) * β (Q y z + QH y h))) 0 v u = D y u v := by
    have hEq : (fun h : H =>
        (∏ i, (l i z y + innerSL ℝ ((p i).vector y) h)) * β (Q y z + QH y h)) =
        fun h => g (w + h) y := by
      funext h
      simp only [g, hlEq, hQEq, map_add, ← innerSL_apply_apply]
    rw [hEq]
    let f (h : H) := g h y
    change fderiv ℝ (fderiv ℝ (fun h => f (w + h))) 0 v u = _
    have hDf : fderiv ℝ (fun h => f (w + h)) = fun h => fderiv ℝ f (w + h) :=
      funext fun _ => fderiv_comp_add_left w
    rw [hDf, fderiv_comp_add_left w, add_zero]
  have hTerm (u v : H) : Integrable (fun y => D y u v) μ := by
    have hAE : (fun y => D y u v) =ᵐ[μ]
        fun y => ∑ a, (A a).profile z y * ⟪(A a).firstWhite y, u⟫_ℝ *
          ⟪(A a).secondWhite y, v⟫_ℝ :=
      (hA z u v).mono fun y hy => (hD y u v).symm.trans hy
    refine Integrable.congr ?_ hAE.symm
    refine integrable_finsetSum _ fun a _ => ?_
    have hp : AEStronglyMeasurable (fun y => ⟪(A a).firstWhite y, u⟫_ℝ) μ :=
      (A a).firstMeasurable.inner aestronglyMeasurable_const
    have hq : AEStronglyMeasurable (fun y => ⟪(A a).secondWhite y, v⟫_ℝ) μ :=
      (A a).secondMeasurable.inner aestronglyMeasurable_const
    have hAtom : Integrable (fun y => (A a).profile z y *
        (⟪(A a).firstWhite y, u⟫_ℝ * ⟪(A a).secondWhite y, v⟫_ℝ)) μ :=
      (registeredTrace_pair_integrable μ ((A a).left z) ((A a).right z) ((A a).coefficient z)).mul_bdd
        (hp.mul hq) (c := ((A a).firstPrice * ‖u‖) * ((A a).secondPrice * ‖v‖))
        (.of_forall fun y => by
          change ‖⟪(A a).firstWhite y, u⟫_ℝ * ⟪(A a).secondWhite y, v⟫_ℝ‖ ≤ _
          rw [norm_mul]
          exact mul_le_mul
            ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((A a).firstBound y) (norm_nonneg _)))
            ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((A a).secondBound y) (norm_nonneg _)))
            (norm_nonneg _) (mul_nonneg (A a).firstNonneg (norm_nonneg _)))
    simpa only [mul_assoc] using hAtom
  have hS := (hAssembly z).2.1
  have hh (n : ℕ) :
      (4 : ℝ)⁻¹ * (fderiv ℝ (fderiv ℝ F) w (white n) (U z (white n)) +
        fderiv ℝ (fderiv ℝ F) w (U z (white n)) (white n) +
        fderiv ℝ (fderiv ℝ F) w (U z (white n)) (U z (white n))) =
      ∫ y, (4 : ℝ)⁻¹ *
        (D y (U z (white n)) (white n) + D y (white n) (U z (white n)) +
          D y (U z (white n)) (U z (white n))) ∂μ := by
    have hRead (u v : H) : fderiv ℝ (fderiv ℝ F) w v u = ∫ y, D y u v ∂μ := (hI w u v).2
    rw [hRead, hRead, hRead, integral_const_mul]
    rw [← integral_add (hTerm (U z (white n)) (white n)) (hTerm (white n) (U z (white n)))]
    simpa only [Pi.add_apply] using congrArg ((4 : ℝ)⁻¹ * ·)
      (integral_add ((hTerm (U z (white n)) (white n)).add (hTerm (white n) (U z (white n))))
        (hTerm (U z (white n)) (U z (white n)))).symm
  simp_rw [hh]
  simpa only [hD] using hS

end QG.Scalar.Geometry

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry NativePairCoherent
open ScalarModel.BH (Schedule units)

variable {s : Schedule} {j : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The actual translated fit with the installed projected quotient
extension. The exterior readouts in both charts use the given full
amplitude representative. The same screened white basis is used in each
quartet and after the finite sum. -/
theorem physicalTrace_paid_native_contracted (S : Stage s j)
    (basis : OrthonormalBasis ι ℝ (NativeCollarEnergySpace S))
    (β : NativeCollarEnergySpace S → ℝ) (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ B m)
    (rep : E → Amp) (hRep : ∀ z, Amplitude (rep z))
    (hEnergy : ∀ z, Amplitude (toEnergy units (scalar (rep z))))
    (hNorm : ∀ z, normAmp (toEnergy units (scalar (rep z))) ≤ ‖z‖)
    (hAdd : ∀ u v, rep (u + v) =ᵐ[volume] rep u + rep v)
    (hSmul : ∀ (r : ℝ) u, rep (r • u) =ᵐ[volume] (r : ℂ) • rep u)
    (Q : Space3 → E →L[ℝ] NativeCollarEnergySpace S)
    (hQMeas : AEStronglyMeasurable Q volume)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K)
    (QH : Space3 → screenSpace →L[ℝ] NativeCollarEnergySpace S)
    (hQHMeas : AEStronglyMeasurable QH volume)
    {KH : ℝ} (hKH : 0 ≤ KH) (hQH : ∀ y, ‖QH y‖ ≤ KH)
    (hQHEq : ∀ y w, QH y w = nativeCollarProjectedLabel S (DS.translate y (frameRep w)))
    {R : ℝ} (hR : 1 ≤ R) (hKR : K ≤ R) (hKHR : KH ≤ R)
    (hBR : ∀ m ≤ 4, B m ≤ R)
    (hProbe : registeredTraceProbePrice S ≤ R)
    (hLProbe : Real.sqrt ((2 * Real.pi) ^ (3 : ℕ)) * registeredTraceProbePrice S ≤ R)
    (U : E →L[ℝ] screenSpace →L[ℝ] screenSpace)
    (white : HilbertBasis ℕ ℝ screenSpace) :
    let F (w : screenSpace) := ∫ y : Space3,
      (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
        β (nativeCollarProjectedLabel S (DS.translate y (frameRep w)))
    ContDiff ℝ 2 F ∧
      ∃ A : ((Fin S.count × Bool) × (Fin S.count × Bool)) →
          PhysicalTraceIndex ι → PhysicalTraceSummand (volume : Measure Space3) E screenSpace,
      let C (z : E) := ∑ a, ∑ i, (A a i).integral U z
      ContDiff ℝ 2 C ∧
      (∀ i k, physicalTraceSummandPaid (A i k) (physicalTracePaidCap R)) ∧
      (∀ z, ‖C z‖ ≤ ∑ a, ∑ i, (A a i).valuePrice U z) ∧
      (∀ z, ‖fderiv ℝ C z‖ ≤ ∑ a, ∑ i, (A a i).slopePrice U z) ∧
      (∀ z, ‖iteratedFDeriv ℝ 2 C z‖ ≤ ∑ a, ∑ i, (A a i).secondPriceBound U z) ∧
      ∀ (z : E) (w : screenSpace),
      (∀ y, Q y z = QH y w) → rep z =ᵐ[volume] frameRep w →
      HasSum (fun n => (4 : ℝ)⁻¹ *
        (fderiv ℝ (fderiv ℝ F) w (white n) (U z (white n)) +
          fderiv ℝ (fderiv ℝ F) w (U z (white n)) (white n) +
          fderiv ℝ (fderiv ℝ F) w (U z (white n)) (U z (white n)))) (C z) := by
  intro F
  let I := Fin S.count × Bool
  choose L V hLP hVP hL hV using fun a : I =>
    physicalTrace_probe_energy_profiles S a rep hRep hEnergy hNorm hAdd hSmul
  choose LH VH hLH hVH using fun a : I => physicalTrace_probe_amplitude_profiles S a
  choose p hpPrice hP using fun a : I => physicalTrace_white_probe S a
  let atSlot (a : I × I) : Fin 4 → I := ![a.1, a.1, a.2, a.2]
  let f (a : I × I) (w : screenSpace) := ∫ y : Space3,
    (∏ i, ⟪(p (atSlot a i)).vector y, w⟫_ℝ) * β (QH y w)
  have hEach (a : I × I) := physicalTrace_paid_quartet_contracted basis β hβ B hB Q hQMeas hK hQ
    QH hQHMeas hKH hQH (L ∘ atSlot a) (V ∘ atSlot a)
    (fun i z y => physicalTraceProbe S (atSlot a i) y (rep z))
    (fun i z => hL (atSlot a i) z) (fun i z => hV (atSlot a i) z)
    (p ∘ atSlot a) (LH ∘ atSlot a) (VH ∘ atSlot a)
    (fun i w => (hLH (atSlot a i) w).trans (.of_forall fun y => (hP (atSlot a i) y w).symm))
    (fun i w => (hVH (atSlot a i) w).trans (.of_forall fun y => (hP (atSlot a i) y w).symm))
    hR hKR hKHR hBR
    (fun i => (hLP (atSlot a i)).trans hLProbe) (fun i => (hVP (atSlot a i)).trans hProbe)
    (fun i => (hpPrice (atSlot a i)).le.trans
      (((registeredTraceProbePrice_bound S).2 (atSlot a i).1).1.trans hProbe))
    U white
  have hf (a : I × I) : ContDiff ℝ 2 (f a) := (hEach a).1
  choose A hC hPaid hTrace h₀ h₁ h₂ using fun a : I × I => (hEach a).2
  let c (a : I × I) (z : E) := ∑ i, (A a i).integral U z
  have hIntegrable (a : I × I) (w : screenSpace) :
      Integrable (fun y : Space3 => (∏ i, ⟪(p (atSlot a i)).vector y, w⟫_ℝ) * β (QH y w)) := by
    obtain ⟨G, _, hG⟩ := physicalTrace_quartet_lift β (hβ.of_le (by decide)) B
      (fun m hm => hB m (hm.trans (by decide))) QH hQHMeas hKH hQH
      (LH ∘ atSlot a) (VH ∘ atSlot a) (fun i w y => ⟪(p (atSlot a i)).vector y, w⟫_ℝ)
      (fun i w => (hLH (atSlot a i) w).trans (.of_forall fun y => (hP (atSlot a i) y w).symm))
      (fun i w => (hVH (atSlot a i) w).trans (.of_forall fun y => (hP (atSlot a i) y w).symm))
    exact (L1.integrable_coeFn (G w)).congr (hG w)
  have hF : F = fun w => ∑ a, f a w := by
    funext w
    dsimp only [F, f]
    rw [← integral_finsetSum _ (fun a _ => hIntegrable a w)]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    dsimp only
    have hRight := Fintype.sum_prod_type (fun a : I × I =>
      (∏ i, ⟪(p (atSlot a i)).vector y, w⟫_ℝ) * β (QH y w))
    rw [physicalTrace_probeQuartets, hRight]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hQHEq]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hP]
    fin_cases i <;> rfl
  rw [hF]
  refine ⟨ContDiff.sum fun a _ => hf a, A, ContDiff.sum fun a _ => hC a, hPaid, ?_, ?_, ?_, ?_⟩
  · intro z
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => h₀ a z)
  · intro z
    rw [fderiv_fun_sum (fun a _ => (hC a).differentiable (by decide) z)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => h₁ a z)
  · intro z
    rw [iteratedFDeriv_fun_sum_apply (fun a _ => (hC a).contDiffAt)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => h₂ a z)
  intro z w hQw hr
  have hInput (i : I) (y : Space3) :
      physicalTraceProbe S i y (rep z) = physicalTraceProbe S i y (frameRep w) := by
    simp only [physicalTraceProbe, ← pairAmp_translate_probe]
    rw [realFrame_pair_congr EventuallyEq.rfl hr]
  exact (physicalTrace_sum_contracted f c hf hC U white z w (fun a =>
    hTrace a z w hQw (fun i y => (hInput (atSlot a i) y).trans (hP (atSlot a i) y w).symm))).2.2.1

end QG.Scalar.Geometry

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Fields
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)

variable {s : Schedule} {j : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The full screened white basis contracts the Hessian of the literal
translated quotient at each admitted high-band point. The energy
extension of the cutoff-weighted contraction is twice continuously
differentiable. The prices retain the two derivatives of the same cutoff. -/
theorem physicalTrace_paid_installed_cutoff (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    (F : Amp → ℝ) (β : NativeCollarEnergySpace S → ℝ) (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ B m)
    (hInactive : ∀ p, nativeCollarPower S p ≤ S.edge → β p = 0)
    (basis : OrthonormalBasis ι ℝ (NativeCollarEnergySpace S))
    (rep : E → Amp) (hRep : ∀ z, Amplitude (rep z))
    (hEnergy : ∀ z, Amplitude (toEnergy units (scalar (rep z))))
    (hNorm : ∀ z, normAmp (toEnergy units (scalar (rep z))) ≤ ‖z‖)
    (hAdd : ∀ u v, rep (u + v) =ᵐ[volume] rep u + rep v)
    (hSmul : ∀ (r : ℝ) u, rep (r • u) =ᵐ[volume] (r : ℂ) • rep u)
    (Q : Space3 → E →L[ℝ] NativeCollarEnergySpace S)
    (hQMeas : AEStronglyMeasurable Q volume)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K)
    (hQEq : ∀ y z, Q y z = nativeCollarProjectedLabel S (DS.translate y (rep z)))
    (QH : Space3 → screenSpace →L[ℝ] NativeCollarEnergySpace S)
    (hQHMeas : AEStronglyMeasurable QH volume)
    (hQHCont : ∀ w, Continuous (fun y => QH y w))
    {KH : ℝ} (hKH : 0 ≤ KH) (hQH : ∀ y, ‖QH y‖ ≤ KH)
    (hQHEq : ∀ y w, QH y w = nativeCollarProjectedLabel S (DS.translate y (frameRep w)))
    {R : ℝ} (hR : 1 ≤ R) (hKR : K ≤ R) (hKHR : KH ≤ R)
    (hBR : ∀ m ≤ 4, B m ≤ R)
    (hProbe : registeredTraceProbePrice S ≤ R)
    (hLProbe : Real.sqrt ((2 * Real.pi) ^ (3 : ℕ)) * registeredTraceProbePrice S ≤ R)
    (U : E →L[ℝ] screenSpace →L[ℝ] screenSpace)
    (white : HilbertBasis ℕ ℝ screenSpace)
    (Pplus : E →L[ℝ] E) (χ : ℝ → ℝ) (e : E → ℝ)
    (hχ : ContDiff ℝ 2 χ) (he : ContDiff ℝ 2 e) :
    let literal (w : screenSpace) := ∫ y : Space3,
      (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
        regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
          (S.project (DS.translate y (frameRep w)))
    ∃ A : ((Fin S.count × Bool) × (Fin S.count × Bool)) →
        PhysicalTraceIndex ι → PhysicalTraceSummand (volume : Measure Space3) E screenSpace,
      let C (z : E) := ∑ i, ∑ k, (A i k).integral U z
      let a := χ ∘ e
      let T (z : E) := a (Pplus z) ^ 2 / 2 * C (Pplus z)
      ContDiff ℝ 2 T ∧
      (∀ i k, physicalTraceSummandPaid (A i k) (physicalTracePaidCap R)) ∧
      (∀ z, let v := Pplus z
        let a₀ := ‖a v‖
        let a₁ := ‖fderiv ℝ a v‖
        let a₂ := ‖iteratedFDeriv ℝ 2 a v‖
        let C₀ := ∑ i, ∑ k, (A i k).valuePrice U v
        let C₁ := ∑ i, ∑ k, (A i k).slopePrice U v
        let C₂ := ∑ i, ∑ k, (A i k).secondPriceBound U v
        ‖T z‖ ≤ a₀ ^ 2 / 2 * C₀ ∧
        ‖fderiv ℝ T z‖ ≤ (a₀ * a₁ * C₀ + a₀ ^ 2 / 2 * C₁) * ‖Pplus‖ ∧
        ‖iteratedFDeriv ℝ 2 T z‖ ≤
          (a₀ ^ 2 * C₂ / 2 + 2 * a₀ * a₁ * C₁ + (a₁ ^ 2 + a₀ * a₂) * C₀) * ‖Pplus‖ ^ 2) ∧
      ∀ (z : E) (w : screenSpace) (u : Amp), 2 ≤ s.band j →
        rep (Pplus z) =ᵐ[volume] frameRep w →
        frameRep w =ᵐ[volume] registeredTrace_highBand (s.band j) u →
        (∀ y ∈ closedBall (0 : Space3) (s.band j),
          β =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y u))]
            nativeCollarLiteralQuotient S F) →
        (∀ y ∉ closedBall (0 : Space3) (s.band j),
          probePower S.probe (S.project (DS.translate y u)) ≤ S.edge / 2) →
        HasSum (fun n => a (Pplus z) ^ 2 / 2 * ((4 : ℝ)⁻¹ *
          (fderiv ℝ (fderiv ℝ literal) w (white n) (U (Pplus z) (white n)) +
            fderiv ℝ (fderiv ℝ literal) w (U (Pplus z) (white n)) (white n) +
            fderiv ℝ (fderiv ℝ literal) w (U (Pplus z) (white n)) (U (Pplus z) (white n)))))
          (T z) := by
  intro literal
  obtain ⟨_, A, hC, hPaid, h₀, h₁, h₂, hTrace⟩ :=
    physicalTrace_paid_native_contracted S basis β hβ B hB
      rep hRep hEnergy hNorm hAdd hSmul Q hQMeas hK hQ
      QH hQHMeas hKH hQH hQHEq hR hKR hKHR hBR hProbe hLProbe U white
  let C (z : E) := ∑ i, ∑ k, (A i k).integral U z
  let a := χ ∘ e
  have ha : ContDiff ℝ 2 a := hχ.comp he
  refine ⟨A, (physicalTrace_cutoff_second Pplus χ e C hχ he hC 0).1, hPaid, ?_, ?_⟩
  · intro z v a₀ a₁ a₂ C₀ C₁ C₂
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_mul, norm_div, norm_pow, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (h₀ v) (by positivity)
    · obtain ⟨D, hD, _, hPrice⟩ := registeredTrace_hessian_cutoff Pplus a C z
        (fderiv ℝ a v) (fderiv ℝ C v) ((ha.differentiable (by decide)) v).hasFDerivAt
        ((hC.differentiable (by decide)) v).hasFDerivAt
      rw [hD.fderiv]
      exact hPrice.trans (by
        gcongr
        · exact h₀ v
        · exact h₁ v)
    · refine (physicalTrace_cutoff_second Pplus χ e C hχ he hC z).2.trans ?_
      change (a₀ ^ 2 * ‖iteratedFDeriv ℝ 2 C v‖ / 2 +
        2 * a₀ * a₁ * ‖fderiv ℝ C v‖ + (a₁ ^ 2 + a₀ * a₂) * ‖C v‖) * ‖Pplus‖ ^ 2 ≤ _
      gcongr
      · exact h₂ v
      · exact h₁ v
      · exact h₀ v
  · intro z w u hb hRepW hHigh hIn hExt
    have hW (y : Space3) : Q y (Pplus z) = QH y w := by
      rw [hQEq, hQHEq, physicalTrace_translate_projected_congr S y hRepW]
    have hGerm := physicalTrace_amplitude_germ S hModes hb β F u w hHigh QH hQHEq hQH
      (hQHCont w) hInactive hIn hExt
    exact (physicalTrace_literal_germ_cutoff Pplus χ e C hχ he hC z w _ literal hGerm U white
      (hTrace (Pplus z) w hW hRepW)).2

end QG.Scalar.Geometry

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Fields
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

open QG.Scalar.Geometry

/-- The common cap of the literal constituent probe and collar jet prices. -/
def physicalTraceStagePaidBudget {s : Schedule} {j : ℕ} (S : Stage s j) (B : ℕ → ℝ) : ℝ :=
  2 + Real.sqrt (units.hbar * (2 * s.band j)) +
    (1 + Real.sqrt ((2 * Real.pi) ^ (3 : ℕ))) * registeredTraceProbePrice S +
    ∑ m ∈ Finset.range 5, |B m|

private theorem physicalTraceStagePaidBudget_ge {s : Schedule} {j : ℕ}
    (S : Stage s j) (B : ℕ → ℝ) :
    let R := physicalTraceStagePaidBudget S B
    2 ≤ R ∧ Real.sqrt (units.hbar * (2 * s.band j)) ≤ R ∧
      registeredTraceProbePrice S ≤ R ∧
      Real.sqrt ((2 * Real.pi) ^ (3 : ℕ)) * registeredTraceProbePrice S ≤ R ∧
      ∀ m ≤ 4, B m ≤ R := by
  dsimp only [physicalTraceStagePaidBudget]
  let p := registeredTraceProbePrice S
  let a := Real.sqrt (units.hbar * (2 * s.band j))
  let d := Real.sqrt ((2 * Real.pi) ^ (3 : ℕ))
  let sum := ∑ m ∈ Finset.range 5, |B m|
  have hp : 0 ≤ p := registeredTraceProbePrice_nonneg S
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hdp : 0 ≤ d * p := mul_nonneg hd hp
  have hSum : 0 ≤ sum := Finset.sum_nonneg fun m _ => abs_nonneg _
  change 2 ≤ 2 + a + (1 + d) * p + sum ∧ a ≤ _ ∧ p ≤ _ ∧ d * p ≤ _ ∧ _
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro m hm
  have hTerm : |B m| ≤ sum := Finset.single_le_sum (fun k _ => abs_nonneg (B k))
    (Finset.mem_range.mpr (by omega))
  linarith [le_abs_self (B m)]

variable {s : Schedule} {j : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Both projected-label charts in the installed trace are supplied by the
same native mesh. Its deterministic chart uses the full energy norm, and
the literal exterior probes retain the scalar part of the same representative. -/
theorem physicalTrace_paid_nativeStage_cutoff (S₀ : Stage s j)
    (F : Amp → ℝ)
    (β : NativeCollarEnergySpace (nativeRadialScalarStage S₀) → ℝ)
    (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ B m)
    (hInactive : ∀ p, nativeCollarPower (nativeRadialScalarStage S₀) p ≤ S₀.edge → β p = 0)
    (basis : OrthonormalBasis ι ℝ (NativeCollarEnergySpace (nativeRadialScalarStage S₀)))
    (rep : E → Amp) (hRep : ∀ z, Amplitude (rep z))
    (hEnergy : ∀ z, Amplitude (toEnergy units (rep z)))
    (hNorm : ∀ z, normAmp (toEnergy units (rep z)) ≤ ‖z‖)
    (hAdd : ∀ u v, rep (u + v) =ᵐ[volume] rep u + rep v)
    (hSmul : ∀ (r : ℝ) u, rep (r • u) =ᵐ[volume] (r : ℂ) • rep u)
    (U : E →L[ℝ] screenSpace →L[ℝ] screenSpace)
    (white : HilbertBasis ℕ ℝ screenSpace)
    (Pplus : E →L[ℝ] E) (χ : ℝ → ℝ) (e : E → ℝ)
    (hχ : ContDiff ℝ 2 χ) (he : ContDiff ℝ 2 e) :
    let S := nativeRadialScalarStage S₀
    let literal (w : screenSpace) := ∫ y : Space3,
      (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
        regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
          (S.project (DS.translate y (frameRep w)))
    ∃ A : ((Fin S.count × Bool) × (Fin S.count × Bool)) →
        PhysicalTraceIndex ι → PhysicalTraceSummand (volume : Measure Space3) E screenSpace,
      let C (z : E) := ∑ i, ∑ k, (A i k).integral U z
      let a := χ ∘ e
      let T (z : E) := a (Pplus z) ^ 2 / 2 * C (Pplus z)
      ContDiff ℝ 2 T ∧
      (∀ i k, physicalTraceSummandPaid (A i k) (physicalTracePaidCap (physicalTraceStagePaidBudget S B))) ∧
      (∀ z, let v := Pplus z
        let a₀ := ‖a v‖
        let a₁ := ‖fderiv ℝ a v‖
        let a₂ := ‖iteratedFDeriv ℝ 2 a v‖
        let C₀ := ∑ i, ∑ k, (A i k).valuePrice U v
        let C₁ := ∑ i, ∑ k, (A i k).slopePrice U v
        let C₂ := ∑ i, ∑ k, (A i k).secondPriceBound U v
        ‖T z‖ ≤ a₀ ^ 2 / 2 * C₀ ∧
        ‖fderiv ℝ T z‖ ≤ (a₀ * a₁ * C₀ + a₀ ^ 2 / 2 * C₁) * ‖Pplus‖ ∧
        ‖iteratedFDeriv ℝ 2 T z‖ ≤
          (a₀ ^ 2 * C₂ / 2 + 2 * a₀ * a₁ * C₁ + (a₁ ^ 2 + a₀ * a₂) * C₀) * ‖Pplus‖ ^ 2) ∧
      ∀ (z : E) (w : screenSpace) (u : Amp), 2 ≤ s.band j →
        rep (Pplus z) =ᵐ[volume] frameRep w →
        frameRep w =ᵐ[volume] registeredTrace_highBand (s.band j) u →
        (∀ y ∈ closedBall (0 : Space3) (s.band j),
          β =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y u))]
            nativeCollarLiteralQuotient S F) →
        (∀ y ∉ closedBall (0 : Space3) (s.band j),
          probePower S.probe (S.project (DS.translate y u)) ≤ S.edge / 2) →
        HasSum (fun n => a (Pplus z) ^ 2 / 2 * ((4 : ℝ)⁻¹ *
          (fderiv ℝ (fderiv ℝ literal) w (white n) (U (Pplus z) (white n)) +
            fderiv ℝ (fderiv ℝ literal) w (U (Pplus z) (white n)) (white n) +
            fderiv ℝ (fderiv ℝ literal) w (U (Pplus z) (white n)) (U (Pplus z) (white n)))))
          (T z) := by
  let S := nativeRadialScalarStage S₀
  have hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes := rfl
  have hProject : S.project = nativeRadialPhysicalProject s j := nativeRadialScalarStage_project S₀
  have hScalar (z : E) : toEnergy units (scalar (rep z)) = scalar (toEnergy units (rep z)) := by
    funext k c
    cases c <;> simp [scalar, toEnergy, weightedAmp]
  have hProbeEnergy (z : E) : Amplitude (toEnergy units (scalar (rep z))) := by
    rw [hScalar]
    exact amplitude_scalar_part (hEnergy z)
  have hProbeNorm (z : E) : normAmp (toEnergy units (scalar (rep z))) ≤ ‖z‖ := by
    rw [hScalar]
    exact (normAmp_scalar_part_le (hEnergy z)).trans (hNorm z)
  obtain ⟨hTwo, hKH, hProbe, hLProbe, hBprice⟩ := physicalTraceStagePaidBudget_ge S B
  exact physicalTrace_paid_installed_cutoff S hModes F β hβ B hB hInactive basis rep hRep
    hProbeEnergy hProbeNorm hAdd hSmul
    (physicalTrace_energyMap rep hEnergy hNorm hAdd hSmul S)
    (physicalTrace_energyMap_measurable rep hEnergy hNorm hAdd hSmul S hModes)
    (by norm_num)
    (physicalTrace_energyMap_norm_le rep hEnergy hNorm hAdd hSmul S hModes hProject hRep)
    (physicalTrace_energyMap_apply rep hEnergy hNorm hAdd hSmul S hModes)
    (physicalTrace_amplitudeMap S)
    (physicalTrace_amplitudeMap_measurable S)
    (fun w => (physicalTrace_amplitudeMap_continuous S).clm_apply continuous_const)
    (Real.sqrt_nonneg _)
    (physicalTrace_amplitudeMap_norm_le S)
    (physicalTrace_amplitudeMap_apply S)
    ((by norm_num : (1 : ℝ) ≤ 2).trans hTwo) hTwo hKH hBprice hProbe hLProbe
    U white Pplus χ e hχ he

end QG.Scalar.Geometry

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule units)
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative
open private rawForm from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
open private signedWickShear_rep_congr signedWickShear_white_zero from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledShear
open private physicalWickShear_native_columns_summable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalWickTrace
open private weight_ae from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeTrace

open private squareTraceDerivative squareTraceDerivative_apply squareTrace_hasFDerivAt
  squareTraceDerivative_norm from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyDerivative
open scoped ENNReal

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false


/-- The paired free Hessian contraction has a smooth extension on native energy
coordinates. The value, gradient and second derivative retain the uniform
price of the physical weighted Wick columns. -/
theorem physicalWickShear_native_energyExtension_uniform (c : Constants) :
    ∃ C > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j) (A : Shear c) (B : WhiteBasis)
      {b L : ℝ} (_hb : 1 ≤ b) (hL : 1 ≤ L) (_hBand : s.band j ≤ b^2) (strength t : ℝ),
      let hL₀ := zero_lt_one.trans_le hL
      let price := signedFreeNativeTracePrice C b L strength t
      ∃ F : SignedFreeNativeEnergy b → ℝ, ContDiff ℝ 2 F ∧
        (∀ z, ‖F z‖ ≤ price * ‖z‖^2 ∧
          ‖fderiv ℝ F z‖ ≤ 2 * price * ‖z‖ ∧
          ‖iteratedFDeriv ℝ 2 F z‖ ≤ 2 * price) ∧
        ∀ x : SignedFreeNativeBand b,
          let P := rawForm A hL₀ strength (frameRep x)
          let U := t • physicalWickShear P
          HasSum (normalTracePairDiagonal U (nativeWeight_measurable S) (Real.sqrt_nonneg _)
            (nativeWeight_bound S) B) (F ((signedFreeNativeEnergyRead b).rangeRestrict x)) := by
  obtain ⟨C, hC, hMap⟩ := signedFreeNativeColumnMap_exists c
  refine ⟨C, hC, fun {s j} S A B b L hb hL hBand strength t => ?_⟩
  let hL₀ := zero_lt_one.trans_le hL
  let price := signedFreeNativeTracePrice C b L strength t
  have hPrice : 0 ≤ price := by unfold price signedFreeNativeTracePrice; positivity
  have hw : ∀ k, |nativeWeight S k| ≤ b := fun k =>
    (nativeWeight_bound S k).trans (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hb, by
      change 1 * s.band j ≤ b^2
      simpa using hBand⟩)
  obtain ⟨T, hT, hApp⟩ := hMap A B hb hL strength t (nativeWeight_measurable S) hw
  let F (z : SignedFreeNativeEnergy b) := (1/4 : ℝ) * ‖T z‖^2
  let D := (1/2 : ℝ) • (innerSL ℝ).bilinearComp T T
  have hD (z : SignedFreeNativeEnergy b) : fderiv ℝ F z = D z := by
    rw [(squareTrace_hasFDerivAt T z).fderiv]
    ext u
    simp only [squareTraceDerivative_apply, D, smul_apply, smul_eq_mul,
      bilinearComp_apply, innerSL_apply_apply]
  have hH (z : SignedFreeNativeEnergy b) : fderiv ℝ (fderiv ℝ F) z = D := by
    rw [funext hD, D.fderiv]
  have hQ : ContDiff ℝ 2 (fun z : SignedFreeNativeEnergy b => ‖T z‖^2) :=
    T.contDiff.norm_sq ℝ
  refine ⟨F, hQ.const_smul (1/4 : ℝ), ?_, ?_⟩
  · intro z
    constructor
    · rw [Real.norm_of_nonneg (by unfold F; positivity)]
      have hz := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm z) 2
      rw [mul_pow] at hz
      calc
        _ ≤ (1/4 : ℝ) * (‖T‖ ^ 2 * ‖z‖^2) := mul_le_mul_of_nonneg_left hz (by norm_num)
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg ‖z‖)]
    · constructor
      · rw [(squareTrace_hasFDerivAt T z).fderiv]
        exact (squareTraceDerivative_norm T z).trans (by
          linarith only [mul_le_mul_of_nonneg_right hT (norm_nonneg z)])
      · apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
        intro m
        rw [iteratedFDeriv_two_apply, hH, Fin.prod_univ_two]
        simp only [D, smul_apply, smul_eq_mul, bilinearComp_apply, innerSL_apply_apply,
          norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
        calc
          _ ≤ (1/2 : ℝ) * (‖T (m 0)‖ * ‖T (m 1)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
          _ ≤ (1/2 : ℝ) * ((‖T‖ * ‖m 0‖) * (‖T‖ * ‖m 1‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (T.le_opNorm _) (T.le_opNorm _) (norm_nonneg _) (by positivity))
              (by norm_num)
          _ = (‖T‖ ^ 2 / 2) * (‖m 0‖ * ‖m 1‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)
  · intro x P U
    let z := (signedFreeNativeEnergyRead b).rangeRestrict x
    have hSum : (∑' i, (1 / 4 : ℝ) * normAmp
        (signedFreeNativeColumn A B hL₀ strength t (nativeWeight S) (frameRep x) i)^2) = F z := by
      have hNorm : ‖T z‖^2 = ∑' i, ‖T z i‖^2 := by
        simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (T z)
      change _ = (1/4 : ℝ) * ‖T z‖^2
      rw [hNorm, ← tsum_mul_left]
      apply tsum_congr
      intro i
      rw [hApp x i, ampLp_norm (signedFreeNativeColumn_valid A B hL₀ strength t
        (nativeWeight_measurable S) (zero_le_one.trans hb) hw (frameRep x) i)]
    exact hSum ▸ physicalWickShear_native_trace_columns S A B hL₀ strength t (frameRep x)

end QG.Scalar.Geometry

noncomputable section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance paidWickScreenMapAddGroup : NormedAddCommGroup (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance paidWickScreenMapNormedSpace : NormedSpace ℝ (screenSpace →L[ℝ] screenSpace) := inferInstance


private def physicalTraceBandScreen {b : ℝ} (x : SignedFreeNativeBand b) : screenSpace :=
  ⟨x, x.2.1⟩

private theorem physicalTraceBandScreen_high {b : ℝ} (x : SignedFreeNativeBand b) :
    frameRep (physicalTraceBandScreen x) =ᵐ[volume] registeredTrace_highBand b (frameRep x) := by
  have h : ∀ᵐ k ∂volume, ‖k‖ ∉ Iic (b^2) → frameRep x k = 0 := x.2.2
  filter_upwards [h] with k hk
  change frameRep x k = {p : Space3 | ‖p‖ ≤ b^2}.indicator (frameRep x) k
  by_cases hK : k ∈ {p : Space3 | ‖p‖ ≤ b^2}
  · rw [indicator_of_mem hK]
  · rw [indicator_of_notMem hK, hk hK]

private def physicalTraceWhiteEntry (F : screenSpace → ℝ) (w : screenSpace)
    (U : screenSpace →L[ℝ] screenSpace) (v : screenSpace) : ℝ :=
  (1/8 : ℝ) * (fderiv ℝ (fderiv ℝ F) w v (U v) +
    fderiv ℝ (fderiv ℝ F) w (U v) v + fderiv ℝ (fderiv ℝ F) w (U v) (U v))

/-- The physical translated quotient and the tapered free energy use one
screened Wick shear and one white basis. Their combined half-contraction has
an energy-chart extension on the full high band. -/
theorem physicalTrace_paid_nativeStage_wick (c : Constants) :
    ∃ C > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S₀ : Stage s j) (_hBand : 2 ≤ s.band j)
      (A : Shear c) (B : WhiteBasis) {L : ℝ} (hL : 1 ≤ L) (strength t : ℝ)
      (F : Amp → ℝ)
      (β : NativeCollarEnergySpace (nativeRadialScalarStage S₀) → ℝ)
      (_hβ : ContDiff ℝ 4 β) (K : ℕ → ℝ)
      (_hK : ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ K m)
      (_hInactive : ∀ p, nativeCollarPower (nativeRadialScalarStage S₀) p ≤ S₀.edge → β p = 0)
      {ι : Type} [Fintype ι]
      (_basis : OrthonormalBasis ι ℝ (NativeCollarEnergySpace (nativeRadialScalarStage S₀))),
      let S := nativeRadialScalarStage S₀
      let b := s.band j
      let E := SignedFreeNativeEnergy b
      let price := signedFreeNativeTracePrice C b L strength t
      let literal (w : screenSpace) := ∫ y : Space3,
        (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
          regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
            (S.project (DS.translate y (frameRep w)))
      ∃ (U : E →L[ℝ] screenSpace →L[ℝ] screenSpace)
        (D : ((Fin S.count × Bool) × (Fin S.count × Bool)) →
          PhysicalTraceIndex ι → PhysicalTraceSummand (volume : Measure Space3) E screenSpace)
        (G : E → ℝ),
        let T (z : E) := (1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z
        ‖U‖ ≤ 2 * Real.sqrt price ∧ ContDiff ℝ 2 T ∧ ContDiff ℝ 2 G ∧
        (∀ i k, physicalTraceSummandPaid (D i k) (physicalTracePaidCap (physicalTraceStagePaidBudget S K))) ∧
        (∀ z, ‖T z‖ ≤ (1/2 : ℝ) * ∑ i, ∑ k, (D i k).valuePrice U z ∧
          ‖fderiv ℝ T z‖ ≤ (1/2 : ℝ) * ∑ i, ∑ k, (D i k).slopePrice U z ∧
          ‖iteratedFDeriv ℝ 2 T z‖ ≤ (1/2 : ℝ) * ∑ i, ∑ k, (D i k).secondPriceBound U z) ∧
        (∀ z, ‖G z‖ ≤ price * ‖z‖^2 ∧ ‖fderiv ℝ G z‖ ≤ 2 * price * ‖z‖ ∧
          ‖iteratedFDeriv ℝ 2 G z‖ ≤ 2 * price) ∧
        (∀ x : SignedFreeNativeBand b, U ((signedFreeNativeEnergyRead b).rangeRestrict x) =
          t • physicalWickShear
            (signedFreeNativeWickForm A (zero_lt_one.trans_le hL) strength (frameRep x))) ∧
        ∀ x : SignedFreeNativeBand b,
          (∀ y ∈ closedBall (0 : Space3) b,
            β =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y (frameRep x)))]
              nativeCollarLiteralQuotient S F) →
          (∀ y ∉ closedBall (0 : Space3) b,
            probePower S.probe (S.project (DS.translate y (frameRep x))) ≤ S.edge / 2) →
          let z := (signedFreeNativeEnergyRead b).rangeRestrict x
          let w := physicalTraceBandScreen x
          let entry (a : ℕ × Bool) := physicalTraceWhiteEntry literal w (U z)
            (normalTraceWhiteBasis B a)
          HasSum (fun i => (entry (i, false) + entry (i, true)) +
            normalTracePairDiagonal (U z) (nativeWeight_measurable S) (Real.sqrt_nonneg _)
              (nativeWeight_bound S) B i) (T z + G z) := by
  obtain ⟨C₁, hC₁, hShear⟩ := signedFreeNativeShear_exists c
  obtain ⟨C₂, hC₂, hFree⟩ := physicalWickShear_native_energyExtension_uniform c
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun {s j} S₀ hBand A B L hL strength t F β hβ K hK hInactive ι _ basis => ?_⟩
  let S := nativeRadialScalarStage S₀
  let b := s.band j
  let E := SignedFreeNativeEnergy b
  let I := ContinuousLinearMap.id ℝ E
  let white := physicalTracePairedWhite B
  have hWhite (n : ℕ) : white n = normalTraceWhiteBasis B (physicalTraceWhiteIndex n) :=
    physicalTracePairedWhite_apply B n
  have hb : 1 ≤ b := by dsimp only [b]; linarith
  have hbb : s.band j ≤ b^2 := by change b ≤ b^2; nlinarith only [mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hb)]
  have hPrice {u v : ℝ} (h : u ≤ v) : signedFreeNativeTracePrice u b L strength t ≤
      signedFreeNativeTracePrice v b L strength t := by
    unfold signedFreeNativeTracePrice
    gcongr
  obtain ⟨U, hU, hUread⟩ := hShear A B hb hL strength t
  obtain ⟨G, hG, hGprice, hGread⟩ := hFree S A B hb hL hbb strength t
  let rep := @signedFreeNativeEnergyRep b
  obtain ⟨D, hT, hPaid, hTprice, hTread⟩ := physicalTrace_paid_nativeStage_cutoff S₀ F β hβ K hK
    hInactive basis rep signedFreeNativeEnergyRep_valid signedFreeNativeEnergyRep_energy_valid
    (fun z => (signedFreeNativeEnergyRep_norm z).le) signedFreeNativeEnergyRep_add
    signedFreeNativeEnergyRep_smul U white I (fun _ => 1) (fun _ => 0)
    contDiff_const contDiff_const
  let price := signedFreeNativeTracePrice (max C₁ C₂) b L strength t
  refine ⟨U, D, G, hU.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hPrice (le_max_left _ _))) (by norm_num)), ?_, hG, hPaid, ?_, ?_,
    fun x => (hUread x).1, ?_⟩
  · dsimp only [I, Function.comp_def, ContinuousLinearMap.id_apply] at hT
    simp only [one_pow] at hT
    exact hT
  · intro z
    have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hI₂ : ‖I‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg I) hI
    have h := hTprice z
    have hSlope (i k) : 0 ≤ (D i k).slopePrice U z := by
      unfold PhysicalTraceSummand.slopePrice
      positivity [(D i k).firstNonneg, (D i k).secondNonneg]
    have hSecond (i k) : 0 ≤ (D i k).secondPriceBound U z := by
      unfold PhysicalTraceSummand.secondPriceBound
      positivity [(D i k).firstNonneg, (D i k).secondNonneg]
    dsimp only [I, Function.comp_def, ContinuousLinearMap.id_apply] at h
    norm_num only [norm_one, one_pow, Pi.zero_apply, norm_zero, mul_zero, zero_mul,
      zero_add, add_zero, iteratedFDeriv_succ_const, one_mul, zero_pow, ne_eq,
      Nat.reduceEqDiff, div_eq_inv_mul] at h
    let T (w : E) := (1 / 2 : ℝ) * ∑ i, ∑ k, (D i k).integral U w
    let C₀ := ∑ i, ∑ k, (D i k).valuePrice U z
    let C₁ := ∑ i, ∑ k, (D i k).slopePrice U z
    let C₂ := ∑ i, ∑ k, (D i k).secondPriceBound U z
    let d := ‖fderiv ℝ (fun _ : E => (1 : ℝ)) z‖
    have h' : ‖T z‖ ≤ 1 / 2 * C₀ ∧
        ‖fderiv ℝ T z‖ ≤ (d * C₀ + 1 / 2 * C₁) * ‖I‖ ∧
        ‖iteratedFDeriv ℝ 2 T z‖ ≤
          (1 / 2 * C₂ + 2 * d * C₁ + d ^ 2 * C₀) * ‖I‖ ^ 2 := h
    have hd : d = 0 := by
      have h0 : fderiv ℝ (fun _ : E => (1 : ℝ)) z = (0 : E →L[ℝ] ℝ) :=
        fderiv_const_apply 1
      exact (congrArg norm h0).trans (norm_zero (E := E →L[ℝ] ℝ))
    simp only [hd, zero_mul, mul_zero, zero_add, add_zero, zero_pow (by decide : 2 ≠ 0)] at h'
    refine ⟨h'.1, h'.2.1.trans (mul_le_of_le_one_right ?_ hI),
      h'.2.2.trans (mul_le_of_le_one_right ?_ hI₂)⟩
    · exact mul_nonneg (by norm_num) <|
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hSlope i k
    · exact mul_nonneg (by norm_num) <|
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hSecond i k
  · intro z
    have h₂ := hPrice (le_max_right C₁ C₂)
    obtain ⟨h₀, h₁, h₂'⟩ := hGprice z
    exact ⟨h₀.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)),
      h₁.trans (by gcongr), h₂'.trans (by gcongr)⟩
  · intro x hIn hExt z w entry
    have hT0 := hTread z w (frameRep x) hBand (signedFreeNativeEnergyRep_read x)
      (physicalTraceBandScreen_high x) hIn hExt
    have hT1 : HasSum (fun n => entry (physicalTraceWhiteIndex n))
        ((1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z) := by
      dsimp only [I, Function.comp_def, ContinuousLinearMap.id_apply] at hT0
      simp only [hWhite, one_pow, ← mul_assoc,
        show (1 / 2 : ℝ) * (4 : ℝ)⁻¹ = 1/8 by norm_num] at hT0
      exact hT0
    have hOnProd : HasSum entry ((1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z) :=
      physicalTraceWhiteIndex.hasSum_iff.mp hT1
    have hT2 : HasSum (fun i => entry (i, false) + entry (i, true))
        ((1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z) := by
      simpa only [Fintype.sum_bool, add_comm (entry (_, true)) (entry (_, false))] using
        hOnProd.prod_fiberwise (fun i => hasSum_fintype (fun a : Bool => entry (i, a)))
    have hF := hGread x
    change HasSum (normalTracePairDiagonal (t • physicalWickShear
      (signedFreeNativeWickForm A (zero_lt_one.trans_le hL) strength (frameRep x)))
      (nativeWeight_measurable S) (Real.sqrt_nonneg _) (nativeWeight_bound S) B) (G z) at hF
    rw [← (hUread x).1] at hF
    exact hT2.add hF

end QG.Scalar.Geometry
