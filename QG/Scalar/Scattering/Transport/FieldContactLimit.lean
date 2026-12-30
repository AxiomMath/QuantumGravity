import QG.Scalar.Scattering.DatedPackets.FieldLocalContact
import QG.Scalar.Scattering.DatedPackets.FieldLocalDefect

/-! Two-ended decay of the scalar cube contact defects. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private regularIntegralMul_le_sqrt from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier

/-- A uniformly norm-bounded count prefix whose local removals vanish
uniformly in the spatial translation at both time ends. -/
def FieldDispersed {H : Hilbert} (S : Sectors H) (ħ : ℝ) (r : ℕ) (u : ℝ → H.E) : Prop :=
  (∀ t, u t ∈ orderedLow S r) ∧ (∃ B : ℝ, ∀ t, ‖u t‖ ≤ B) ∧
    ∀ {f : Amp} (hf : Amplitude f) (R : ℕ), r ≤ R → ∀ ε > (0 : ℝ),
      ∀ᶠ t in cocompact ℝ, ∀ b : Space3, ‖fieldRemove S R hf (fieldLocalInput S ħ b (u t))‖ < ε

variable {H : Hilbert} (S : Sectors H)

private theorem fieldContactLimit_modes_small {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {ħ : ℝ} {r R : ℕ} (hR : r ≤ R)
    {u : ℝ → H.E} (hu : FieldDispersed S ħ r u) {δ : ℝ} (hδ : 0 < δ) :
    let D (w : H.E) := ∑ i : Fin (wickVertexCubeDimension l), ‖fieldRemove S R
      (show Amplitude (wickVertexCubeModes C l i) from C.amplitude _) w‖
    ∀ᶠ t in cocompact ℝ, ∀ b : Space3, D (fieldLocalInput S ħ b (u t)) ≤ δ := by
  intro D
  let n : ℝ := Fintype.card (Fin (wickVertexCubeDimension l))
  let η := δ / (n + 1)
  have hn : 0 < n+1 := by dsimp only [n]; positivity
  have hη : 0 < η := div_pos hδ hn
  have he (i : Fin (wickVertexCubeDimension l)) : Amplitude (wickVertexCubeModes C l i) :=
    C.amplitude _
  have h := eventually_all.mpr (fun i => hu.2.2 (he i) R hR η hη)
  filter_upwards [h] with t ht b
  calc
    D (fieldLocalInput S ħ b (u t)) ≤ ∑ _i : Fin (wickVertexCubeDimension l), η :=
      Finset.sum_le_sum fun i _ => (ht i b).le
    _ = n * η := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
    _ ≤ δ := by
      rw [show n * η = (n*δ)/(n+1) by dsimp only [η]; ring]
      exact (div_le_iff₀ hn).mpr (by nlinarith)

private theorem fieldContactLimit_integral {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (a d : WickVertexCubeLabel N)
    {ħ : ℝ} (hħ : ħ ≠ 0) {r s R : ℕ} (hr : r ≤ R) (hs : s ≤ R)
    {u v z : ℝ → H.E} (hu : FieldDispersed S ħ r u) (hv : FieldDispersed S ħ s v)
    (hz : ∃ B : ℝ, ∀ t, ‖z t‖ ≤ B) {K : ℝ} (hK : 0 ≤ K) (E : ℝ → Space3 → ℂ) :
    let U := fieldLocalInput S ħ
    let A := fieldRemove S R (C.amplitude a)
    let B := fieldRemove S R (C.amplitude d)
    let D (w : H.E) := ∑ i : Fin (wickVertexCubeDimension l), ‖fieldRemove S R
      (show Amplitude (wickVertexCubeModes C l i) from C.amplitude _) w‖
    (∀ t b, ‖E t b‖ ≤ K * ‖A (U b (z t))‖ *
      (‖B (U b (u t))‖ * D (U b (v t)) + ‖B (U b (v t))‖ * D (U b (u t)))) →
    Tendsto (fun t => (∫ b, E t b) / ((2 * Real.pi)^3 : ℝ)) (cocompact ℝ) (𝓝 0) := by
  intro U A B D hE
  obtain ⟨C₁, hC₁, hL⟩ := fieldLocalInput_remove_memLp S hħ R (C.amplitude a)
    (fun i => ae_of_all _ fun k => wickVertexDyadic_modeSup C a k i)
  obtain ⟨C₂, hC₂, hB⟩ := fieldLocalInput_remove_memLp S hħ R (C.amplitude d)
    (fun i => ae_of_all _ fun k => wickVertexDyadic_modeSup C d k i)
  obtain ⟨Bu, hBu⟩ := hu.2.1
  obtain ⟨Bv, hBv⟩ := hv.2.1
  obtain ⟨Bz, hBz⟩ := hz
  have hBu₀ := (norm_nonneg _).trans (hBu 0)
  have hBv₀ := (norm_nonneg _).trans (hBv 0)
  have hBz₀ := (norm_nonneg _).trans (hBz 0)
  let P : ℝ := K * (C₁ * Bz) * (C₂ * Bu + C₂ * Bv)
  have hP : 0 < P + 1 := by dsimp only [P]; positivity
  have hLim : Tendsto (fun t => ∫ b, E t b) (cocompact ℝ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let δ := ε / (P+1)
    have hδ : 0 < δ := div_pos hε hP
    filter_upwards [fieldContactLimit_modes_small S C l hr hu hδ,
      fieldContactLimit_modes_small S C l hs hv hδ] with t htU htV
    rw [dist_zero_right]
    let X (w : H.E) (b : Space3) := ‖A (U b (z t))‖ * ‖B (U b w)‖
    have hInt (w : H.E) : Integrable (X w) := (hL (z t)).1.norm.integrable_mul (hB w).1.norm
    have hCross (w : H.E) {B₀ : ℝ} (hw : ‖w‖ ≤ B₀) :
        (∫ b, X w b) ≤ (C₁ * Bz) * (C₂ * B₀) :=
      (regularIntegralMul_le_sqrt (hL (z t)).1.norm (hB w).1.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans
        (mul_le_mul ((hL (z t)).2.trans (mul_le_mul_of_nonneg_left (hBz t) hC₁))
          ((hB w).2.trans (mul_le_mul_of_nonneg_left hw hC₂)) (Real.sqrt_nonneg _)
          (mul_nonneg hC₁ hBz₀))
    calc
      _ ≤ ∫ b, (K*δ) * (X (u t) b + X (v t) b) := by
        refine norm_integral_le_of_norm_le (((hInt (u t)).add (hInt (v t))).const_mul (K*δ))
          (ae_of_all _ fun b => (hE t b).trans ?_)
        calc
          _ ≤ K * ‖A (U b (z t))‖ * (‖B (U b (u t))‖ * δ + ‖B (U b (v t))‖ * δ) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left (htV b) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (htU b) (norm_nonneg _)))
              (mul_nonneg hK (norm_nonneg _))
          _ = _ := by dsimp only [X]; ring
      _ = (K*δ) * ((∫ b, X (u t) b) + (∫ b, X (v t) b)) := by
        rw [integral_const_mul, integral_add (hInt (u t)) (hInt (v t))]
      _ ≤ (K*δ) * ((C₁*Bz)*(C₂*Bu) + (C₁*Bz)*(C₂*Bv)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hCross (u t) (hBu t)) (hCross (v t) (hBv t)))
          (mul_nonneg hK hδ.le)
      _ = P * δ := by dsimp only [P]; ring
      _ < (P+1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε := by dsimp only [δ]; rw [mul_div_cancel₀ _ hP.ne']
  simpa only [zero_div] using hLim.div_const (((2 * Real.pi)^3 : ℝ) : ℂ)

private def fieldContactLimit_pointwise (R : ℕ) (A B T : Op H) (z u v : H.E) : ℂ :=
  let p (w x : H.E) := ⟪A w, T (B x)⟫_ℂ
  let J := fieldAttach S R
  p z (J v u) - p ((J v).adjoint z) u - p ((J u).adjoint z) v

private theorem fieldContactLimit_localize {N : ℕ} (C : WickVertexCubeFamily N)
    (a d : WickVertexCubeLabel N) {ħ : ℝ} (hħ : ħ ≠ 0) {r s R : ℕ}
    (hR : r+s ≤ R) (T : Op H) (q : H.E → H.E → ℂ)
    (u v z : H.E) (hu : u ∈ orderedLow S r) (hv : v ∈ orderedLow S s) :
    let U := fieldLocalInput S ħ
    let A := fieldRemove S R (C.amplitude a)
    let B := fieldRemove S R (C.amplitude d)
    let J := fieldAttach S R
    (∀ x y : H.E, y ∈ orderedLow S (r+s) →
      q x y = (∫ b, ⟪A (U b x), T (B (U b y))⟫_ℂ) / ((2 * Real.pi)^3 : ℝ)) →
    q z (J v u) - q ((J v).adjoint z) u - q ((J u).adjoint z) v =
      (∫ b, fieldContactLimit_pointwise S R A B T (U b z) (U b u) (U b v)) /
        ((2 * Real.pi)^3 : ℝ) := by
  intro U A B J hq
  let p (x y : H.E) (b : Space3) := ⟪A (U b x), T (B (U b y))⟫_ℂ
  have hInt (x y : H.E) : Integrable (p x y) := fieldLocalContact_integrable S C a d hħ R T x y
  have hJ : J v u ∈ orderedLow S (r+s) :=
    orderedLow_mono S (by omega : s+r ≤ r+s) (fieldAttach_low S hv hu (by omega : s+r ≤ R))
  have hU : u ∈ orderedLow S (r+s) := orderedLow_mono S (by omega) hu
  have hV : v ∈ orderedLow S (r+s) := orderedLow_mono S (by omega) hv
  rw [hq _ _ hJ, hq _ _ hU, hq _ _ hV, ← sub_div, ← sub_div]
  change ((∫ b, p z (J v u) b) - (∫ b, p ((J v).adjoint z) u b) -
    (∫ b, p ((J u).adjoint z) v b)) / _ = _
  rw [← integral_sub' (hInt z (J v u)) (hInt ((J v).adjoint z) u),
    ← integral_sub' ((hInt z (J v u)).sub (hInt ((J v).adjoint z) u)) (hInt ((J u).adjoint z) v)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  have hAttach : U b (J v u) = J (U b v) (U b u) :=
    fieldLocalInput_join S hħ b R R v u
  have hAdj (w : H.E) : U b ((J w).adjoint z) = (J (U b w)).adjoint (U b z) :=
    (fieldLocalInput_attach_adjoint S hħ b R w z).symm
  change p z (J v u) b - p ((J v).adjoint z) u b - p ((J u).adjoint z) v b = _
  simp only [p, fieldContactLimit_pointwise, hAttach, hAdj]
  rfl

/-- Both normalized cube contact defects tend to zero at the two time ends
on uniformly bounded finite-count inputs with uniformly decaying local removals. -/
theorem fieldContactLimit_tendsto {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {ħ : ℝ} (hħ : ħ ≠ 0) (cap : ℕ)
    (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0) {r s R : ℕ} (hR : r+s+2 ≤ R)
    {u v z : ℝ → H.E} (hu : FieldDispersed S ħ r u) (hv : FieldDispersed S ħ s v)
    (hz : ∃ B : ℝ, ∀ t, ‖z t‖ ≤ B) :
    let J := fieldAttach S R
    let d (w x : H.E) := ∑' m, wickVertexCubeTranslatedForm C l S ħ m cap F w x
    let dAdj (w x : H.E) := star (d x w)
    Tendsto (fun t => d (z t) (J (v t) (u t)) -
      d ((J (v t)).adjoint (z t)) (u t) - d ((J (u t)).adjoint (z t)) (v t))
      (cocompact ℝ) (𝓝 0) ∧
    Tendsto (fun t => dAdj (z t) (J (v t) (u t)) -
      dAdj ((J (v t)).adjoint (z t)) (u t) - dAdj ((J (u t)).adjoint (z t)) (v t))
      (cocompact ℝ) (𝓝 0) := by
  intro J d dAdj
  let U := fieldLocalInput S ħ
  let M := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
  let A (a : WickVertexCubeLabel N) := fieldRemove S R (C.amplitude a)
  let E (a g : WickVertexCubeLabel N) (T : Op H) (t : ℝ) (b : Space3) :=
    fieldContactLimit_pointwise S R (A a) (A g) T (U b (z t)) (U b (u t)) (U b (v t))
  have hLoc (a g : WickVertexCubeLabel N) (T : Op H) (q : H.E → H.E → ℂ)
      (hq : ∀ x y : H.E, y ∈ orderedLow S (r+s) →
        q x y = (∫ b, ⟪A a (U b x), T (A g (U b y))⟫_ℂ) / ((2 * Real.pi)^3 : ℝ)) :
      (fun t => q (z t) (J (v t) (u t)) -
        q ((J (v t)).adjoint (z t)) (u t) - q ((J (u t)).adjoint (z t)) (v t)) =
      fun t => (∫ b, E a g T t b) / ((2 * Real.pi)^3 : ℝ) := by
    funext t
    exact fieldContactLimit_localize S C a g hħ (by omega : r+s ≤ R) T q
      (u t) (v t) (z t) (hu.1 t) (hv.1 t) hq
  obtain ⟨K, hK, hBound⟩ := fieldLocalDefect_bound S C l cap F hF hR
  have hPoint (t : ℝ) (b : Space3) := hBound (U b (u t)) (U b (v t)) (U b (z t))
    (fieldLocalInput_low S hħ b (hu.1 t)) (fieldLocalInput_low S hħ b (hv.1 t))
  have hr : r ≤ R := by omega
  have hs : s ≤ R := by omega
  have hcut : r+s+1 ≤ R := by omega
  constructor
  · rw [hLoc (l 0) (l 2) M d (fun x y hy =>
      fieldLocalContact_sum S C l hħ cap F hF hcut x y hy)]
    exact fieldContactLimit_integral S C l (l 0) (l 2) hħ hr hs hu hv hz hK
      (E (l 0) (l 2) M) (fun t b => (hPoint t b).1)
  · rw [hLoc (l 2) (l 0) M.adjoint dAdj (fun x y hy =>
      fieldLocalContact_sum_adjoint S C l hħ cap F hF hcut x y hy)]
    exact fieldContactLimit_integral S C l (l 2) (l 0) hħ hr hs hu hv hz hK
      (E (l 2) (l 0) M.adjoint) (fun t b => (hPoint t b).2)

end QG.Scalar.Scattering
