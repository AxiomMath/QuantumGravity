import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingCoherent
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingTranslation

/-! Off-diagonal comparison with the surviving translation kept in the
anti-Wick kernel under the original spatial integral. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel BH Boson
open private regularSpatialPair_inner from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairing
open private regularPairScalarColumn_ae regularPairScalarColumn_norm from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairLeak
open private regularPairing_coherent_norm from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingCoherent

variable {H : Hilbert} {ι : Type*}

/-- Moving the surviving translations inside the middle preserves both
spatial error prices. The exact comparison uses the translated coherent
matrix element at each point of spatial integration. -/
theorem regularTransportedPair_coherent_compare (S : Sectors H) (h : ℝ) (hh : 0 < h)
    (M : Op H) (A B : H.E →L[ℂ] RegularSpatialColumn H)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (p q : Lp ℂ 2 (volume : Measure Space3)) {ε₁ ε₂ : ℝ}
    (ha : ‖A ((S.fock h).D f (S.fock h).o) -
      regularPairScalarColumn p ((S.fock h).D f (S.fock h).o)‖ ≤ ε₁)
    (hb : ‖B ((S.fock h).D g (S.fock h).o) -
      regularPairScalarColumn q ((S.fock h).D g (S.fock h).o)‖ ≤ ε₂) :
    let F := S.fock h
    let u := F.D f F.o
    let v := F.D g F.o
    let integrand := fun y : Space3 => conj (p y) * q y *
      ⟪F.D (DS.translate y f) F.o, M (F.D (DS.translate y g) F.o)⟫_ℂ
    Integrable integrand ∧
      ‖⟪u, regularTransportedPairOperator S h hh M A B v⟫_ℂ -
          ∫ y : Space3, integrand y‖ ≤
        ‖M‖ * (ε₁ * ‖q‖ + ‖p‖ * ε₂ + ε₁ * ε₂) := by
  intro F u v integrand
  let V := regularPairingSpaceLift S h hh
  let a₀ := V (regularPairScalarColumn p u)
  let b₀ := V (regularPairScalarColumn q v)
  let N := M.compLpL 2 (volume : Measure Space3)
  have hColumn (b : Lp ℂ 2 (volume : Measure Space3)) {z : Amp} (hz : Amplitude z) :
      V (regularPairScalarColumn b (F.D z F.o)) =ᵐ[volume] fun y => b y • F.D (DS.translate y z) F.o := by
    filter_upwards [regularPairingSpaceLift_ae S h hh (regularPairScalarColumn b (F.D z F.o)),
      regularPairScalarColumn_ae b (F.D z F.o)] with y h₁ h₂
    rw [show V (regularPairScalarColumn b (F.D z F.o)) y = _ from h₁,
      h₂, map_smul, regularPairingSpaceUnitary_coherent S h hh y hz]
  have hEntry : (fun y : Space3 => ⟪a₀ y, N b₀ y⟫_ℂ) =ᵐ[volume] integrand := by
    filter_upwards [hColumn p hf, hColumn q hg, M.coeFn_compLpL b₀] with y h₁ h₂ h₃
    change a₀ y = _ at h₁
    change b₀ y = _ at h₂
    change N b₀ y = _ at h₃
    rw [h₁, h₃, h₂, map_smul, inner_smul_left, inner_smul_right]
    dsimp only [integrand]
    ring
  refine ⟨(L2.integrable_inner a₀ (N b₀)).congr hEntry, ?_⟩
  have hIntegral : ⟪a₀, N b₀⟫_ℂ = ∫ y : Space3, integrand y := by
    rw [L2.inner_def]
    exact integral_congr_ae hEntry
  have ha' : ‖V (A u) - a₀‖ ≤ ε₁ := by
    change ‖V (A u) - V (regularPairScalarColumn p u)‖ ≤ ε₁
    rwa [← map_sub, V.norm_map]
  have hb' : ‖V (B v) - b₀‖ ≤ ε₂ := by
    change ‖V (B v) - V (regularPairScalarColumn q v)‖ ≤ ε₂
    rwa [← map_sub, V.norm_map]
  have hu : ‖u‖ = 1 := regularPairing_coherent_norm S h f
  have hv : ‖v‖ = 1 := regularPairing_coherent_norm S h g
  have hp : ‖a₀‖ ≤ ‖p‖ := by
    change ‖V (regularPairScalarColumn p u)‖ ≤ ‖p‖
    rw [V.norm_map]
    simpa only [hu, mul_one] using regularPairScalarColumn_norm p u
  have hq : ‖b₀‖ ≤ ‖q‖ := by
    change ‖V (regularPairScalarColumn q v)‖ ≤ ‖q‖
    rw [V.norm_map]
    simpa only [hv, mul_one] using regularPairScalarColumn_norm q v
  rw [regularTransportedPairOperator, regularSpatialPairOperator_entry, ← hIntegral]
  change ‖(∫ y : Space3, ⟪V (A u) y, M (V (B v) y)⟫_ℂ) - ⟪a₀, N b₀⟫_ℂ‖ ≤ _
  refine (regularSpatialPair_error M (V (A u)) (V (B v)) a₀ b₀ ha' hb').trans ?_
  have hε₁ := (norm_nonneg _).trans ha'
  have hε₂ := (norm_nonneg _).trans hb'
  gcongr

/-- The two actual wide-cut probe analyses with their original tail
threshold, arbitrary probe pairs and distinct coherent inputs. -/
theorem regularTransportedPair_coherent_wide (S : Sectors H) (c : Constants)
    (s : Schedule) (j : ℕ) (h : ℝ) (hh : 0 < h) (wide : Plateau) (probe : ι → Amp)
    (A : RegularCutPairAnalysis H ι) (hA : RegularCutPairRealizes S c s j wide probe A)
    (M : Op H) (i k l m : ι) (L : ℝ)
    (hs : ∀ i q p, q ∉ regularRemovalAnnulus c s j L → probe i q p = 0)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h₁ : MemLp (regularCoherentPairValue j (probe i) (probe k) f) 2 volume)
    (h₂ : MemLp (regularCoherentPairValue j (probe l) (probe m) g) 2 volume) :
    let D := (activeObservable c (s.band j) (r j)).spectral S
    let cap := wide.edge j - 2 * ((s.band j) ^ 2 / (r j) ^ 2)
    let F := S.fock h
    let u := F.D f F.o
    let v := F.D g F.o
    let value₁ := regularCoherentPairValue j (probe i) (probe k) f
    let value₂ := regularCoherentPairValue j (probe l) (probe m) g
    let p := h₁.toLp value₁
    let q := h₂.toLp value₂
    let ε₁ := (‖A i k‖ + ‖p‖) * Real.sqrt ((D.law u).real (Ioi cap))
    let ε₂ := (‖A l m‖ + ‖q‖) * Real.sqrt ((D.law v).real (Ioi cap))
    let integrand := fun y : Space3 => conj (value₁ y) * value₂ y *
      ⟪F.D (DS.translate y f) F.o, M (F.D (DS.translate y g) F.o)⟫_ℂ
    Integrable integrand ∧
      ‖⟪u, regularTransportedPairOperator S h hh M (A i k) (A l m) v⟫_ℂ -
          ∫ y : Space3, integrand y‖ ≤
        ‖M‖ * (ε₁ * ‖q‖ + ‖p‖ * ε₂ + ε₁ * ε₂) := by
  intro D cap F u v value₁ value₂ p q ε₁ ε₂ integrand
  have he₁ : ‖A i k u - regularPairScalarColumn p u‖ ≤ ε₁ :=
    regularCutPairAnalysis_coherent_wide_leak S c s j h wide probe A hA i k L (hs i) (hs k) hf h₁
  have he₂ : ‖A l m v - regularPairScalarColumn q v‖ ≤ ε₂ :=
    regularCutPairAnalysis_coherent_wide_leak S c s j h wide probe A hA l m L (hs l) (hs m) hg h₂
  obtain ⟨hi, hError⟩ := regularTransportedPair_coherent_compare S h hh M (A i k) (A l m) hf hg p q he₁ he₂
  have hEq : (fun y : Space3 => conj (p y) * q y *
      ⟪F.D (DS.translate y f) F.o, M (F.D (DS.translate y g) F.o)⟫_ℂ) =ᵐ[volume] integrand := by
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with y hy hz
    dsimp only [integrand]
    rw [show p y = value₁ y from hy, show q y = value₂ y from hz]
  exact ⟨hi.congr hEq, (integral_congr_ae hEq) ▸ hError⟩

end QG.Scalar.Fields
