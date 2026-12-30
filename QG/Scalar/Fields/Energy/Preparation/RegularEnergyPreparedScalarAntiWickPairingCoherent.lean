import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairing
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairValue
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWick

/-! Two normalized coherent inputs, with their actual wide-cut spatial
pair columns and the normalized off-diagonal anti-Wick middle. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel BH Boson
open QG.Scalar.Geometry.NativeAntiWickCoherent
open private regularPairScalarColumn_norm from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairLeak

variable {H : Hilbert} {ι : Type*}

private theorem regularPairing_coherent_eq (S : Sectors H) (h : ℝ) {f : Amp} (hf : Amplitude f) :
    (S.fock h).D f (S.fock h).o = Complex.exp (-pairAmp f f / 2) • (S.fock h).expVec f := by
  rw [Fock.o, (S.fock h).ordinary f 0 hf zero_amplitude,
    show pairAmp f 0 = 0 by simp [pairAmp], sub_zero, add_zero]

private theorem regularPairing_coherent_norm (S : Sectors H) (h : ℝ) (f : Amp) :
    ‖(S.fock h).D f (S.fock h).o‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact S.vac_norm

/-- The genuine off-diagonal coherent matrix element of the specified
middle. The spectator factor and the two vacuum normalizers are retained. -/
theorem regularCoherentIntegral_cross_entry (S : Sectors H) (P : DS.Modes)
    (scale : ℝ) (b : MeshSpace P → ℝ)
    (hb : Integrable (regularCoherentWeight P scale (regularFitLocalSymbol P scale b)))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let F := S.fock 1
    let M := regularCoherentIntegral S P _ hb
    let U := F.D f F.o
    let V := F.D g F.o
    ⟪U, M V⟫_ℂ =
      Complex.exp (-pairAmp f f / 2 - pairAmp g g / 2 + pairAmp f (g - P.project g)) *
        ∫ z : MeshSpace P,
          (regularFitLocalSymbol P scale b (scale⁻¹ • z) : ℂ) *
            Complex.exp (pairAmp f (P.vector z) + pairAmp (P.vector z) g - (‖z‖ ^ 2 : ℝ)) /
              (Real.pi : ℂ) ^ P.d := by
  intro F M U V
  have hEntry := (regularCoherentIntegral_antiWick S P scale b hb).2 f g hf hg
  have hz : conj (Complex.exp (-pairAmp f f / 2)) = Complex.exp (-pairAmp f f / 2) := by
    rw [← Complex.exp_conj, map_div₀, map_neg, pair_conj, map_ofNat]
  change ⟪(S.fock 1).D f (S.fock 1).o, M ((S.fock 1).D g (S.fock 1).o)⟫_ℂ = _
  rw [regularPairing_coherent_eq S 1 hf, regularPairing_coherent_eq S 1 hg,
    map_smul, inner_smul_left, inner_smul_right, hz]
  have hGaussian : ⟪F.expVec f, M (F.expVec g)⟫_ℂ =
      Complex.exp (pairAmp f (g - P.project g)) *
        ∫ z : MeshSpace P,
          (regularFitLocalSymbol P scale b (scale⁻¹ • z) : ℂ) *
            Complex.exp (pairAmp f (P.vector z) + pairAmp (P.vector z) g - (‖z‖ ^ 2 : ℝ)) /
              (Real.pi : ℂ) ^ P.d := by
    simpa only [label_vector, regularFitLocalSymbol, inv_pow] using hEntry.2
  rw [hGaussian, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

/-- The uncut scalar-profile pairing with both literal divided probes on
each side, integrated in the original spatial Lebesgue measure. -/
theorem regularSpatialPair_coherent_scalar (M : Op H) (j : ℕ)
    (u v : H.E) {a b c d f g : Amp}
    (ha : Amplitude a) (hb : Amplitude b) (hc : Amplitude c) (hd : Amplitude d)
    (hf : Amplitude f) (hg : Amplitude g)
    (h₁ : MemLp (regularCoherentPairValue j a b f) 2 volume)
    (h₂ : MemLp (regularCoherentPairValue j c d g) 2 volume) :
    let p := h₁.toLp (regularCoherentPairValue j a b f)
    let q := h₂.toLp (regularCoherentPairValue j c d g)
    ⟪regularPairScalarColumn p u, M.compLpL 2 volume (regularPairScalarColumn q v)⟫_ℂ =
      (∫ y : Space3,
        conj ((pairAmp (DS.translate (-y) a) f / (r j : ℂ)) *
          (pairAmp (DS.translate (-y) b) f / (r j : ℂ))) *
        ((pairAmp (DS.translate (-y) c) g / (r j : ℂ)) *
          (pairAmp (DS.translate (-y) d) g / (r j : ℂ)))) * ⟪u, M v⟫_ℂ := by
  intro p q
  rw [regularSpatialPair_scalar]
  congr 1
  apply integral_congr_ae
  filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with y hy hz
  rw [show p y = _ from hy, show q y = _ from hz,
    regularCoherentPairValue_eq_pairAmp j ha hb hf y, regularCoherentPairValue_eq_pairAmp j hc hd hg y]

/-- Comparison for distinct wide-cut probe pairs and distinct coherent
inputs. Both mixed terms and the product of the tail errors are retained. -/
theorem regularSpatialPair_coherent_wide (S : Sectors H) (c : Constants)
    (s : Schedule) (j : ℕ) (h : ℝ) (wide : Plateau) (probe : ι → Amp)
    (A : RegularCutPairAnalysis H ι) (hA : RegularCutPairRealizes S c s j wide probe A)
    (M : Op H) (i k l m : ι) (L : ℝ)
    (hs : ∀ i q p, q ∉ regularRemovalAnnulus c s j L → probe i q p = 0)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h₁ : MemLp (regularCoherentPairValue j (probe i) (probe k) f) 2 volume)
    (h₂ : MemLp (regularCoherentPairValue j (probe l) (probe m) g) 2 volume) :
    let D := (activeObservable c (s.band j) (r j)).spectral S
    let cap := wide.edge j - 2 * ((s.band j) ^ 2 / (r j) ^ 2)
    let u := (S.fock h).D f (S.fock h).o
    let v := (S.fock h).D g (S.fock h).o
    let value₁ := regularCoherentPairValue j (probe i) (probe k) f
    let value₂ := regularCoherentPairValue j (probe l) (probe m) g
    let p := h₁.toLp value₁
    let q := h₂.toLp value₂
    let ε₁ := (‖A i k‖ + ‖p‖) * Real.sqrt ((D.law u).real (Ioi cap))
    let ε₂ := (‖A l m‖ + ‖q‖) * Real.sqrt ((D.law v).real (Ioi cap))
    ‖⟪u, regularSpatialPairOperator M (A i k) (A l m) v⟫_ℂ -
        (∫ y : Space3, conj (value₁ y) * value₂ y) * ⟪u, M v⟫_ℂ‖ ≤
      ‖M‖ * (ε₁ * ‖q‖ + ‖p‖ * ε₂ + ε₁ * ε₂) := by
  intro D cap u v value₁ value₂ p q ε₁ ε₂
  let a₀ := regularPairScalarColumn p u
  let b₀ := regularPairScalarColumn q v
  have he₁ : ‖A i k u - a₀‖ ≤ ε₁ :=
    regularCutPairAnalysis_coherent_wide_leak S c s j h wide probe A hA i k L (hs i) (hs k) hf h₁
  have he₂ : ‖A l m v - b₀‖ ≤ ε₂ :=
    regularCutPairAnalysis_coherent_wide_leak S c s j h wide probe A hA l m L (hs l) (hs m) hg h₂
  have hu : ‖u‖ = 1 := regularPairing_coherent_norm S h f
  have hv : ‖v‖ = 1 := regularPairing_coherent_norm S h g
  have hp : ‖a₀‖ ≤ ‖p‖ := by
    simpa only [hu, mul_one] using regularPairScalarColumn_norm p u
  have hq : ‖b₀‖ ≤ ‖q‖ := by
    simpa only [hv, mul_one] using regularPairScalarColumn_norm q v
  have hi : (∫ y : Space3, conj (p y) * q y) = ∫ y : Space3, conj (value₁ y) * value₂ y := by
    apply integral_congr_ae
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with y hy hz
    rw [show p y = value₁ y from hy, show q y = value₂ y from hz]
  have hscalar : ⟪a₀, M.compLpL 2 volume b₀⟫_ℂ =
      (∫ y : Space3, conj (value₁ y) * value₂ y) * ⟪u, M v⟫_ℂ := by
    simpa only [hi] using regularSpatialPair_scalar M u v p q
  rw [regularSpatialPairOperator_entry, ← hscalar]
  refine (regularSpatialPair_error M (A i k u) (A l m v) a₀ b₀ he₁ he₂).trans ?_
  have hε₁ := (norm_nonneg _).trans he₁
  have hε₂ := (norm_nonneg _).trans he₂
  gcongr

end QG.Scalar.Fields
