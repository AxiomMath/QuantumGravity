import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedCuts
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

/-! Conjugate reflection of the marked filling and its Cartesian moments. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.PrivateMarkedMate

open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.BodyPlacement (Supported RotationSinglet bandLegs bandMomentum)
open private frequency_neg bandSum_neg from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
open private shell_neg_measurePreserving physical_momentum_neg from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

variable {radius : Radius} {c : Constants}

private theorem bandMomentum_neg {n : ℕ} (k : Shell n) (I : Set ℝ) :
    bandMomentum c (-k) I = -bandMomentum c k I := by
  simp only [bandMomentum, bandLegs, Pi.neg_apply, frequency_neg, Finset.sum_neg_distrib, smul_neg]

private theorem conclusions_mate (p : Body.Calibration radius) (a : Cell) (C τ : ℝ)
    {n : ℕ} (k : Shell n) (σ : Spins n) :
    PrivateMarkedShell.conclusions p c a C τ (-k) σ ↔
      PrivateMarkedShell.conclusions p c a.mate C τ k σ := by
  have hmid : a.mate.mid = a.mid := rfl
  have hscale : a.mate.scale = a.scale := rfl
  simp only [PrivateMarkedShell.conclusions, PrivateScaleApart.pattern, PrivateMesh.price,
    MovingFilling.target, hmid, hscale, bandSum_neg, bandMomentum_neg, physical_momentum_neg,
    Body.energy, Pi.neg_apply, frequency_neg, norm_neg]

/-- The physical mate reflects a marked filling wave into the opposite cell. -/
theorem supported_mate (p : Body.Calibration radius) (x : Realized c) (a : Cell) {C τ : ℝ}
    {v : x.H.E}
    (h : Supported x v (fun _ k σ => PrivateMarkedShell.conclusions p c a C τ k σ)) :
    Supported x (x.θ.boundary.symmetry.mate v)
      (fun _ k σ => PrivateMarkedShell.conclusions p c a.mate C τ k σ) := by
  intro n
  filter_upwards [vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n,
    (shell_neg_measurePreserving n).quasiMeasurePreserving.ae (h n)] with k hw hk σ hn
  apply (conclusions_mate p a C τ k σ).mp
  apply hk σ
  intro hz
  apply hn
  rw [hw, QG.Boson.mateSector, hz, map_zero]

/-- The actual Fock mate preserves the rest-Lorentz singlet property. -/
theorem rotationSinglet_mate (x : Realized c) {v : x.H.E} (h : RotationSinglet x v) :
    RotationSinglet x (x.θ.boundary.symmetry.mate v) := by
  intro A hA
  rw [← BindingSourceMate.rotation x A hA v, h A hA]

private theorem conj_product_neg {d : ℕ} (β : PrivateTaylor.Moment d) (q : Space3) :
    conj (∏ i, (((-q) (β.2 i)) : ℂ)) = (-1 : ℂ) ^ β.1.val * ∏ i, (q (β.2 i) : ℂ) := by
  calc
    _ = ∏ i, (-1 : ℂ) * (q (β.2 i) : ℂ) := by
      simp only [map_prod, PiLp.neg_apply, Complex.ofReal_neg, map_neg, Complex.conj_ofReal,
        neg_one_mul]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- In the conjugate-reflected monomial wave, each momentum leg contributes one minus sign. -/
theorem mate_monomial_wave (p : Body.Calibration radius) (x : Realized c) (a : Cell) {C τ : ℝ}
    {v : x.H.E}
    (h : Supported x v (fun _ k σ => PrivateMarkedShell.conclusions p c a C τ k σ))
    {d : ℕ} (β : PrivateTaylor.Moment d) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ : Spins n,
      x.F.wave n (x.θ.boundary.symmetry.mate
          (PrivateTaylor.monomial x (C * a.scale ^ (-1 + 2 * τ)) β v)) k σ =
        ((-1 : ℂ) ^ β.1.val * ∏ i, ((Body.momentum c k) (β.2 i) : ℂ)) *
          conj (x.F.wave n v (-k) σ) := by
  let L := C * a.scale ^ (-1 + 2 * τ)
  filter_upwards [vacancyFock_wave_mate x.F x.θ.boundary.symmetry
      (PrivateTaylor.monomial x L β v) n,
    (shell_neg_measurePreserving n).quasiMeasurePreserving.ae
      (PrivateMarkedCuts.monomial_wave p x a h β n)] with k hw hk σ
  change ∀ σ : Spins n, x.F.wave n (PrivateTaylor.monomial x L β v) (-k) σ =
    (∏ i, ((Body.momentum c (-k)) (β.2 i) : ℂ)) * x.F.wave n v (-k) σ at hk
  change x.F.wave n (x.θ.boundary.symmetry.mate (PrivateTaylor.monomial x L β v)) k σ = _
  rw [hw, QG.Boson.mateSector, hk σ, map_mul, physical_momentum_neg, conj_product_neg]

private theorem conj_symbol_neg {d : ℕ} (L : ℝ) (β : PrivateTaylor.Moment d) (q : Space3) :
    conj (PrivateTaylor.monomialSymbol L β (-q)) =
      (-1 : ℂ) ^ β.1.val * PrivateTaylor.monomialSymbol L β q := by
  have hmem : -q ∈ PrivateTaylor.ball L ↔ q ∈ PrivateTaylor.ball L := by
    simp only [PrivateTaylor.ball, mem_ofPred_eq, norm_neg]
  by_cases hq : q ∈ PrivateTaylor.ball L
  · rw [PrivateTaylor.monomialSymbol, ite_eq_left (hmem.mpr hq),
      PrivateTaylor.monomialSymbol, ite_eq_left hq, conj_product_neg]
  · simp only [PrivateTaylor.monomialSymbol, hq, hmem, ite_false, map_zero, mul_zero]

/-- On the whole physical Fock space, conjugate reflection commutes with a
ball-truncated Cartesian monomial up to its degree sign. -/
theorem monomial_mate (x : Realized c) (L : ℝ) {d : ℕ} (β : PrivateTaylor.Moment d)
    (v : x.H.E) :
    PrivateTaylor.monomial x L β (x.θ.boundary.symmetry.mate v) =
      ((-1 : ℂ) ^ β.1.val) • x.θ.boundary.symmetry.mate (PrivateTaylor.monomial x L β v) := by
  let D := x.θ.boundary.symmetry
  let M := PrivateTaylor.monomial x L β
  let s : ℂ := (-1 : ℂ) ^ β.1.val
  have hs : s * s = 1 := by dsimp only [s]; rw [← mul_pow]; norm_num
  apply (RowTableSpectrum.sectors x).ext
  intro n
  have hw := ((RowTableSpectrum.sectors x).wave_smul n s (D.mate (M v)))
  change x.F.wave n (s • D.mate (M v)) =ᵐ[volume] s • x.F.wave n (D.mate (M v)) at hw
  filter_upwards [hw, PrivateTaylor.monomial_wave x L β n (D.mate v),
    vacancyFock_wave_mate x.F D v n,
    (vacancyFock_wave_mate x.F D (M v) n).trans
      (QG.Boson.mateSector_congr (PrivateTaylor.monomial_wave x L β n v))] with k h₁ h₂ h₃ h₄
  change x.F.wave n (M (D.mate v)) k = x.F.wave n (s • D.mate (M v)) k
  change x.F.wave n (M (D.mate v)) k =
    PrivateTaylor.monomialSymbol L β (Body.momentum c k) • x.F.wave n (D.mate v) k at h₂
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄]
  funext σ
  simp only [QG.Boson.mateSector, Pi.smul_apply, smul_eq_mul, map_mul, physical_momentum_neg,
    conj_symbol_neg]
  change _ = s * ((s * PrivateTaylor.monomialSymbol L β (Body.momentum c k)) *
    conj (x.F.wave n v (-k) σ))
  rw [← mul_assoc, ← mul_assoc, hs, one_mul]

end QG.Scalar.Binding.PrivateMarkedMate
