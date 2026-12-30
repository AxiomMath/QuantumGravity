import QG.Scalar.Fields.Newton.Readings.NewtonReadWords
import QG.Scalar.Fields.Occupation.FockSector

/-! Exact joint Taylor multipliers on the displaced Fock wave. -/

noncomputable section

open MeasureTheory Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {E : Spectrum H} {d n : ℕ} (S : Sectors H) (U : Unitary H H)

local notation "EndE" => Module.End ℂ (movingEnergyCore E)

private theorem read_wave_sum {ι : Type} [Countable ι] (I : Finset ι)
    (T : ι → EndE) (v : movingEnergyCore E) (p : ι → Shell n → ℝ)
    (hT : ∀ i, ∀ᵐ k ∂volume, S.wave n (U (T i v).1) k =
      (p i k : ℂ) • S.wave n (U v.1) k) :
    ∀ᵐ k ∂volume, S.wave n (U ((∑ i ∈ I, T i) v).1) k =
      ((∑ i ∈ I, p i k : ℝ) : ℂ) • S.wave n (U v.1) k := by
  have he : U ((∑ i ∈ I, T i) v).1 = ∑ i ∈ I, U (T i v).1 := by
    rw [LinearMap.sum_apply]
    change U ((movingEnergyCore E).subtype (∑ i ∈ I, T i v)) = _
    rw [map_sum, map_sum]
    rfl
  rw [he]
  filter_upwards [wave_sum S I (fun i => U (T i v).1) n, ae_all_iff.mpr hT] with k hsum hk
  rw [hsum, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => hk i

variable {p : Shell n → Fin d → ℝ}

/-- The wave identity can be iterated on every tail of an ordered word
because the coordinate columns preserve the common core. -/
theorem newton_read_word_wave {T : Fin d → EndE}
    (hT : ∀ j (v : movingEnergyCore E), ∀ᵐ k ∂volume,
      S.wave n (U (T j v).1) k = (p k j : ℂ) • S.wave n (U v.1) k)
    {i : ℕ} (a : Fin i → Fin d) (v : movingEnergyCore E) :
    ∀ᵐ k ∂volume, S.wave n (U (newtonReadWord T a v).1) k =
      ((∏ j, p k (a j) : ℝ) : ℂ) • S.wave n (U v.1) k := by
  induction i with
  | zero => simp [newtonReadWord]
  | succ i ih =>
    let b : Fin i → Fin d := fun j => a j.succ
    filter_upwards [hT (a 0) (newtonReadWord T b v), ih b] with k hk hb
    rw [newtonReadWord, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      Complex.ofReal_mul, mul_smul]
    exact hk.trans (congrArg ((p k (a 0) : ℂ) • ·) hb)

/-- The polynomial is evaluated at the actual simultaneous readings,
without any commutation of unbounded operators on a larger domain. -/
theorem newton_read_polynomial_wave {T : Fin d → EndE}
    (hT : ∀ j (v : movingEnergyCore E), ∀ᵐ k ∂volume,
      S.wave n (U (T j v).1) k = (p k j : ℂ) • S.wave n (U v.1) k)
    (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (N : ℕ) (v : movingEnergyCore E) :
    ∀ᵐ k ∂volume, S.wave n (U (newtonReadPolynomial g x T N v).1) k =
      ((∑ i ∈ Finset.range (N+1),
        iteratedFDeriv ℝ i g x (fun _ => p k) / (i.factorial : ℝ) : ℝ) : ℂ) •
          S.wave n (U v.1) k := by
  refine read_wave_sum S U _ (newtonReadLayer g x T) v
    (fun i k => iteratedFDeriv ℝ i g x (fun _ => p k) / (i.factorial : ℝ)) ?_
  intro i
  simp_rw [newton_read_components]
  refine read_wave_sum S U _
    (fun a : Fin i → Fin d => (newtonReadCoefficient g x i a : ℂ) • newtonReadWord T a)
    v (fun a k => newtonReadCoefficient g x i a * ∏ j, p k (a j)) ?_
  intro a
  let z := (newtonReadCoefficient g x i a : ℂ)
  let w := (newtonReadWord T a v).1
  change ∀ᵐ k ∂volume, S.wave n (U (z • w)) k = _
  rw [map_smul]
  filter_upwards [S.wave_smul n z (U w), newton_read_word_wave S U hT a v] with k hk hw
  rw [hk, Pi.smul_apply, Complex.ofReal_mul, mul_smul]
  exact congrArg (z • ·) hw

end QG.Scalar.Fields
