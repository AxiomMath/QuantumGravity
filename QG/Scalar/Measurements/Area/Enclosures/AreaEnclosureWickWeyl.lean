import QG.Boson.Removal.Modes
import QG.Boson.Coordinates
import QG.Boson.Products

/-! Finite Weyl sums and their ordinary occupation coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace QG.Scalar.Laboratory
open ScalarModel Boson Boson.Removal

variable {H : Hilbert} {hbar : ℝ} {ι : Type*}

/-- The normalized displacement (e^{\langle f,f\rangle/2}D(f)), with
(f) already in displacement coordinates. -/
def enclosureWeyl (F : Fock H hbar) (f : Amp) : H.E →ₗ[ℂ] H.E :=
  Complex.exp (pairAmp f f / 2) • (F.D f).toLinearMap

def enclosureWeylAdjoint (F : Fock H hbar) (f : Amp) : H.E →ₗ[ℂ] H.E :=
  Complex.exp (pairAmp f f / 2) • (F.D f).symm.toLinearMap

theorem enclosureWeyl_vacuum (F : Fock H hbar) {f : Amp} (hf : Amplitude f) :
    enclosureWeyl F f F.o = F.expVec f := by
  change Complex.exp (pairAmp f f / 2) • F.D f (F.expVec 0) = _
  rw [F.ordinary f 0 hf zero_amplitude, add_zero]
  have hzero : pairAmp f 0 = 0 := by simp [pairAmp]
  rw [hzero, sub_zero, smul_smul, ← Complex.exp_add,
    show pairAmp f f / 2 + -pairAmp f f / 2 = 0 by ring, Complex.exp_zero, one_smul]

theorem enclosureWeylAdjoint_inner (F : Fock H hbar) (f : Amp) (x y : H.E) :
    ⟪enclosureWeyl F f x, y⟫_ℂ = ⟪x, enclosureWeylAdjoint F f y⟫_ℂ := by
  change ⟪Complex.exp (pairAmp f f / 2) • F.D f x, y⟫_ℂ =
    ⟪x, Complex.exp (pairAmp f f / 2) • (F.D f).symm y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, ← Complex.exp_conj, show conj (pairAmp f f / 2) = pairAmp f f / 2 by
    rw [map_div₀, pair_conj, map_ofNat]]
  rw [← (F.D f).inner_map_map x ((F.D f).symm y), LinearIsometryEquiv.apply_symm_apply]

theorem enclosureWeylAdjoint_exp (F : Fock H hbar) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    enclosureWeylAdjoint F f (F.expVec g) =
      Complex.exp (pairAmp f g) • F.expVec (g - f) := by
  apply (F.D f).injective
  change F.D f (Complex.exp (pairAmp f f / 2) • (F.D f).symm (F.expVec g)) = _
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply, map_smul,
    show F.D f (F.expVec (g - f)) =
      Complex.exp (-pairAmp f f / 2 - pairAmp f (g - f)) • F.expVec (f + (g - f)) from
        F.ordinary f (g - f) hf (by rw [sub_eq_add_neg]; exact amplitude_add hg (amplitude_neg hf)),
    show f + (g - f) = g by abel, smul_smul, ← Complex.exp_add]
  have hp : pairAmp f (g - f) = pairAmp f g - pairAmp f f := by
    rw [sub_eq_add_neg, pair_add_right hg (amplitude_neg hf) hf,
      show pairAmp f (-f) = -pairAmp f f by simpa using pair_smul_right (-1) f f]
    rfl
  rw [hp, show pairAmp f g + (-pairAmp f f / 2 - (pairAmp f g - pairAmp f f)) =
    pairAmp f f / 2 by ring]

/-- The literal (B^*B\Omega) column for a finite sum of the installed Weyls. -/
theorem enclosureWeyl_sum_adjoint_vacuum (F : Fock H hbar) (s : Finset ι)
    (c : ι → ℂ) (f : ι → Amp) (hf : ∀ i ∈ s, Amplitude (f i)) :
    (∑ i ∈ s, conj (c i) • enclosureWeylAdjoint F (f i))
        ((∑ j ∈ s, c j • enclosureWeyl F (f j)) F.o) =
      ∑ i ∈ s, ∑ j ∈ s, (conj (c i) * c j * Complex.exp (pairAmp (f i) (f j))) •
        F.expVec (f j - f i) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, enclosureWeyl_vacuum F (hf j hj), enclosureWeylAdjoint_exp F (hf i hi) (hf j hj)]
  simp only [smul_smul, mul_assoc]

private def enclosureFockSectors (F : Fock H hbar) : Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

private theorem enclosureExpSum_wave (F : Fock H hbar) (s : Finset ι)
    (c : ι → ℂ) (f : ι → Amp) (hf : ∀ i ∈ s, Amplitude (f i)) (n : ℕ) :
    F.wave n (∑ i ∈ s, c i • F.expVec (f i)) =ᵐ[volume]
      ∑ i ∈ s, c i • exponentialSector (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa [enclosureFockSectors] using (enclosureFockSectors F).wave_smul n (0 : ℂ) (F.expVec 0)
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have ha := (enclosureFockSectors F).wave_add n (c i • F.expVec (f i))
        (∑ j ∈ s, c j • F.expVec (f j))
      have hc := (enclosureFockSectors F).wave_smul n (c i) (F.expVec (f i))
      change F.wave n (_ + _) =ᵐ[volume] F.wave n _ + F.wave n _ at ha
      change F.wave n (_ • _) =ᵐ[volume] c i • F.wave n _ at hc
      filter_upwards [ha, hc, F.exponential (f i) (hf i (Finset.mem_insert_self _ _)) n,
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)] with k hka hkc hki hks
      simpa only [Pi.add_apply, Pi.smul_apply, hkc, hki, hks] using hka

theorem enclosureWeyl_sum_wave (F : Fock H hbar) (s : Finset ι)
    (c : ι → ℂ) (f : ι → Amp) (hf : ∀ i ∈ s, Amplitude (f i)) (n : ℕ) :
    F.wave n ((∑ j ∈ s, c j • enclosureWeyl F (f j)) F.o) =ᵐ[volume]
      ∑ j ∈ s, c j • exponentialSector (f j) n := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  have he : (∑ j ∈ s, c j • enclosureWeyl F (f j) F.o) =
      ∑ j ∈ s, c j • F.expVec (f j) :=
    Finset.sum_congr rfl fun i hi => by rw [enclosureWeyl_vacuum F (hf i hi)]
  rw [he]
  exact enclosureExpSum_wave F s c f hf n

end QG.Scalar.Laboratory
