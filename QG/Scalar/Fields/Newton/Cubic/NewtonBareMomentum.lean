import QG.Boson.LabelBounds
import QG.Geometry.Hamiltonian.QuadraticForce

/-! The momentum-weighted bare amplitude pairing equals the translation charge. -/

noncomputable section

open scoped LineDeriv

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.Labels QG.Geometry

set_option autoImplicit false

/-- The real part of the bare amplitude pairing with the momentum multiplier
recovers the signed classical spatial momentum. -/
theorem newton_bare_momentum (c : Constants) (z : Label) (j : Fin 3) :
    (pairAmp (amplitude c.hbar z)
      (weightAmp (fun k : Space3 => c.hbar * k j) (amplitude c.hbar z))).re =
      momentum3 z j := by
  let dz : Label := (sliceD j z.1, sliceD j z.2)
  have hFourier (s : Slice) (k : Space3) (a : Component) :
      fourierSlice (sliceD j s) k a = Complex.I * (k j : ℂ) * fourierSlice s k a := by
    have hComponent : sliceComponent a (sliceD j s) = ∂_{axis j} (sliceComponent a s) := by
      cases a <;> rfl
    rw [fourierSlice_component, fourierSlice_component, hComponent, transformSchwartz_lineDeriv]
  have hDerivative (k : Space3) (a : Component) :
      amplitude c.hbar dz k a = (Complex.I * (k j : ℂ)) * amplitude c.hbar z k a := by
    simp only [amplitude, dz, hFourier, div_eq_mul_inv]
    ring
  have hWeight :
      weightAmp (fun k : Space3 => c.hbar * k j) (amplitude c.hbar z) =
        (-Complex.I * (c.hbar : ℂ)) • amplitude c.hbar dz := by
    funext k a
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, hDerivative, Complex.ofReal_mul]
    rw [← mul_assoc (-Complex.I * (c.hbar : ℂ))]
    congr 1
    calc
      (c.hbar : ℂ) * (k j : ℂ) =
          (-Complex.I * Complex.I) * ((c.hbar : ℂ) * (k j : ℂ)) := by
        simp [Complex.I_mul_I]
      _ = (-Complex.I * (c.hbar : ℂ)) * (Complex.I * (k j : ℂ)) := by ring
  rw [hWeight, pair_smul_right]
  calc
    _ = c.hbar * (pairAmp (amplitude c.hbar z) (amplitude c.hbar dz)).im := by
      simp [Complex.mul_re, Complex.mul_im]
    _ = sigma z dz / 2 := by
      rw [amplitude_sigma c.quantum]
      ring
    _ = momentum3 z j := by
      change (flat z.1 (sliceD j z.2) - flat z.2 (sliceD j z.1)) / 2 = _
      rw [flat_ibp, momentum_flat]
      have hSymm : flat (sliceD j z.1) z.2 = flat z.2 (sliceD j z.1) := by
        rw [Approximation.flat_eq_inner, Approximation.flat_eq_inner, real_inner_comm]
      rw [hSymm]
      ring

end QG.Scalar.Fields
