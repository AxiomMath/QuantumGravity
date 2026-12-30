import QG.Scalar.Integration.ClockCoordinates.RegisteredLineTripleMix
import QG.Spectral.Forms

/-! Transport the full weighted selector through a rest rotation.
The input is in the finite count cut, with unrestricted energy. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH QG.Scalar.Binding Fields Scattering BindingSourceRotation
open private lineGuard_rounded_isometry from QG.Scalar.Integration.ClockLines.RegisteredLineGuardMotion

set_option autoImplicit false

theorem lineSelector_rotation_mean {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (g : Guard.Cut x s J) (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (N : ℕ) (v : x.H.E) (hN : x.F.number.P (Set.Iic (N : ℝ)) v = v) :
    rawMean g.M ((RadialMotion.rotate A hA).act x v) = rawMean g.M v := by
  let M := RadialMotion.rotate A hA
  let R := (vacancyLorentzRotation A hA).val
  obtain ⟨μ, hμ, rows⟩ := g.separated.2
  obtain ⟨y, hy, sum⟩ := rows N v hN
  obtain ⟨z, hz, moved⟩ := rows N (M.act x v) (M.count hN)
  have hout : z = M.act x y := by
    apply wave_extensionality x.F
    intro n
    let e := vacancyShellIsometry R.symm n
    have he := vacancyShellIsometry_measurePreserving R.symm n
    have mix := ae_all_iff.mpr fun j => lineTriple_boost x μ hμ A hA j n v
    filter_upwards [moved n, mix, he.quasiMeasurePreserving.ae (sum n), wave_boost_rest x.F A hA n y] with k hk hm hu hw
    funext σ
    change x.F.wave n z k σ = x.F.wave n (x.F.boost A y) k σ
    rw [hw σ]
    apply (hk σ).unique
    have eq : Guard.A c (e k) = Guard.A c k := lineGuard_rounded_isometry c R.symm k
    have hs := hasSum_sum (s := Finset.univ) fun τ _ =>
      (hu τ).mul_left (spinWeight R σ τ)
    refine hs.congr_fun fun j => ?_
    have ht : Guard.triples c μ j (x.F.wave n (M.act x v)) k =
        spinMix R (Guard.triples c μ j (x.F.wave n v) (e k)) := hm j
    dsimp only [e] at eq ht
    simp only [ht, spinMix, eq, Finset.mul_sum, mul_left_comm]
  calc
    rawMean g.M (M.act x v) = (⟪M.act x v, z⟫_ℂ).re := (QG.Spectral.operatorPair hz).symm
    _ = (⟪v, y⟫_ℂ).re := by rw [hout, M.inner_act]; rfl
    _ = rawMean g.M v := QG.Spectral.operatorPair hy

end QG.Scalar.Integration.RegisteredClockBlocks
