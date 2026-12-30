import QG.ScalarModel.Shares
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The approximate pulse path with the frozen evolution included. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

/-- The conjugate phase multiplies the positive component of the pulse. -/
def stationPulsePrefix {H : Hilbert} (p q xp xm yp ym zp zm : H.E)
    (f a b d : ℂ) : H.E :=
  conj f • (p + a • xp + b • yp + d • zp) +
    (q - conj a • xm - conj b • ym + conj d • zm)

/-- Differentiate the pulse path with the frozen generator written using the exchange map. -/
theorem stationPulsePrefixDeriv {H : Hilbert} (F : Unitary H H)
    (p q xp xm yp ym zp zm : H.E)
    (hp : F p = p) (hq : F q = -q)
    (hxp : F xp = xp) (hxm : F xm = -xm)
    (hyp : F yp = yp) (hym : F ym = -ym)
    (hzp : F zp = zp) (hzm : F zm = -zm)
    (t h : ℝ) (f a b d : ℝ → ℂ)
    (hf : HasDerivAt f (2*Complex.I*(h:ℂ)*f t) t)
    (ha : HasDerivAt a (2*((t:ℂ)*(h:ℂ)*f t)) t)
    (hb : HasDerivAt b (2*(t:ℂ)*((t:ℂ)*(h:ℂ)*f t)) t)
    (hd : HasDerivAt d (2*Complex.I*(t:ℂ)^2*(h:ℂ)-
      2*((t:ℂ)*(h:ℂ)*f t)*conj (a t)) t) :
    let v := fun s => stationPulsePrefix (H := H) p q xp xm yp ym zp zm (f s) (a s) (b s) (d s)
    let l := 2*(t:ℂ)*f t
    let m := 2*(t:ℂ)^2*f t
    let n := 2*Complex.I*(t:ℂ)^2 - l*conj (a t)
    HasDerivAt v ((-Complex.I*(h:ℂ)) • (v t + F (v t)) +
      (h:ℂ) • (conj (f t) • (l • xp + m • yp + n • zp) +
        (-(conj l • xm) - conj m • ym + conj n • zm))) t := by
  intro v l m n
  let plus (s : ℝ) := p + a s • xp + b s • yp + d s • zp
  let minus (s : ℝ) := q - conj (a s) • xm - conj (b s) • ym + conj (d s) • zm
  have hPlusEigen : F (plus t) = plus t := by
    simp only [plus, map_add, map_smul, hp, hxp, hyp, hzp]
  have hMinusEigen : F (minus t) = -minus t := by
    simp only [minus, map_add, map_sub, map_smul, hq, hxm, hym, hzm, smul_neg]
    abel
  have hEven : v t + F (v t) = (2 : ℂ) • (conj (f t) • plus t) := by
    change (conj (f t) • plus t + minus t) + F (conj (f t) • plus t + minus t) = _
    rw [map_add, map_smul, hPlusEigen, hMinusEigen, two_smul]
    abel
  have hfRate : conj (2*Complex.I*(h:ℂ)*f t) = (-Complex.I*(h:ℂ)) * (2 * conj (f t)) := by
    simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hfConj : HasDerivAt (fun s => conj (f s))
      ((-Complex.I*(h:ℂ)) * (2 * conj (f t))) t := by
    rw [← hfRate]
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
  have ha' : HasDerivAt a ((h:ℂ)*l) t := by
    convert ha using 1
    dsimp [l]
    ring
  have hb' : HasDerivAt b ((h:ℂ)*m) t := by
    convert hb using 1
    dsimp [m]
    ring
  have hd' : HasDerivAt d ((h:ℂ)*n) t := by
    convert hd using 1
    dsimp [n, l]
    ring
  have conjDeriv {g : ℝ → ℂ} {w : ℂ} (hg : HasDerivAt g ((h:ℂ)*w) t) :
      HasDerivAt (fun s => conj (g s)) ((h:ℂ)*conj w) t := by
    have hgConj : HasDerivAt (fun s => conj (g s)) (conj ((h:ℂ)*w)) t :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg
    simpa only [map_mul, Complex.conj_ofReal] using hgConj
  have hPlus : HasDerivAt plus ((h:ℂ) • (l • xp + m • yp + n • zp)) t := by
    simp only [smul_add, smul_smul]
    exact (((ha'.smul_const xp).const_add p).add (hb'.smul_const yp)).add (hd'.smul_const zp)
  have hMinus : HasDerivAt minus ((h:ℂ) • (-(conj l • xm) - conj m • ym + conj n • zm)) t := by
    simp only [smul_add, smul_sub, smul_neg, smul_smul]
    exact ((((conjDeriv ha').smul_const xm).const_sub q).sub
      ((conjDeriv hb').smul_const ym)).add ((conjDeriv hd').smul_const zm)
  rw [hEven]
  change HasDerivAt (fun s => conj (f s) • plus s + minus s) _ t
  convert (hfConj.smul hPlus).add hMinus using 1
  rw [smul_add (h:ℂ) (conj (f t) • (l • xp + m • yp + n • zp)),
    smul_comm (h:ℂ) (conj (f t))]
  simp only [smul_smul]
  abel

end QG.Scalar.Measurements.Stations
