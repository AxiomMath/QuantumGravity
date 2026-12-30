import QG.Scalar.Dynamics.Einstein.Fluctuations.RegularChange
import QG.Scalar.Dynamics.Einstein.Fluctuations.ShearRay

/-! The exact kick label on a cubic path of incident amplitudes. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- On a cubic amplitude path the quadratic centre has explicit linear and
quadratic coefficients and an exact cubic remainder. -/
theorem kick_label_polynomial {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l)
    {f d e z : Amp} (hf : Amplitude f) (hd : Amplitude d) (he : Amplitude e)
    (hz : Amplitude z) (t : ℝ) :
    let C := responseLargeKickCenterLabel A hl
    let D := fun a => C a - a
    let B := fun a b => D (a + b) - D a - D b
    let q := e + t • z
    C (f + t • d + t^2 • e + t^3 • z) =ᵐ[volume]
      C f + t • (d + B f d) + t^2 • (e + B f e + D d) +
        t^3 • (z + B f z + B d q + t • D q) := by
  intro C D B q
  let T (a : Amp) := (kickTangent A hl a).direct
  let w := d + t • q
  have hq : Amplitude q := amplitude_add he (line_valid hz t)
  have hw : Amplitude w := amplitude_add hd (line_valid hq t)
  have hRay {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) (r : ℝ) :
      C (a + r • b) =ᵐ[volume] C a + r • T a b + r^2 • D b := by
    have hT : T a b = (responseLargeKickQuadratic A hl a).quadraticShearLabel (-1 / c.hbar) b :=
      (kickTangent_apply A hl a hb).1
    rw [hT]
    exact large_kick_centre_ray A hl ha hb r
  have hPolar {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
      T a b =ᵐ[volume] b + B a b := by
    have h := hRay ha hb 1
    simp only [one_smul, one_pow] at h
    filter_upwards [h] with k hk
    change C (a + b) k = C a k + T a b k + D b k at hk
    change T a b k = b k + (C (a + b) k - (a k + b k) - (C a k - a k) - D b k)
    rw [hk]
    abel
  have hLinear {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) (r : ℝ) :
      T f (a + r • b) =ᵐ[volume] T f a + r • T f b := by
    obtain ⟨_, hBound⟩ := (kickTangent A hl f).continuous.1
    rw [add_comm a (r • b), add_comm (T f a) (r • T f b)]
    exact (hBound b hb).2.2 a ha r
  have hTw : T f w =ᵐ[volume]
      (d + B f d) + t • ((e + B f e) + t • (z + B f z)) := by
    have hTq : T f q =ᵐ[volume] (e + B f e) + t • (z + B f z) :=
      (hLinear he hz t).trans ((hPolar hf he).add ((hPolar hf hz).const_smul (t : ℂ)))
    exact (hLinear hd hq t).trans ((hPolar hf hd).add (hTq.const_smul (t : ℂ)))
  have hD : D w =ᵐ[volume] D d + t • B d q + t^2 • D q := by
    have h : C w =ᵐ[volume] C d + t • (q + B d q) + t^2 • D q :=
      (hRay hd hq t).trans
        ((EventuallyEq.rfl.add ((hPolar hd hq).const_smul (t : ℂ))).add EventuallyEq.rfl)
    refine (h.sub EventuallyEq.rfl).trans (EventuallyEq.of_eq ?_)
    change C d + t • (q + B d q) + t^2 • D q - (d + t • q) =
      (C d - d) + t • B d q + t^2 • D q
    simp only [smul_add]
    abel
  have hInput : f + t • d + t^2 • e + t^3 • z = f + t • w := by
    simp only [w, q, smul_add, smul_smul, pow_succ', pow_zero, mul_one]
    abel
  have hExpanded : C (f + t • w) =ᵐ[volume]
      C f + t • ((d + B f d) + t • ((e + B f e) + t • (z + B f z))) +
        t^2 • (D d + t • B d q + t^2 • D q) :=
    (hRay hf hw t).trans
      ((EventuallyEq.rfl.add (hTw.const_smul (t : ℂ))).add (hD.const_smul ((t^2 : ℝ) : ℂ)))
  rw [hInput]
  refine hExpanded.trans (EventuallyEq.of_eq ?_)
  simp only [smul_add, smul_smul, pow_succ', pow_zero, mul_one, mul_assoc]
  abel

end QG.Scalar.Fields
