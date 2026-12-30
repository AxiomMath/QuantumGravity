import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal

/-! Evaluation of the two local moments on the residual Bondi gauge. -/

noncomputable section

open Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Duo polarA dot2)
open QG.Canonical.Null (Diamond φr φu polarB polarC polarG polarM polarW)
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}

/-- Substitution of the residual projected Lie rows into the local formula
of Volume III. Both background constraints retain their scalar terms. -/
theorem seedPolarLie_momentum (D : Diamond e b z) {a r : ℝ}
    (hr : 0 < r) (hk : D.k (0,r) ≠ 0)
    (y α yu αu ku : ℝ) :
    let k := D.k (0,r)
    let V := D.V (0,r)
    let d := V/r
    let m := k/r^2
    let f := φr D r
    let g := r*φu D r
    let kr := c.gamma/4*r*k*f^2
    let mr := kr/r^2-2*k/r^3
    let mu := ku/r^2
    let dr := (k-d)/r
    let Vu := ku/k*V+c.gamma/2*g*(g-V*f)
    let β := a*r*y/2
    let βr := a/2*(y+r*m*α)
    let βu := a*r*yu/2
    let U := -yu + m*(d*α+β)
    let Ur := -(mu*α+m*αu)+mr*(d*α+β)+m*(dr*α+βr)
    let ell := αu+βr+(ku*α+kr*β)/k
    let v := r*((Vu/r)*α+dr*β+d*αu+2*βu-d*βr)
    let Y := (polarB D a r).mulVec ![y,α]
    ![a/c.gamma*(r^4*Ur/k+r^2*ell)+polarA c a*r*Y 0,
      (2*g-V*f)*Y 1-2/c.gamma*(v+a*r^2*U-V*ell)] =
      (polarM D a r).mulVec ![y,α] := by
  intro k V d m f g kr mr mu dr Vu β βr βu U Ur ell v Y
  have hγ := (QG.Geometry.gamma_pos c).ne'
  apply funext
  rw [Fin.forall_fin_two]
  constructor <;>
    norm_num [Y,polarM,polarW,polarB,polarC,polarG,Matrix.mulVec,dotProduct,dot2,
      Fin.sum_univ_two,k,V,f,g,d,m,kr,mr,mu,dr,Vu,β,βr,βu,U,Ur,ell,v] <;>
    field_simp [hγ,hr.ne',hk] <;> ring

end QG.Scalar.Laboratory
