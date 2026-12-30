import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarCut
import QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein

/-! The first high polar master cancellation in the actual areal coefficients. -/

noncomputable section

open Matrix Set
open QG.ScalarModel (Constants Realized Label Test)
open QG.ScalarModel.Null (Block2 Completion Param Seed polarA)
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

/-- The first identity of Volume III `sp:III:char-cancelpol`, with the
radial lapse, mixed scalar and temporal Einstein substitutions inserted.
The variables `Fu` and `Gr` are the two derivatives fixed by the scalar
wave equation. The free time derivative `Gu` cancels identically. -/
theorem facePolar_temporal_cancellation
    {γ a α r k v f g fr ku vu gu : ℝ}
    (hγ : γ ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0)
    (hTemporal : vu - ku/k*v = γ/2*g*(g-v*f)) :
    let m := k/r^2
    let d := v/r
    let Gr := (k*f + v*(fr+f/r))/2
    let Fu := (Gr - g/r)/r
    let X := α*r
    let Y := a*r^2*f/2
    let Z := g
    let Yu := a*r^2*Fu/2
    let Yr := a*r*f + a*r^2*fr/2
    let W := a/γ*((a+1)*r*k-3*v) + a/4*v*r^2*f^2
    let Wu := a/γ*((a+1)*r*ku-3*vu) + a/4*r^2*(vu*f^2+2*v*f*Fu)
    let B : Block2 := !![X,0;Y,Z]
    let Bu : Block2 := !![0,0;Yu,gu]
    let B₁ : Block2 := !![α,m*X;Yr,Gr+m*Y]
    let M : Block2 := !![X^2+Y^2,W;2*Y*Z-W,Z^2]
    let Mu : Block2 := !![2*Y*Yu,Wu;2*(Yu*Z+Y*gu)-Wu,2*Z*gu]
    let D₁ : Block2 := !![0,0;0,γ*f/2]
    let S : Block2 := !![-m*a*r/2,-m*d;a*(1+γ*r^2*f^2/4)/2,ku/k+a*r*m/2]
    let G₁ := (D₁*B-S)ᵀ
    let C₀ := M*D₁-(2 : ℝ) • Buᵀ+d • B₁ᵀ
    C₀*B+Mu-M*S-d • (Bᵀ*B₁) = G₁*Mᵀ := by
  intro m d Gr Fu X Y Z Yu Yr W Wu B Bu B₁ M Mu D₁ S G₁ C₀
  have hvu : vu = ku/k*v + γ/2*g*(g-v*f) := by linarith only [hTemporal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C₀,G₁,S,D₁,Mu,M,B₁,Bu,B,Wu,W,Yr,Yu,X,Y,Z,Fu,Gr,d,m,hvu,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Fin.sum_univ_two] <;>
    field_simp [hγ,hr,hk] <;> ring

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein

/-- The literal high polar temporal cancellation on the positive part
of the original signed areal chart. All coefficients use the same seed
fields and ordinary two-sided slice derivatives. -/
theorem SeedDiamondRawInputs.highPolar_temporal_cancellation
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {z : Label} {τ b : ℝ} (E : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : ℝ × ℝ} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) (a : ℝ) :
    let r := p.2
    let k := E.fields.k p
    let v := E.fields.V p
    let f := radialSliceDeriv E.fields.φ p
    let g := r * angularSliceDeriv E.fields.φ p
    let fr := radialSliceDeriv (radialSliceDeriv E.fields.φ) p
    let fu := angularSliceDeriv (radialSliceDeriv E.fields.φ) p
    let gr := angularSliceDeriv E.fields.φ p + r * radialSliceDeriv (angularSliceDeriv E.fields.φ) p
    let gu := r * angularSliceDeriv (angularSliceDeriv E.fields.φ) p
    let kr := radialSliceDeriv E.fields.k p
    let ku := angularSliceDeriv E.fields.k p
    let vu := angularSliceDeriv E.fields.V p
    let m := k/r^2
    let d := v/r
    let α := polarA c a
    let X := α*r
    let Y := a*r^2*f/2
    let Yu := a*r^2*fu/2
    let Yr := a*r*f + a*r^2*fr/2
    let W := a/c.gamma*((a+1)*r*k-3*v) + a/4*v*r^2*f^2
    let Wu := a/c.gamma*((a+1)*r*ku-3*vu) + a/4*r^2*(vu*f^2+2*v*f*fu)
    let B : Block2 := !![X,0;Y,g]
    let Bu : Block2 := !![0,0;Yu,gu]
    let B₁ : Block2 := !![α,m*X;Yr,gr+m*Y]
    let M : Block2 := !![X^2+Y^2,W;2*Y*g-W,g^2]
    let Mu : Block2 := !![2*Y*Yu,Wu;2*(Yu*g+Y*gu)-Wu,2*g*gu]
    let D₁ : Block2 := !![0,0;0,c.gamma*f/2]
    let S : Block2 := !![-m*a*r/2,-m*d;a*(1+r*kr/k)/2,ku/k+a*r*m/2]
    let G₁ := (D₁*B-S)ᵀ
    let C₀ := M*D₁-(2 : ℝ) • Buᵀ+d • B₁ᵀ
    C₀*B+Mu-M*S-d • (Bᵀ*B₁) = G₁*Mᵀ := by
  intro r k v f g fr fu gr gu kr ku vu m d α X Y Yu Yr W Wu B Bu B₁ M Mu D₁ S G₁ C₀
  have hr₀ : r ≠ 0 := hr.ne'
  have hk : k ≠ 0 := (E.fields.k_pos p hp).ne'
  have hWave := E.scalarWave hχ hz hp hr
  change 2*gr = k*f + v*(fr+f/r) at hWave
  have hGr : gr = (k*f + v*(fr+f/r))/2 := by linarith only [hWave]
  have hNear := (E.open_u.prod E.open_s).mem_nhds hp
  have hf := (E.fields.smooth.2.2.contDiffAt hNear).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hMixed := seedSlice_mixed hf
  have hFu : fu = (gr-g/r)/r := by
    dsimp only [fu,gr,g]
    rw [hMixed]
    field_simp [hr₀]
    ring
  have hKr : kr = c.gamma/4*r*k*f^2 := (E.radialConstraint hχ hz hp hr).deriv
  have hTemporal := E.temporalConstraint hχ hz hp hr
  dsimp only [C₀,G₁,S,D₁,Mu,M,B₁,Bu,B,Wu,W,Yr,Yu,X,Y,m,d]
  rw [hKr,hFu,hGr]
  have hKr' : 1+r*(c.gamma/4*r*k*f^2)/k = 1+c.gamma*r^2*f^2/4 := by
    field_simp [hk]
  rw [hKr']
  exact facePolar_temporal_cancellation (QG.Geometry.gamma_pos c).ne' hr₀ hk hTemporal

end QG.Scalar.Laboratory
