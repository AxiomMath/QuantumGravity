import QG.Geometry.Hamiltonian.VertexFields
import QG.Geometry.Hamiltonian.EndApprox
import QG.Geometry.Hamiltonian.FreeNorm

/-! The integrable exchange terms of the quartic vertex. -/

noncomputable section

open Matrix MeasureTheory

namespace QG.Geometry
open ScalarModel

def exchangeDensity {c : Constants} (C : Chart c) (z : Label) (x : Space3) :=
  let q := tensorAt z.1.1 x
  let p := tensorAt z.2.1 x
  let W := vertexW C z x
  vertexU C z x * vertexT z x + (W * W).trace / 2 + (q * (p * W + W * p)).trace

private theorem falls7_mul {f g : Function3} (hf : Falls 7 f) (hg : Falls 7 g) :
    Falls 14 (fun x => f x * g x) :=
  Falls.mul (d := 7) (e := 7) (f := f) (g := g) hf hg

private theorem matrixMul_falls {A B : Metric3} {d e : ℕ}
    (hA : ∀ i j, Falls d (fun x => A x i j)) (hB : ∀ i j, Falls e (fun x => B x i j))
    (i j : Axis) : Falls (d + e) (fun x => (A x * B x) i j) := by
  simp only [Matrix.mul_apply]
  exact Falls.sum _ fun k _ => (hA i k).mul (hB k j)

private theorem matrixTrace_falls {A : Metric3} {d : ℕ}
    (hA : ∀ i j, Falls d (fun x => A x i j)) : Falls d (fun x => (A x).trace) :=
  Falls.sum _ fun i _ => hA i i

private theorem lapPair_falls (q : TT) : Falls 14 (lapPair q) := by
  let term (i j : Axis) : Function3 := fun x => q.val i j x * testLap (q.val i j) x
  have hTerm (i j : Axis) : Falls 14 (term i j) := by
    let f := q.val i j
    have hf : Falls 7 f := test_falls 1 f
    have hg : Falls 7 (testLap f) := test_falls 1 (testLap f)
    exact falls7_mul (f := ⇑f) (g := ⇑(testLap f)) hf hg
  have hSum : Falls 14 (fun x => ∑ i, ∑ j, term i j x) :=
    Falls.sum (u := fun i x => ∑ j, term i j x) Finset.univ fun i _ =>
      Falls.sum (u := term i) Finset.univ fun j _ => hTerm i j
  unfold lapPair
  simpa only [term, testLap_apply] using hSum

private theorem vertexW_falls {c : Constants} (C : Chart c) (z : Label) (i j : Axis) :
    Falls 7 (fun x => vertexW C z x i j) := by
  have hEnd := rayPot_end C z 2
  let Y := (rayPot C z 2).Y
  have hdiv : Falls 7 (divergence Y) :=
    Falls.sum (u := fun i => partialD (Y i) i) Finset.univ fun i _ =>
      (hEnd.vector i).gradient i
  have hSym : Falls 7 (fun x => partialD (Y j) i x + partialD (Y i) j x) :=
    Falls.add (f := partialD (Y j) i) (g := partialD (Y i) j)
      ((hEnd.vector j).gradient i) ((hEnd.vector i).gradient j)
  have hTrace : Falls 7 (fun x => (2 / 3 * kr i j) * divergence Y x) :=
    Falls.scale (f := divergence Y) hdiv _
  exact Falls.sub (f := fun x => partialD (Y j) i x + partialD (Y i) j x)
    (g := fun x => (2 / 3 * kr i j) * divergence Y x) hSym hTrace

private theorem vertexT_falls (z : Label) (h : Falls 14 (quadraticSource z)) :
    Falls 14 (vertexT z) := by
  have hPiEntry : Falls 7 z.2.2 := test_falls 1 z.2.2
  have hPi : Falls 14 (fun x => z.2.2 x ^ 2) := by
    simpa only [pow_two] using falls7_mul (f := ⇑z.2.2) (g := ⇑z.2.2) hPiEntry hPiEntry
  have hDiff : Falls 14 (fun x => quadraticSource z x - z.2.2 x ^ 2) :=
    Falls.sub (f := quadraticSource z) (g := fun x => z.2.2 x ^ 2) h hPi
  exact Falls.add (f := fun x => quadraticSource z x - z.2.2 x ^ 2) (g := lapPair z.1.1)
    hDiff (lapPair_falls z.1.1)

theorem exchange_integrable {c : Constants} (C : Chart c) (z : Label)
    (h : Falls 14 (quadraticSource z)) : Integrable (exchangeDensity C z) := by
  let q := tensorAt z.1.1
  let p := tensorAt z.2.1
  let W := vertexW C z
  have hq (i j : Axis) : Falls 7 (fun x => q x i j) := test_falls 1 (z.1.1.val i j)
  have hp (i j : Axis) : Falls 7 (fun x => p x i j) := test_falls 1 (z.2.1.val i j)
  have hW (i j : Axis) : Falls 7 (fun x => W x i j) := vertexW_falls C z i j
  have hU : Falls 3 (vertexU C z) := (rayPot_end C z 2).scalar.field.div_const (c.kappa ^ 2)
  have hSquare : Falls 14 (fun x => (W x * W x).trace / 2) :=
    (matrixTrace_falls (A := fun x => W x * W x) (d := 14)
      (matrixMul_falls (A := W) (B := W) (d := 7) (e := 7) hW hW)).div_const 2
  let products : Metric3 := fun x => p x * W x + W x * p x
  have hProducts (i j : Axis) : Falls 14 (fun x => products x i j) :=
    Falls.add (f := fun x => (p x * W x) i j) (g := fun x => (W x * p x) i j)
      (matrixMul_falls (A := p) (B := W) (d := 7) (e := 7) hp hW i j)
      (matrixMul_falls (A := W) (B := p) (d := 7) (e := 7) hW hp i j)
  have hMixed : Falls 21 (fun x => (q x * products x).trace) :=
    matrixTrace_falls (A := fun x => q x * products x) (d := 21)
      (matrixMul_falls (A := q) (B := products) (d := 7) (e := 14) hq hProducts)
  have hScalar : Falls 17 (fun x => vertexU C z x * vertexT z x) :=
    Falls.mul (d := 3) (e := 14) (f := vertexU C z) (g := vertexT z) hU (vertexT_falls z h)
  exact ((hScalar.integrable (by decide)).fun_add (hSquare.integrable (by decide))).fun_add
    (hMixed.integrable (by decide))

end QG.Geometry
