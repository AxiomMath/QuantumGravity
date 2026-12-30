import QG.ScalarModel.BlackHoles.Levels

/-! Volume V · One finite draw across levels. Symmetric powers with reflected phases and
bottom saturation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable (t : Schedule F d R s₀)

def fourier (n : ℕ) (r k : Fin n) :=
  cis (2*Real.pi*(r.val+1)*(k.val+1)/n)/Real.sqrt n

def chirp {n : ℕ} (s : ℕ) (a : Fin 4 → Fin n) (r : ℕ) :=
  let l := a 0 |>.val
  let m := a 1 |>.val
  let p := a 2 |>.val
  let q := a 3 |>.val
  cis (2*Real.pi*((l+s*m)*r+(p+s*q)*r^2 : ℕ)/n)

def mixer (u : t.Port) (z : Draw t) (s : ℕ) :=
  let n := D d R s
  let G := fun k => Matrix.of (fourier n) * Matrix.diagonal
    (fun r : Fin n => chirp s ((z u).1 k) (r.val+1))
  if s = 0 then (1 : Matrix (Fin n) (Fin n) ℂ) else G 2 * G 1 * G 0

def phase (u : t.Port) (z : Draw t) (k : ℕ) :=
  cis (2*Real.pi*(z u).2.val*k/(s₀+1:ℝ))

def multiplicity (d : Mesh) (R : ℝ) (s j n : ℕ) :=
  if n*j ≤ s then D d R (s-n*j) -
    if (n+1)*j ≤ s then D d R (s-(n+1)*j) else 0 else 0

def stored (d : Mesh) (R : ℝ) (s j r : ℕ) :=
  ((Finset.range (s/j+1)).filter (fun n => r < D d R (s-n*j))).sup id

/-- From |n,m⟩ to |n+m-k,k⟩. The two columns retain incidence
from both sides of the barrier. -/
def passive (U : Matrix (Fin 2) (Fin 2) ℂ) (n m k : ℕ) : ℂ :=
  let ratio := ((n+m-k).factorial*k.factorial:ℝ)/(n.factorial*m.factorial)
  Real.sqrt ratio * ∑ a ∈ Finset.range (min n k+1),
    if k-a ≤ m then
      (n.choose a : ℂ)*(m.choose (k-a):ℂ)*U 1 0^a*U 0 0^(n-a)*U 1 1^(k-a)*U 0 1^(m-(k-a))
    else 0

def exception (u : t.Port) (s : ℕ) :=
  t.lineAt u = monopole ∧ t.freq u = 1 ∧ 0 < s ∧ D d R s = 1

def contact (u : t.Port) (s r m k : ℕ) : ℂ :=
  let j := t.freq u
  let a := s+j*m
  let n := stored d R s j r
  if s₀ < a then if k = m then 1 else 0
  else if exception t u a then if k = (if m ≤ 1 then 1-m else m) then 1 else 0
  else if k ≤ n+m then
    if a = 0 then 1 else passive (scattering F (t.lineAt u)
      (massLevel d R a * massLevel d R j)) n m k
  else 0

def contactLaw (u : t.Port) (s k : ℕ) :=
  if s = 0 then if k = 0 then (1:ℝ) else 0
  else if exception t u s then if k = 1 then 1 else 0
  else
    let i := t.lineAt u
    let j := t.freq u
    let T := Γ F i.type i.degree (massLevel d R s * massLevel d R j)
    ∑ n ∈ Finset.Icc k (s/j),
      (multiplicity d R s j n:ℝ)/D d R s * n.choose k * T^k * (1-T)^(n-k)

abbrev Path := t.Port → Fin (s₀+1)
def prior (π : Path t) (m : ℕ) := s₀-∑ u, if u.val < m then (π u).val*t.freq u else 0
def probability (π : Path t) := ∏ u, contactLaw t u (prior t π u.val) (π u).val

def amplitude (z : Draw t) (π : Path t) (r j : ℕ) :=
  let one := fun (u : t.Port) (a b : ℕ) =>
    let s := prior t π u.val
    let k := (π u).val
    if ha : a < D d R s then
      if hb : b < D d R s then
        phase t u z k * contact t u s b 0 k * mixer t u z s ⟨b,hb⟩ ⟨a,ha⟩
      else 0
    else 0
  let apply := fun (v : ℕ → ℂ) (u : t.Port) (b : ℕ) =>
    ∑ a ∈ Finset.range (D d R (prior t π u.val)), one u a b * v a
  (List.finRange (t.slots*t.rounds)).foldl apply (fun a => if a = r then 1 else 0) j

def meanEnergy (date : ℝ) :=
  let m := (Finset.univ.filter fun u => t.date u ≤ date).card
  ∑ π, probability t π * massLevel d R (prior t π m)

theorem atZero (u : t.Port) (k : ℕ) : contactLaw t u 0 k = if k = 0 then 1 else 0 := by
  simp [contactLaw]
end Driven

end BH
end QG.ScalarModel
