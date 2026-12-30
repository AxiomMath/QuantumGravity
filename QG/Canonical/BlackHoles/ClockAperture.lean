import QG.Canonical.BlackHoles.ClockChart

/-! Volume V · Truncate the angular list on the high clock bands in the original
one-particle momentum variables. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Canonical.ClockAperture
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw ScalarModel.Null

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} {B : Canonical.BH.System w f J F}

def band (s : ScalarModel.BH.IdleLaw.Setting) (j : ModeIndex) : Set ℝ :=
  if j.type = .scalar then
    Set.Icc (r s.1^(11/20:ℝ)) (2*r s.1^(11/20:ℝ))
  else
    Set.Icc (r s.1^(4/5:ℝ)) (2*reserve s)

/-- Use the same harmonics as the radiation record. Restrict the radial
profile in Planck units and include the full multiplicity at every
degree above the advertised list, for every occupied setting. -/
def omitted (R : ℝ) (S : Finset (Canonical.BH.IdleLaw.Live B)) (u : Amp) : Prop :=
  Amplitude u ∧ ∃ s ∈ S, ∃ j : ModeIndex, R^(9/4:ℝ) < j.degree ∧
    ∃ g : Wave, Function.support g ⊆ band s.val j ∧
      u = dilate c.length (mode B.H j g)

/-- An ordinary column has no particle above the cutoff exactly when
its exponential coefficients are independent of every omitted leg.
The other particles, including the low waves, are unrestricted. -/
def retained (R : ℝ) (S : Finset (Canonical.BH.IdleLaw.Live B)) (v : x.H.E) : Prop :=
  ∀ u, omitted R S u → ∀ a, Amplitude a → ∀ z : ℂ,
    ⟪v, x.F.expVec (a + z • u)⟫_ℂ = ⟪v, x.F.expVec a⟫_ℂ

structure Aperture (R : ℝ) (S : Finset (Canonical.BH.IdleLaw.Live B)) where
  cut : Op x.H
  projection : Body.project cut
  range : ∀ v, cut v = v ↔ retained R S v

end QG.Canonical.ClockAperture
