import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingDerivative
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOuter
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
import QG.Scalar.Scattering.Radial.RadialSingleWaves

/-! Exact retained columns and propagation in the installed factor order. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open private installed_price_add installed_price_mono from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledProduct

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The registered placement fixes the literal single, and the normalized radial map fixes
it in the same Fock carrier. -/
theorem rareReturn_closingSurrounding_single_fixed {p : Packets x} {A : CollisionData}
    {full : Bool} (g : GeneratorLaw p A full) (hEnds : RadialGroup.RadialEnds f)
    (hPlace : ∀ v, f.placement (x.F.number.P (Iic 2) v) = x.F.number.P (Iic 2) v)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {a : x.H.E} (ha : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) :
    f.placement a = a ∧ f.radial a = a := by
  have h₁ : finiteCount x 1 a := (finiteCount_iff 1 a).mpr fun n hn => by
    rw [hF]
    exact ha n (by omega)
  have h₂ : finiteCount x 2 a := (finiteCount_iff 2 a).mpr fun n hn => by
    rw [hF]
    exact ha n (by omega)
  have hp := hPlace a
  have h₂' : x.F.number.P (Iic (2 : ℝ)) a = a := by exact h₂
  rw [h₂'] at hp
  exact ⟨hp, radial_low g hEnds h₁⟩

/-- The same placement fixes the normalized quadratic shear column once its
literal two-particle wave has been identified. -/
theorem rareReturn_closingSurrounding_pair_place
    (hPlace : ∀ v, f.placement (x.F.number.P (Iic 2) v) = x.F.number.P (Iic 2) v)
    {a : x.H.E} (ha : finiteCount x 2 a) : f.placement a = a := by
  have h := hPlace a
  have ha' : x.F.number.P (Iic (2 : ℝ)) a = a := by exact ha
  rwa [ha'] at h

/-- A higher-order comoving estimate on a colour remainder pays transport
through the actual outer factor and radial factor, then subtraction of
that same remainder. -/
theorem rareReturn_closingSurrounding_carry_difference (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (Q : Unitary x.H x.H) {L p q M K : ℝ}
    (hL : 0 < L) (hpq : p ≤ q) (hM : 0 ≤ M)
    {e : x.H.E}
    (hE : (S.fock c.hbar).energy.graphBound q ((S.scaling L).symm e) K)
    (hCarry : ∀ z, Graph ((S.fock (L*c.hbar)).energy.power q) e z →
      (S.fock (L*c.hbar)).energy.graphBound p (f.radial (Q e)) (M*‖z‖)) :
    x.F.energy.graphBound p ((x.F.scaling L).symm (f.radial (Q e)-e)) ((M+1)*K) := by
  obtain ⟨z, hz, hzN⟩ := hE
  have hScaled := (rareReturn_ordered_scaledGraph S c hL q e (S.scaling L z)).mpr
    (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hz)
  have hOut := rareReturn_ordered_scaledPrice S c hL (hCarry _ hScaled)
  obtain ⟨v, hv, hvN⟩ := powerMono (S.energyScale c.quantum).nonnegative hpq hz
  obtain ⟨u, hu, huN⟩ := hOut
  have hSub := graphMem.mpr (((S.fock c.hbar).energy.power p).graph.sub_mem
    (graphMem.mp hu) (graphMem.mp hv))
  rw [hF]
  refine ⟨u-v, ?_, (norm_sub_le _ _).trans ?_⟩
  · change Graph ((S.fock c.hbar).energy.power p) ((S.scaling L).symm (f.radial (Q e)-e)) (u-v)
    simpa only [map_sub] using hSub
  · rw [show (M+1)*K = M*K+K by ring]
    apply add_le_add _ (hvN.trans hzN)
    rw [LinearIsometryEquiv.norm_map] at huN
    exact huN.trans (mul_le_mul_of_nonneg_left hzN hM)

/-- The subtraction used in the closing derivative retains the lower radial
change of the gap pair and the difference on the colour remainder. The
one-particle radial action and both placements are exact identities. -/
theorem rareReturn_closingSurrounding_single_split (Z Q : Unitary x.H x.H)
    (hRegular : f.regular = Z.trans Q)
    (L : ℝ) {a g : x.H.E} (hPlace : f.placement a = a)
    (hSingle : f.radial a = a) (hQ₁ : Q a = a) (hQ₂ : Q g = g) :
    let e := Z a - a - g
    (x.F.scaling L).symm (f.radial (f.regular (f.placement a)) - Z a) =
      (x.F.scaling L).symm (f.radial g-g) +
        (x.F.scaling L).symm (f.radial (Q e)-e) := by
  intro e
  have he : Z a = a+g+e := by dsimp only [e]; abel
  calc
    _ = (x.F.scaling L).symm (f.radial (Q (a+g+e)) - (a+g+e)) := by
      rw [hPlace, hRegular, LinearIsometryEquiv.trans_apply, ← he]
    _ = _ := by simp only [map_add, map_sub, hQ₁, hQ₂, hSingle]; abel

/-- On the normalized shear column the retained term is the shear pair
itself. The following factors see precisely the first colour remainder. -/
theorem rareReturn_closingSurrounding_shear_split (Z Q : Unitary x.H x.H)
    (hRegular : f.regular = Z.trans Q) (L : ℝ)
    {b : x.H.E} (hPlace : f.placement b = b) (hOuter : Q b = b) :
    let e := Z b - b
    (x.F.scaling L).symm (f.radial (f.regular (f.placement b)) - Z b) =
      (x.F.scaling L).symm (f.radial b-b) +
        (x.F.scaling L).symm (f.radial (Q e)-e) := by
  intro e
  have he : Z b = b+e := by dsimp only [e]; abel
  calc
    _ = (x.F.scaling L).symm (f.radial (Q (b+e)) - (b+e)) := by
      rw [hPlace, hRegular, LinearIsometryEquiv.trans_apply, ← he]
    _ = _ := by simp only [map_add, map_sub, hOuter]; abel

end QG.Scalar.Fields
