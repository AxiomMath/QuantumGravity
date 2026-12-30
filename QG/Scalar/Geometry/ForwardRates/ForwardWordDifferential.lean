import QG.Scalar.Geometry.Radial.Regularity.RadialRateWordIdentification
import QG.Scalar.Geometry.Radial.Regularity.RadialEntranceProjectedRate

/-! The closed spatial derivative relations pass to differentiated families of physical rows. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical.BH.RegularFlow
open private zero_profile_eq_linearWord from QG.Scalar.Geometry.Radial.Regularity.RadialEntranceProjectedRate

/-- Differentiation with respect to the entrance parameter preserves each
distributional spatial derivative relation on the physical rows. -/
theorem radial_weak_words_hasDerivAt {m : ℕ} {t : ℝ}
    {U : ℝ → (l : List Axis) → l.length ≤ m → PhysicalL2}
    {V : (l : List Axis) → l.length ≤ m → PhysicalL2}
    (hU : ∀ᶠ s in 𝓝 t, RadialWeakWords (U s))
    (hDeriv : ∀ l hl, HasDerivAt (fun s => U s l hl) (V l hl) t) :
    RadialWeakWords V := by
  intro k l hl q
  let W := innerSL ℝ (scalarL2 q)
  let Z := innerSL ℝ (scalarL2 (testD k q))
  have hW := W.hasFDerivAt.comp_hasDerivAt t (hDeriv (k :: l) hl)
  have hZ := (Z.hasFDerivAt.comp_hasDerivAt t (hDeriv l (Nat.le_of_succ_le hl))).neg
  have he : (fun s => -(Z (U s l (Nat.le_of_succ_le hl)))) =ᶠ[𝓝 t]
      (fun s => W (U s (k :: l) hl)) :=
    hU.mono fun s hs => (hs k l hl q).symm
  exact hW.unique (hZ.congr_of_eventuallyEq he.symm)

/-- Read the unique ordered weak words with zero row fixed by a smooth
screened phase. The completed phase coordinate readout uses the same words. -/
theorem radial_weak_words_eq_raw_profile {w : Amp} (hw : SmoothEnergy w) {m : ℕ}
    (c : Component) (q : Option Axis)
    (V : (l : List Axis) → l.length ≤ m → PhysicalL2) (hV : RadialWeakWords V)
    (h0 : V [] (by simp) = radialRawProfileCLM (order := 0) ((⟨0,Fin.elim0⟩,c),q) (coordinates 0 w)) :
    ∀ i : RadialEnergySlot m, i.1.2 = c → i.2 = q →
      V (List.ofFn i.1.1.2) (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ i.1.1.1.isLt) =
        radialRawProfileCLM i (coordinates m w) := by
  have hb : radialLinearWord (coordinates 6 w) c q [] (by simp) = V [] (by simp) := by
    rw [h0, zero_profile_eq_linearWord hw]
  rintro ⟨⟨⟨n,l⟩,d⟩,p⟩ hdc hpq
  change d = c at hdc
  change p = q at hpq
  subst d
  subst p
  apply Lp.ext
  refine (radial_physical_word_identified hw c q V hV hb _ _).trans ?_
  cases q with
  | none => exact (radial_raw_profile_clm_ae hw ((⟨n,l⟩,c),none)).symm
  | some a =>
    simpa only [rawRadialProfile,radialPhysicalField,spatialDerivative,List.foldr_append,
      List.foldr_cons,List.foldr_nil] using (radial_raw_profile_clm_ae hw ((⟨n,l⟩,c),some a)).symm

end QG.Scalar.Geometry.Dirichlet
