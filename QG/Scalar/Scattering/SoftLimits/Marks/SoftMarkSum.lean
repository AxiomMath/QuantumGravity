import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkAverage

/-! The output estimate for a finite sum of sampled terms. Integrability
is asserted at each inner integral before using linearity. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

def SoftMarkSum (K : ℕ → Shell 1 × Shell 2 → Space3 → Shell 3)
    (F : ℕ → Shell 1 × Shell 2 → Space3 → Sample → ℂ) : Prop :=
  (∀ᶠ j in atTop, ∀ x p, Integrable (F j x p) (hardShiftRowMeasure (K j x p))) ∧
  (∀ᶠ j in atTop, ∀ x, Integrable (softMarkMean (K j) (F j) x) volume) ∧
  SoftMarkSmall (fun j x => ∫ p, softMarkMean (K j) (F j) x p)

namespace SoftMarkSum
variable {K L : ℕ → Shell 1 × Shell 2 → Space3 → Shell 3}
  {F G : ℕ → Shell 1 × Shell 2 → Space3 → Sample → ℂ}

theorem zero (K : ℕ → Shell 1 × Shell 2 → Space3 → Shell 3) :
    SoftMarkSum K (fun _ _ _ _ => 0) := by
  refine ⟨.of_forall fun _ _ _ => integrable_zero _ _ _,.of_forall fun j x => ?_,?_⟩
  · change Integrable (fun p => ∫ _z, (0:ℂ) ∂hardShiftRowMeasure (K j x p)) volume
    simp only [integral_zero]
    exact integrable_zero _ _ _
  · simpa only [softMarkMean,integral_zero] using SoftMarkSmall.zero

theorem add (hF : SoftMarkSum K F) (hG : SoftMarkSum K G) :
    SoftMarkSum K (fun j x p z => F j x p z + G j x p z) := by
  let H := fun j x p z => F j x p z + G j x p z
  have he : ∀ᶠ j in atTop, ∀ x p, softMarkMean (K j) (H j) x p =
      softMarkMean (K j) (F j) x p + softMarkMean (K j) (G j) x p := by
    filter_upwards [hF.1,hG.1] with j hFj hGj x p
    exact integral_add (hFj x p) (hGj x p)
  refine ⟨?_,?_,(hF.2.2.add hG.2.2).congr ?_⟩
  · filter_upwards [hF.1,hG.1] with j hFj hGj x p
    exact (hFj x p).add (hGj x p)
  · filter_upwards [hF.2.1,hG.2.1,he] with j hFj hGj hej x
    exact ((hFj x).add (hGj x)).congr (.of_forall fun p => (hej x p).symm)
  · filter_upwards [hF.2.1,hG.2.1,he] with j hFj hGj hej
    exact .of_forall fun x => (integral_add (hFj x) (hGj x)).symm.trans
      (integral_congr_ae (.of_forall fun p => (hej x p).symm))

theorem const_mul (hF : SoftMarkSum K F) (z : ℂ) :
    SoftMarkSum K (fun j x p w => z * F j x p w) := by
  refine ⟨hF.1.mono fun j hj x p => (hj x p).const_mul z,?_,(hF.2.2.const_mul z).congr ?_⟩
  · filter_upwards [hF.2.1] with j hj x
    exact ((hj x).const_mul z).congr (.of_forall fun p => (integral_const_mul _ _).symm)
  · exact .of_forall fun j => .of_forall fun x => by
      simp only [softMarkMean,integral_const_mul]

theorem congr (hF : SoftMarkSum K F) (hk : ∀ᶠ j in atTop, K j = L j)
    (he : ∀ᶠ j in atTop, F j = G j) : SoftMarkSum L G := by
  refine ⟨?_,?_,hF.2.2.congr ?_⟩
  · filter_upwards [hF.1,hk,he] with j hj hk' he'
    rwa [← hk',← he']
  · filter_upwards [hF.2.1,hk,he] with j hj hk' he'
    rwa [← hk',← he']
  · filter_upwards [hk,he] with j hk' he'
    rw [hk',he']

/-- Change the orientation of the transfer and the order of the tested
pair. The same change is made in the conditional row measure. -/
theorem relabel (hF : SoftMarkSum K F) (σ : Equiv.Perm (Fin 2)) (b : Bool) :
    let x' (x : Shell 1 × Shell 2) := (x.1,x.2 ∘ σ)
    let p' (x : Shell 1 × Shell 2) (p : Space3) := if b then (x' x).2 0 - p else p
    SoftMarkSum (fun j x p => K j (x' x) (p' x p)) (fun j x p => F j (x' x) (p' x p)) := by
  intro x' p'
  have he (x : Shell 1 × Shell 2) : MeasurePreserving (p' x) volume volume ∧
      MeasurableEmbedding (p' x) := by
    cases b
    · exact ⟨MeasurePreserving.id _,MeasurableEmbedding.id⟩
    · exact ⟨(volume : Measure Space3).measurePreserving_sub_left ((x' x).2 0),
        (Homeomorph.subLeft ((x' x).2 0)).toMeasurableEquiv.measurableEmbedding⟩
  refine ⟨hF.1.mono fun _ hj x p => hj _ _,?_,(hF.2.2.perm σ).congr ?_⟩
  · filter_upwards [hF.2.1] with j hj x
    exact (he x).1.integrable_comp_of_integrable (hj (x' x))
  · exact .of_forall fun j => .of_forall fun x =>
      ((he x).1.integral_comp (he x).2 (softMarkMean (K j) (F j) (x' x))).symm

theorem transfer {r s : ℕ → ℝ} (hT : Tendsto (fun j => max |r j| |s j|) atTop atTop)
    {C R : ℝ} (hF : ∀ᶠ j in atTop, SoftMarkRowBox (K j) (F j) C R)
    (hd : ∀ u : ℕ → ℕ, StrictMono u → ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ b : ℝ, 0 < b →
      ∀ᵐ y : Shell 2 × Space3 ∂volume, ∀ k : Shell 1,
        Tendsto (fun n =>
          let j := u (v n)
          let a := b / max |r j| |s j|
          let f := softMarkMean (K j) (F j)
          f ((1+a) • k,(1+a) • y.1) ((1+a) • y.2) -
            cis (a * softMarkAngle true (r j) (s j) y.1 y.2) * f (k,y.1) y.2)
          atTop (𝓝 0)) : SoftMarkSum K F :=
  ⟨hF.mono fun _ h => h.integrable, hF.mono fun _ h => h.mean.section_integrable,
    softMark_transfer_limit hT _ (hF.mono fun _ h => h.mean) hd⟩

end SoftMarkSum

end QG.Scalar.Scattering
