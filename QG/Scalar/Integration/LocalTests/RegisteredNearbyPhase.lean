import QG.Scalar.Integration.LocalTests.RegisteredNearby

/-! Signed phase limits of the sixteen-leg position multiplier. -/

noncomputable section

open Filter FourierTransform MeasureTheory Set
open scoped FourierTransform Topology

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay

open private toShell_preserving from QG.Canonical.RadialDelay
open private fieldPositionMultiplier fieldPositionMultiplier_ae FieldPositionLimit
  FieldPositionLimit.one FieldPositionLimit.complement FieldPositionLimit.comp fieldPositionPair
  from QG.Scalar.Scattering.Delay.FieldPositionClose

set_option autoImplicit false

variable {n : ℕ}

local notation "P" => Position n
local notation "vol" => (volume : Measure P)
local notation "H" => Lp ℂ 2 vol

/-- The nearby-position multiplier has a packet limit at both time ends
for every choice of labelled slots. -/
theorem nearbyMultiplier_limit (c : Constants) (g : Bump) (D : ℝ) (S : Finset (Fin n))
    {π : SignedPhasePartition n} (hp : FieldMany π) (u : H) :
    let U (t : ℝ) := fieldPacketPhase vol c (toShell_preserving n).measurable π t
    ∃ v : H, Tendsto (fun t => nearbyMultiplier c g D S (𝓕⁻ (U t u)) - 𝓕⁻ (U t v))
      (cocompact ℝ) (𝓝 0) := by
  classical
  have hProduct {ι : Type} (I : Finset ι) (f : ι → P → ℝ)
      (hf : ∀ i, Measurable (f i)) (hBounds : ∀ i z, f i z ∈ Icc (0 : ℝ) 1)
      (hLimit : ∀ i, FieldPositionLimit c π (fieldPositionMultiplier (f i) (hf i) (hBounds i))) :
      FieldPositionLimit c π (fieldPositionMultiplier (fun z => ∏ i ∈ I, f i z)
        (Finset.measurable_prod I fun i _ => hf i) (fun z =>
          ⟨Finset.prod_nonneg fun i _ => (hBounds i z).1,
            Finset.prod_le_one₀ (fun i _ => (hBounds i z).1) (fun i _ => (hBounds i z).2)⟩)) := by
    let M (J : Finset ι) := fieldPositionMultiplier (fun z => ∏ i ∈ J, f i z)
      (Finset.measurable_prod J fun i _ => hf i) (fun z =>
        ⟨Finset.prod_nonneg fun i _ => (hBounds i z).1,
          Finset.prod_le_one₀ (fun i _ => (hBounds i z).1) (fun i _ => (hBounds i z).2)⟩)
    have hM (J : Finset ι) (v : H) :
        ⇑(M J v) =ᵐ[vol] fun z => (↑(∏ i ∈ J, f i z) : ℂ) * v z :=
      fieldPositionMultiplier_ae _ _ v
    change FieldPositionLimit c π (M I)
    induction I using Finset.induction_on with
    | empty =>
      have he : M ∅ = 1 := by
        ext v : 1
        apply Lp.ext
        simpa only [Finset.prod_empty, Complex.ofReal_one, one_mul, one_apply_eq_self] using hM ∅ v
      rw [he]
      exact FieldPositionLimit.one c π
    | insert i J hi ih =>
      let F := fieldPositionMultiplier (f i) (hf i) (hBounds i)
      have he : M (insert i J) = F.comp (M J) := by
        ext v : 1
        change M (insert i J) v = F (M J v)
        apply Lp.ext
        filter_upwards [hM (insert i J) v, hM J v,
          fieldPositionMultiplier_ae (hf i) (hBounds i) (M J v)] with z hNew hOld hF
        rw [hNew, hF, hOld, Finset.prod_insert hi, Complex.ofReal_mul, mul_assoc]
      rw [he]
      exact FieldPositionLimit.comp (hLimit i) ih
  have hComplement (f : P → ℝ) (hf : Measurable f) (hBounds : ∀ z, f z ∈ Icc (0 : ℝ) 1)
      (hLimit : FieldPositionLimit c π (fieldPositionMultiplier f hf hBounds)) :
      FieldPositionLimit c π (fieldPositionMultiplier (fun z => 1 - f z)
        (measurable_const.sub hf) (fun z =>
          ⟨sub_nonneg.mpr (hBounds z).2, sub_le_self _ (hBounds z).1⟩)) := by
    let F := fieldPositionMultiplier f hf hBounds
    let hSub (z : P) : 1 - f z ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (hBounds z).2, sub_le_self _ (hBounds z).1⟩
    let G := fieldPositionMultiplier (fun z => 1 - f z) (measurable_const.sub hf) hSub
    have he : G = 1 - F := by
      ext v : 1
      change G v = v - F v
      apply Lp.ext
      filter_upwards [fieldPositionMultiplier_ae (measurable_const.sub hf) hSub v,
        fieldPositionMultiplier_ae hf hBounds v, Lp.coeFn_sub v (F v)] with z hG hF hSub'
      change G v z = (↑(1 - f z) : ℂ) * v z at hG
      change F v z = (f z : ℂ) * v z at hF
      rw [hG, hSub', Pi.sub_apply, hF, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    change FieldPositionLimit c π G
    rw [he]
    exact FieldPositionLimit.complement hLimit
  have hCluster (A : Finset (Fin n)) : FieldPositionLimit c π
      (fieldPositionMultiplier (nearbyCluster c g D A) (nearbyCluster_continuous c g D A).measurable
        (nearbyCluster_bounds c g D A)) :=
    hProduct (nearbyPairs A) (delayPairWeight c g D)
      (fun p => (continuous_delayPairWeight c g D p).measurable)
      (fun p z => g.bounds _)
      (fun p => fieldPositionPair c g D hp p.1 p.2)
  have hLimit : FieldPositionLimit c π (nearbyMultiplier c g D S) := by
    unfold nearbyMultiplier nearbyWeight
    apply hComplement
    exact hProduct (S.powersetCard 16) (fun A z => 1 - nearbyCluster c g D A z)
      (fun A => measurable_const.sub (nearbyCluster_continuous c g D A).measurable)
      (fun A z => ⟨sub_nonneg.mpr (nearbyCluster_bounds c g D A z).2,
        sub_le_self _ (nearbyCluster_bounds c g D A z).1⟩)
      (fun A => hComplement _ _ _ (hCluster A))
  exact hLimit u


end QG.Scalar.Integration.RegisteredNearby
