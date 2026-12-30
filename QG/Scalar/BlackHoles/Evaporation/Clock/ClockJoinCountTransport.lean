import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinReachedCount
import QG.Boson.Boost
import QG.Boson.LegActions

/-! Native count transport under the controlled angular operation on the
ordinary factor, with the stored partner fixed. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition QG.Witness QG.Boson QG.Scalar.Microscopic
open QG.Scalar.Binding.PressureHardExterior QG.Spectral
open QG.Scalar.Scattering (finiteCount_iff)
open scoped Classical

namespace QG.Scalar.Evaporation.ClockJoinCountTransport

open ClockJoinCountWindow ClockJoinReachedCount
open private damp dampSymbol dampSymbol_bb dampSymbol_nat damp_exp damp_nativeCount
  dampPower_injective number_transport ρ from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCountWindow
open private nativeCount_sum_of_finiteCount from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinPlacedCountWindow
open private coherent_pairs_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation
open private partnerParityAmp_valid from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalRotation

local notation "ratio" => (ρ : ℂ)

variable {c : Constants} {x : Realized c}

private theorem damp_wave (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (damp x v) k = ratio ^ n • x.F.wave n v k := by
  let S := visitSectors x
  have he := transportBounded (number_transport x) dampSymbol_bb v
  change (S.fock c.hbar).number.bounded dampSymbol v = damp x v at he
  have hb := ShellObservable.number.spectral_bounded S dampSymbol_bb n v
  change x.F.wave n ((S.fock c.hbar).number.bounded dampSymbol v) =ᵐ[volume]
    fun k => dampSymbol n • x.F.wave n v k at hb
  rwa [he, dampSymbol_nat] at hb

/-- Commutation with the injective damping of the native occupation
spectrum suffices to preserve every finite native count window. -/
theorem finiteCount_of_commute_damp {U : Op x.H} (hU : ∀ v, U (damp x v) = damp x (U v))
    {N : ℕ} {v : x.H.E} (hv : finiteCount x N v) : finiteCount x N (U v) := by
  apply (finiteCount_iff N _).mpr
  intro n hn
  have hsector (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
      x.F.wave n (U (nativeCount x j v)) =ᵐ[volume] 0 := by
    let w := U (nativeCount x j v)
    have hEigen : damp x w = ratio ^ j • w := by
      change damp x (U (nativeCount x j v)) = ratio ^ j • U (nativeCount x j v)
      rw [← hU, damp_nativeCount, map_smul]
    have hp : ratio ^ j ≠ ratio ^ n := fun h => (not_le_of_gt hn)
      (dampPower_injective h ▸ Finset.mem_range_succ_iff.mp hj)
    filter_upwards [damp_wave n w, Boson.Sectors.wave_smul (visitSectors x) n (ratio ^ j) w]
      with k h₁ h₂
    change x.F.wave n w k = (0 : Spins n → ℂ)
    change x.F.wave n (ratio ^ j • w) k = ratio ^ j • x.F.wave n w k at h₂
    rw [hEigen, h₂] at h₁
    funext a
    have h := congrFun h₁ a
    change ratio ^ j * x.F.wave n w k a = ratio ^ n * x.F.wave n w k a at h
    exact (mul_eq_zero.mp (by rw [sub_mul, h, sub_self] :
      (ratio ^ j - ratio ^ n) * x.F.wave n w k a = 0)).resolve_left (sub_ne_zero.mpr hp)
  have hSum := QG.Scalar.Fields.wave_sum (visitSectors x) (Finset.range (N + 1))
    (fun j => U (nativeCount x j v)) n
  have hEach := eventuallyEq_sum (s := Finset.range (N + 1))
    (f := fun j => x.F.wave n (U (nativeCount x j v))) (g := fun _ => 0) hsector
  have hV := congrArg U (nativeCount_sum_of_finiteCount x hv)
  rw [map_sum] at hV
  change (∑ i ∈ Finset.range (N + 1), U (nativeCount x i v)) = U v at hV
  rw [hV] at hSum
  change x.F.wave n (U v) =ᵐ[volume] ∑ i ∈ Finset.range (N + 1),
    x.F.wave n (U (nativeCount x i v)) at hSum
  exact hSum.trans (by simpa using hEach)

private theorem commute_damp_of_coherent (U : Unitary x.H x.H) (fMap : Amp → Amp)
    (hValid : ∀ f, Amplitude f → Amplitude (fMap f))
    (hAction : ∀ f, Amplitude f → U (x.F.expVec f) = x.F.expVec (fMap f))
    (hScale : ∀ f, fMap (ratio • f) = ratio • fMap f) :
    ∀ v, U (damp x v) = damp x (U v) := by
  let T := unitaryOp U
  have h : T.comp (damp x) = (damp x).comp T := by
    have hTotal : Total (fun f : ValidAmp => x.F.expVec f.val) := by
      convert (visitSectors x).total using 1
      funext f
      exact (visitSectors_expVec x f.val f.property).symm
    apply onTotal hTotal
    intro f
    change U (damp x (x.F.expVec f.val)) = damp x (U (x.F.expVec f.val))
    rw [damp_exp x f.property, hAction f.val f.property,
      hAction _ (amplitude_smul ratio f.property), damp_exp x (hValid f.val f.property), hScale]
  exact fun v => DFunLike.congr_fun h v

private theorem commute_damp_boost (A : Lorentz) :
    ∀ v, x.F.boost A (damp x v) = damp x (x.F.boost A v) := by
  apply commute_damp_of_coherent (x.F.boost A) (transformAmp A) (fun _ => transform_valid A)
    (x.F.helicity A)
  intro f
  funext k a
  rcases a with ⟨i, j⟩ | z
  · simp only [transformAmp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [transformAmp, Pi.smul_apply, smul_eq_mul]
    ring

private theorem commute_damp_sign :
    ∀ v, x.θ.boundary.symmetry.sign (damp x v) = damp x (x.θ.boundary.symmetry.sign v) := by
  apply commute_damp_of_coherent _ signAmp (fun _ => sign_valid) x.θ.boundary.symmetry.onSign
  intro f
  funext k a
  by_cases h : a = sc <;> simp [signAmp, h]

variable {H : Harmonics} {F : Barrier} {s : IdleLaw.Setting} {d : Mesh s}
  {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {P : PartnerPorts.Data x H F d D}

private theorem controlled_split_damp (W : PartnerSplit.Data P) (v : x.H.E) :
    W.split (damp x v) = tensorOperator W.tensor (damp x) (damp x) (W.split v) := by
  let E := W.split.toContinuousLinearMap
  let T := tensorOperator W.tensor (damp x) (damp x)
  have hTotal : Total (fun f : ValidAmp => x.F.expVec f.val) := by
    convert (visitSectors x).total using 1
    funext f
    exact (visitSectors_expVec x f.val f.property).symm
  have hOp : E.comp (damp x) = T.comp E := by
    apply onTotal hTotal
    intro f
    change W.split (damp x (x.F.expVec f.val)) = T (W.split (x.F.expVec f.val))
    rw [damp_exp x f.property, W.exponential _ (amplitude_smul ratio f.property),
      W.exponential _ f.property]
    change _ = tensorOperator W.tensor (damp x) (damp x)
      (W.tensor.pair (x.F.expVec (PartnerSplit.ordinaryAmp P f.val))
        (x.F.expVec (PartnerSplit.partnerAmp P f.val)))
    rw [tensorOperator_pair, damp_exp x (PartnerSplit.ordinaryAmplitude P f.property),
      damp_exp x (PartnerSplit.partnerAmplitude P f.property)]
    congr 2 <;> funext k a <;> by_cases hk : k ∈ PartnerSplit.partnerMomenta P <;>
      simp [PartnerSplit.ordinaryAmp, PartnerSplit.partnerAmp, hk]
  exact DFunLike.congr_fun hOp v

/-- The full controlled new-wave angular operation preserves the native
ceiling at every physical spin frame and for both signs. -/
theorem finiteCount_controlledRotation (W : PartnerSplit.Data P) {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) {N : ℕ} {v : x.H.E} (hv : finiteCount x N v) :
    finiteCount x N (W.rotate g a v) := by
  obtain ⟨L, _, _, hL⟩ := W.physical g hg
  have hRot : ∀ u, W.rotation g (damp x u) = damp x (W.rotation g u) := by
    rw [hL]
    exact commute_damp_boost L
  have hParity : ∀ u, W.parity (damp x u) = damp x (W.parity u) :=
    commute_damp_of_coherent W.parity (fun f k => f (-k))
      (fun _ => partnerParityAmp_valid) W.parityAction (fun _ => rfl)
  let U := PartnerSplit.signedAction x (W.rotation g) W.parity a
  have hU (u : x.H.E) : U (damp x u) = damp x (U u) := by
    rcases a with ⟨b, d⟩
    cases b <;> cases d <;>
      simp [U, PartnerSplit.signedAction, hRot, hParity, commute_damp_sign]
  let T := tensorOperator W.tensor (damp x) (damp x)
  let L := W.tensor.left.pull (unitaryOp U)
  have hLT : L.comp T = T.comp L := by
    apply onTotal (coherent_pairs_total x W.tensor)
    intro f
    change L (T (W.tensor.pair (x.F.expVec f.1.val) (x.F.expVec f.2.val))) =
      T (L (W.tensor.pair (x.F.expVec f.1.val) (x.F.expVec f.2.val)))
    simp only [L, T, tensorOperator_pair, W.tensor.first]
    exact congrArg (fun q => W.tensor.pair q (damp x (x.F.expVec f.2.val))) (hU _)
  apply finiteCount_of_commute_damp (U := unitaryOp (W.rotate g a)) _ hv
  intro u
  apply W.split.injective
  change W.split (W.rotate g a (damp x u)) = W.split (damp x (W.rotate g a u))
  rw [W.controlled g hg a, controlled_split_damp W, controlled_split_damp W, W.controlled g hg a]
  exact DFunLike.congr_fun hLT (W.split u)

end QG.Scalar.Evaporation.ClockJoinCountTransport
