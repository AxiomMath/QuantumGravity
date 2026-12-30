import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalFactor
import QG.Scalar.Fields.Probes.Moments.ResponseSpinShell
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct

/-! Exact spin-shell events on the exterior leg of the physical Fock split. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel

variable {X : Type} [MeasurableSpace X]

/-- Deleting the occupied active legs leaves this spin-shell observable
unchanged. The exterior tuple retains each original momentum and spin. -/
def SpinShellObservable.ignoresActive (A : SpinShellObservable X) (V : Set Space3) : Prop :=
  ∀ {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (k : Shell n) (σ : Spins n),
    (∀ i, k (e (.inl i)) ∉ V) → (∀ j, k (e (.inr j)) ∈ V) →
      A.value k σ = A.value (k ∘ e ∘ Sum.inl) (σ ∘ e ∘ Sum.inl)

end QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Witness QG.Scalar.Records QG.Canonical
open QG.Scalar.Microscopic.BandFockProduct
open private outsideHilbert housingSectors frequencySplit_exists
  from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulse_adjoint_exterior_displacement from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocal

variable {X : Type} [MeasurableSpace X] {c : Constants}

private theorem impulse_spin_partition {x : Realized c}
    (A : SpinShellObservable X) {D : Set X} (hD : MeasurableSet D) (v : x.H.E) :
    (A.spectral (housingSectors x)).P D v + (A.spectral (housingSectors x)).P Dᶜ v = v := by
  let S := housingSectors x
  let P := (A.spectral S).P D
  let Q := (A.spectral S).P Dᶜ
  apply S.ext
  intro n
  filter_upwards [A.event S D hD v n, A.event S Dᶜ hD.compl v n, S.wave_add n (P v) (Q v)]
    with k hp hq hsum
  funext σ
  rw [hsum]
  change S.wave n (P v) k σ + S.wave n (Q v) k σ = _
  rw [hp σ, hq σ]
  by_cases h : A.value k σ ∈ D <;> simp [h]

set_option maxHeartbeats 950000 in
private theorem impulse_spin_left {x : Realized c} {V : Set Space3} (hV : MeasurableSet V)
    (A : SpinShellObservable X) (hA : A.ignoresActive V) {D : Set X} (hD : MeasurableSet D) :
    let S := housingSectors x
    let J := (frequencySplit_exists S hV).choose
    ∃ L : Op (outsideHilbert S V), (A.spectral S).P D = J.left.pull L := by
  intro S J
  let E := A.spectral S
  let P := E.P D
  let Q := E.P Dᶜ
  have hMask {I : Set X} (hI : MeasurableSet I) {v : x.H.E} (hv : v ∈ sharpOffBand S V) :
      E.P I v ∈ sharpOffBand S V := by
    apply sharpOffBand_mem_of_wave S hV
    intro n
    have hw := impulse_active_wave S hV.compl (v := v) (by simpa only [compl_compl] using hv) n
    filter_upwards [A.event S I hI v n, hw] with k hk hw σ hσ j
    exact hw σ (fun h => hσ (by rw [hk σ]; split_ifs <;> simp [h])) j
  let L : Op (outsideHilbert S V) :=
    ((sharpOffBand S V).orthogonalProjectionOnto.comp P).comp (sharpOffBand S V).subtypeL
  refine ⟨L, ?_⟩
  apply onTotal (pairTotal J)
  rintro ⟨u,v⟩
  let p : (outsideHilbert S V).E := ⟨P u, hMask hD u.property⟩
  let q : (outsideHilbert S V).E := ⟨Q u, hMask hD.compl u.property⟩
  have hp : L u = p := by
    apply Subtype.ext
    exact (sharpOffBand S V).starProjection_eq_self_iff.mpr p.property
  have hs : p + q = u := by
    apply Subtype.ext
    exact impulse_spin_partition A hD (u : x.H.E)
  have hRight : InRegion x V (v : x.H.E) :=
    impulse_active_wave S hV v.property
  have hExterior (I : Set X) (hI : MeasurableSet I) :
      BodyPlacement.Supported x (E.P I u)
        (fun _ k σ => (∀ j, k j ∈ Vᶜ) ∧ A.value k σ ∈ I) := by
    intro n
    have hWave := impulse_active_wave S hV.compl (v := E.P I u)
      (by simpa only [compl_compl] using hMask hI u.property) n
    filter_upwards [hWave, A.event S I hI (u : x.H.E) n] with k hk he σ hn
    change S.wave n (E.P I u) k σ ≠ 0 at hn
    refine ⟨hk σ hn, ?_⟩
    by_contra hh
    exact hn ((he σ).trans (ite_eq_right hh))
  have hJoin (I : Set X) (hI : MeasurableSet I) :
      BodyPlacement.Supported x
        (J.pair ⟨E.P I u, hMask hI u.property⟩ v) (fun _ k σ => A.value k σ ∈ I) := by
    have hL : InRegion x Vᶜ (E.P I u) := fun n =>
      (hExterior I hI n).mono fun _ hk σ hσ => (hk σ hσ).1
    have hJoin₀ := join_support hV hL hRight (hExterior I hI) hRight
    intro n
    have hj := hJoin₀ n
    change ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n (J.pair ⟨E.P I u, hMask hI u.property⟩ v) k σ ≠ 0 → _ at hj
    filter_upwards [hj] with k hk σ hσ
    obtain ⟨m,l,e,he,hv⟩ := hk σ hσ
    rw [hA e k σ he.1 hv]
    exact he.2
  have hDrop : P (J.pair q v) = 0 := by
    apply (A.event_zero_iff S hD _).mpr
    intro n
    filter_upwards [hJoin Dᶜ hD.compl n] with k hk σ hσ
    by_contra hn
    exact (hk σ hn) hσ
  have hKeep : P (J.pair p v) = J.pair p v := by
    have hzero : Q (J.pair p v) = 0 := by
      apply (A.event_zero_iff S hD.compl _).mpr
      intro n
      filter_upwards [hJoin D hD n] with k hk σ hσ
      by_contra hn
      exact hσ (hk σ hn)
    have hsum := impulse_spin_partition A hD (J.pair p v)
    change P (J.pair p v) + Q (J.pair p v) = _ at hsum
    rwa [hzero, add_zero] at hsum
  have hPair : J.pair u v = J.pair p v + J.pair q v := by
    have h := map_add (pairWith J v) p q
    rw [hs] at h
    exact h
  change P (J.pair u v) = J.left.pull L (J.pair u v)
  rw [J.first, hp, hPair, map_add, hDrop, hKeep, add_zero]

/-- A local unitary and its adjoint preserve every measurable exterior
spin-shell event on arbitrary physical incident vectors. -/
theorem impulse_spin_event_of_local {x : Realized c} {V : Set Space3} (hV : MeasurableSet V)
    (U : Unitary x.H x.H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U ((housingSectors x).displacement f v) = (housingSectors x).displacement f (U v))
    (A : SpinShellObservable X) (hA : A.ignoresActive V)
    {D : Set X} (hD : MeasurableSet D) (v : x.H.E) :
    let P := (A.spectral (housingSectors x)).P D
    P (U v) = U (P v) ∧ P (U.symm v) = U.symm (P v) := by
  intro P
  let S := housingSectors x
  let J := (frequencySplit_exists S hV).choose
  obtain ⟨L,hL⟩ := impulse_spin_left hV A hA hD (x := x)
  have hComm (W : Unitary x.H x.H)
      (hW : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ w,
        W (S.displacement f w) = S.displacement f (W w)) :
      P (W v) = W (P v) := by
    obtain ⟨R,hR,_⟩ := impulse_local_split S hV (unitaryOp W) hW
      (fun _ hw => impulse_local_preserves_active S hV W hW hw)
    change P = J.left.pull L at hL
    change unitaryOp W = J.right.pull R at hR
    change (P * unitaryOp W) v = (unitaryOp W * P) v
    rw [hL, hR, (split_commute J L R).eq]
  exact ⟨hComm U hU, hComm U.symm (impulse_adjoint_exterior_displacement S U hU)⟩

private theorem impulse_housing_eq (x : Realized c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) : housingSectors x = S := by
  have h : (housingSectors x).wave = S.wave := congrArg Fock.wave hF
  generalize housingSectors x = T at h ⊢
  cases S
  cases T
  cases h
  rfl

/-- Exact exterior spin-shell locality of the physical signed cut kick. -/
theorem shifted_impulse_spin_event {x : Realized c} (a : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (B : WhiteBasis) {δ R L : ℝ} (hδ : 0 < δ)
    (hR : 0 ≤ R) (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hBand : ∀ k, ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (t : ℝ)
    {V : Set Space3} (hV : MeasurableSet V) (hSub : impulseAnnulus δ R L ⊆ V)
    (A : SpinShellObservable X) (hA : A.ignoresActive V)
    {D : Set X} (hD : MeasurableSet D) (v : x.H.E) :
    let U := a.W S B (dilate L ((L*t) • f))
    let P := (A.spectral S).P D
    P (U v) = U (P v) ∧ P (U.symm v) = U.symm (P v) := by
  intro U P
  have he := impulse_housing_eq x S hF
  have hU (u : Amp) (hu : Amplitude u) (huV : ∀ᵐ k ∂volume, k ∈ V → u k = 0) (w : x.H.E) :
      U ((housingSectors x).displacement u w) = (housingSectors x).displacement u (U w) := by
    rw [he]
    exact impulse_exterior_displacement a S B hδ hR hL hf hBand t hu
      (huV.mono fun _ hk hin => hk (hSub hin)) w
  simpa only [he] using impulse_spin_event_of_local hV U hU A hA hD v

end QG.Scalar.Dynamics.Radiation
