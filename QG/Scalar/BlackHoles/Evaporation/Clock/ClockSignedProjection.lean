import QG.Scalar.BlackHoles.Evaporation.Clock.ClockHilbertPlancherel

/-! The restored resident clock on the two original signed arms, using the
same sections as the packed radial error. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexConjugate

namespace QG.Scalar.Evaporation.ClockSignedProjection

open QG.Scalar.Microscopic ClockPolygonPlaces ClockPackedRetention ClockPackedVectorRetention
open private radialWindow packingPlateau from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private guardedRecoil_memLp from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces
open QG.Canonical.PartnerEntry (scalarFourier)
open QG.Canonical.BH.IdleLaw (Placement Chart Link Live radialInverse places fieldContinued Table RecoilSpace)

variable {s : IdleLaw.Setting} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

private theorem keySection_cast (p : Packed s) (K : PackedRadialKeys s) (hn : p.n = K.n)
    (hkey : ∀ j : Fin p.n, p.key j = (K.vector (j.cast hn) : Wave))
    (a : Fin p.n → E) (η : ℝ) :
    keySection p a η = ∑ j, K.vector j η • a (j.cast hn.symm) := by
  unfold keySection
  exact (Finset.sum_equiv (finCongr hn) (fun _ => by simp)
    (fun j _ => by simp [hkey j, finCongr_apply])).trans rfl

private theorem bins_read (p : Packed s) (K : PackedRadialKeys s) (h : PackedRadialBins.Margin s)
    (hn : p.n = K.n) (hkey : ∀ j : Fin p.n, p.key j = (K.vector (j.cast hn) : Wave))
    (hb : p.bins = PackedRadialBins.bins s)
    (hbin : ∀ j : Fin p.bins, p.I j = PackedRadialBins.interval s (j.cast hb))
    (a : Fin p.n → E) :
    ∀ᵐ η ∂volume, (∑ j, (p.I j).indicator (keySection p a) η) = keySection p a η := by
  have hA : keySection p a = fun η => ∑ j, K.vector j η • a (j.cast hn.symm) :=
    funext (keySection_cast p K hn hkey a)
  filter_upwards [bins_recover_keys K h (fun j => a (j.cast hn.symm))] with η hη
  rw [hA]
  refine Eq.trans ?_ hη
  exact Finset.sum_equiv (finCongr hb) (fun _ => by simp)
    (fun j _ => by rw [hbin j, finCongr_apply])

private theorem projection_of_moments {H : Hilbert}
    (p : Packed s) (K : PackedRadialKeys s) (hn : p.n = K.n)
    (hkey : ∀ j : Fin p.n, p.key j = (K.vector (j.cast hn) : Wave)) (u : ℝ → H.E) (η : ℝ) :
    keySection p (fun j => moment (p.key j) u) η = projected K u η := by
  rw [keySection_cast p K hn hkey]
  unfold projected
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hkey (j.cast hn.symm), Fin.cast_cast, Fin.cast_eq_self]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {P : Body.Calibration b} {Y : Body.Assignment f P}
  {T : Table B} {D : Placement Y T} {L : Chart D}
  (N : Link D L) (key : Live B)

/-- On each resident word, the actual signed outgoing read restores the
guarded incoming Fourier section projected onto the original radial
keys. The signed arms are recombined before any clock or tape cut. -/
theorem resident_unmix_of_places
    (K : PackedRadialKeys key.val) (h : PackedRadialBins.Margin key.val)
    (hn : (T.atKey key).packed.n = K.n) (hkey : ∀ j : Fin (T.atKey key).packed.n, (T.atKey key).packed.key j = (K.vector (j.cast hn) : Wave))
    (hb : (T.atKey key).packed.bins = PackedRadialBins.bins key.val)
    (hbin : ∀ j : Fin (T.atKey key).packed.bins, (T.atKey key).packed.I j = PackedRadialBins.interval key.val (j.cast hb))
    (a : Fin 2) (m n : ℕ) (v out : x.H.E)
    (hplace : places (N.source key) (N.image key) v out) :
    ∀ᵐ g ∂(T.atKey key).frame.μ,
      ∃ u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H,
        (∀ e, ⇑(u e) =ᵐ[volume] fieldContinued (N.source key) v g e (.resident a m n)) ∧
        ∀ σ β : Bool, ∀ᵐ k ∂volume, ∀ᵐ η ∂volume,
          (∑ e : Bool, conj (scalarFourier (σ,e) β) •
            radialInverse N key (.resident a m n) g (σ,e) k η out) =
            projected K (guardedRecoil key (N.source key) (u (σ,β)) k) η := by
  have hLp (j : Fin (T.atKey key).packed.n) : MemLp ((T.atKey key).packed.key j) 2 volume := hkey j ▸ Lp.memLp (K.vector (j.cast hn))
  filter_upwards [resident_of_places N key a m n v out hLp hplace] with g hg
  obtain ⟨u, hu, hr⟩ := hg
  refine ⟨u, hu, fun σ β => ?_⟩
  filter_upwards [eventually_all.mpr (fun e : Bool => hr (σ,e))] with k hk
  let coeff := signedCoefficients key (N.source key) u k
  filter_upwards [eventually_all.mpr hk,
    eventually_all.mpr (fun e : Bool => bins_read (T.atKey key).packed K h hn hkey hb hbin (coeff (σ,e)))] with η hη hbη
  have he (e : Bool) :
      radialInverse N key (.resident a m n) g (σ,e) k η out = keySection (T.atKey key).packed (coeff (σ,e)) η :=
    (hη e).trans (hbη e)
  rw [show (∑ e : Bool, conj (scalarFourier (σ,e) β) • radialInverse N key (.resident a m n)
      g (σ,e) k η out) = ∑ e : Bool, conj (scalarFourier (σ,e) β) • keySection (T.atKey key).packed (coeff (σ,e)) η
    from Finset.sum_congr rfl fun e _ => congrArg _ (he e)]
  exact (keySection_signed_unmix key (N.source key) u k η σ β).trans
    (projection_of_moments (T.atKey key).packed K hn hkey _ η)

/-- The departed read gives the same radial projection. The installed
inverse has already removed the physical departure phase. -/
theorem spent_unmix_of_places
    (K : PackedRadialKeys key.val)
    (hn : (T.atKey key).packed.n = K.n) (hkey : ∀ j : Fin (T.atKey key).packed.n, (T.atKey key).packed.key j = (K.vector (j.cast hn) : Wave))
    (a : Fin 3) (date : Option ℕ) (v out : x.H.E)
    (hplace : places (N.source key) (N.image key) v out) :
    ∀ᵐ g ∂(T.atKey key).frame.μ,
      ∃ u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H,
        (∀ e, ⇑(u e) =ᵐ[volume] fieldContinued (N.source key) v g e (.departed a date)) ∧
        ∀ σ β : Bool, ∀ᵐ k ∂volume, ∀ᵐ η ∂volume,
          (∑ e : Bool, conj (scalarFourier (σ,e) β) •
            radialInverse N key (.departed a date) g (σ,e) k η out) =
            projected K (guardedRecoil key (N.source key) (u (σ,β)) k) η := by
  have hLp (j : Fin (T.atKey key).packed.n) : MemLp ((T.atKey key).packed.key j) 2 volume := hkey j ▸ Lp.memLp (K.vector (j.cast hn))
  filter_upwards [spent_of_places N key a date v out hLp hplace] with g hg
  obtain ⟨u, hu, hr⟩ := hg
  refine ⟨u, hu, fun σ β => ?_⟩
  filter_upwards [eventually_all.mpr (fun e : Bool => hr (σ,e))] with k hk
  filter_upwards [eventually_all.mpr hk] with η hη
  rw [show (∑ e : Bool, conj (scalarFourier (σ,e) β) • radialInverse N key (.departed a date)
      g (σ,e) k η out) = ∑ e : Bool, conj (scalarFourier (σ,e) β) •
        keySection (T.atKey key).packed (signedCoefficients key (N.source key) u k (σ,e)) η
    from Finset.sum_congr rfl fun e _ => congrArg _ (hη e)]
  exact (keySection_signed_unmix key (N.source key) u k η σ β).trans
    (projection_of_moments (T.atKey key).packed K hn hkey _ η)


/-- One radial comparison applies to all original slots before the
spatial inverse. The physical input is the plateau support of each
guarded recoil slice. The squared error uses the norm of the full
original spectator Hilbert space. -/
theorem read_error_of_places
    (K : PackedRadialKeys key.val) (h : PackedRadialBins.Margin key.val)
    (hn : (T.atKey key).packed.n = K.n)
    (hkey : ∀ j : Fin (T.atKey key).packed.n,
      (T.atKey key).packed.key j = (K.vector (j.cast hn) : Wave))
    (hb : (T.atKey key).packed.bins = PackedRadialBins.bins key.val)
    (hbin : ∀ j : Fin (T.atKey key).packed.bins,
      (T.atKey key).packed.I j = PackedRadialBins.interval key.val (j.cast hb))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (v out : x.H.E)
    (hplace : places (N.source key) (N.image key) v out)
    (hband : ∀ᵐ g ∂(T.atKey key).frame.μ,
      ∀ u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H,
        (∀ e, ⇑(u e) =ᵐ[volume] fieldContinued (N.source key) v g e z) →
        ∀ e, ∀ᵐ k ∂volume, ∀ᵐ η ∂volume, η ∉ packingPlateau key.val →
          guardedRecoil key (N.source key) (u e) k η = 0) :
    ∀ᵐ g ∂(T.atKey key).frame.μ,
      ∃ u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H,
        (∀ e, ⇑(u e) =ᵐ[volume] fieldContinued (N.source key) v g e z) ∧
        ∀ σ β : Bool, ∀ᵐ k ∂volume,
          (∫ η, ‖guardedRecoil key (N.source key) (u (σ,β)) k η -
            ∑ e : Bool, conj (scalarFourier (σ,e) β) • radialInverse N key z g (σ,e) k η out‖ ^ 2) ≤
            2 * ∫ t in (radialWindow key.val)ᶜ,
              ‖TerminalSpectatorTail.transform (guardedRecoil key (N.source key) (u (σ,β)) k) t‖ ^ 2 := by
  have hrestore :
      ∀ᵐ g ∂(T.atKey key).frame.μ,
        ∃ u : QG.Canonical.PartnerFrame.Signs → RecoilSpace x.H,
          (∀ e, ⇑(u e) =ᵐ[volume] fieldContinued (N.source key) v g e z) ∧
          ∀ σ β : Bool, ∀ᵐ k ∂volume, ∀ᵐ η ∂volume,
            (∑ e : Bool, conj (scalarFourier (σ,e) β) • radialInverse N key z g (σ,e) k η out) =
              projected K (guardedRecoil key (N.source key) (u (σ,β)) k) η := by
    cases z with
    | resident a m n => exact resident_unmix_of_places N key K h hn hkey hb hbin a m n v out hplace
    | departed a date => exact spent_unmix_of_places N key K hn hkey a date v out hplace
  filter_upwards [hrestore, hband] with g hg hb'
  obtain ⟨u, hu, hr⟩ := hg
  refine ⟨u, hu, fun σ β => ?_⟩
  filter_upwards [hr σ β, hb' u hu (σ,β),
    guardedRecoil_memLp key (N.source key) (u (σ,β))] with k hk hbk hLp
  exact ClockHilbertPlancherel.read_error K (PackedRadialBins.reserve_pos h) hLp hbk hk

end QG.Scalar.Evaporation.ClockSignedProjection
