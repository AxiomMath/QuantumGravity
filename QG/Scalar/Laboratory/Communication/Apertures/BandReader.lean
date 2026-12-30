import QG.Scalar.Laboratory.Communication.Apertures.BandCoherent
import QG.Scalar.Laboratory.Communication.Apertures.BandExtension
import QG.Scalar.Laboratory.Communication.Apertures.BandIntertwine
import QG.Scalar.Laboratory.Communication.Apertures.BandMass
import QG.Scalar.Laboratory.Communication.Apertures.BandSelect

/-! A single contraction for every choice of the labelled selector at a
dyad. Its adjoint intertwines the bounded low operations before selection. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

structure BandReader (x : Realized c) (S : Sectors x.H) (j : ℕ)
    (T : x.H.E →L[ℂ] FrameSpace x.H) : Prop where
  bound : ‖T‖ ≤ 1
  coherent : BandCoherentLaw (x := x) S j T
  selected : ∀ (D : Labels x j) (v : x.H.E), ⇑(T (D.U v)) =ᵐ[volume] D.atFrame v

theorem exists_bandReader (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hj : SeparatedBands x j) :
    ∃ T : x.H.E →L[ℂ] FrameSpace x.H, BandReader x S j T := by
  have hRead (f : Amp) (hf : Amplitude f) : ∃ u, BandRead x j (S.expVec f) u := by
    obtain ⟨h, g, hh, hg, hhV, hgV, rfl⟩ := split_coherent_labels (lowRegion_measurable x) hf
    exact ⟨_, bandRead_expVec_sum S hF hj hh hg hhV hgV⟩
  obtain ⟨T, hN, hT⟩ := exists_bandRead_contraction x j S
    (fun _ _ => bandRead_sq_norm_le hj) hRead
  refine ⟨T, hN, ?_, fun D v => hT _ _ (bandRead_selected D v hj.1)⟩
  intro h g hh hg hhV hgV
  refine (hT _ _ (bandRead_expVec_sum S hF hj hh hg hhV hgV)).trans ?_
  filter_upwards with X
  simp only [bandProfile, smul_smul, bandScalar, integral_smul_const]

theorem BandCommutes.adjoint {H : Hilbert} {S : Sectors H} {V : Set Space3} {Q : Op H}
    (hQ : BandCommutes S V Q) : BandCommutes S V Q.adjoint := by
  intro f hf hfV v
  apply ext_inner_left ℂ
  intro u
  have hMove (u v : H.E) : ⟪u, S.displacement f v⟫_ℂ = ⟪S.displacement (-f) u, v⟫_ℂ := by
    rw [← S.displacement_symm hf]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (S.displacement f).inner_map_map ((S.displacement f).symm u) v
  have hneg : ∀ᵐ k ∂volume, k ∈ V → (-f) k = 0 :=
    hfV.mono fun k hk h => by rw [Pi.neg_apply, hk h, neg_zero]
  rw [ContinuousLinearMap.adjoint_inner_right, hMove, hMove,
    ContinuousLinearMap.adjoint_inner_right, hQ _ (amplitude_neg hf) hneg]

variable {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}

theorem BandReader.adjoint_bound (hT : BandReader x S j T) (u : FrameSpace x.H) :
    ‖T.adjoint u‖ ≤ ‖u‖ := by
  refine (T.adjoint.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact hT.bound

theorem BandReader.insert (hT : BandReader x S j T) {Q : Op x.H}
    (hQ : BandCommutes S (lowRegion x) Q) (u : FrameSpace x.H) :
    Q (T.adjoint u) = T.adjoint (Q.compLp u) := by
  apply ext_inner_left ℂ
  intro v
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, band_intertwine S T hT.coherent _ hQ.adjoint,
    L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Q.adjoint.coeFn_compLp (T v), Q.coeFn_compLp u] with X ha h
  rw [ha, h, ContinuousLinearMap.adjoint_inner_left]

end QG.Scalar.Measurements.Laboratory
