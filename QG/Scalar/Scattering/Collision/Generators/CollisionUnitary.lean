import QG.Canonical.Scattering
import QG.Spectral.Translations

/-! Unitary collision phases and the exact composition of the two wave maps. -/

noncomputable section
open Filter

namespace QG.Scalar.Scattering
open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

/-- The unitary spectral phase of the collision generator. -/
def collisionUnitary (x : Realized c) (t : ℝ) : Unitary x.H x.H :=
  Spectral.unitaryPhase x.K (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])

@[simp] theorem collisionUnitary_apply (x : Realized c) (t : ℝ) (v : x.H.E) :
    collisionUnitary x t v = collision x t v := rfl

theorem collision_add (x : Realized c) (t s : ℝ) (v : x.H.E) :
    collision x t (collision x s v) = collision x (t + s) v := by
  change x.K.bounded (wave t) (x.K.bounded (wave s) v) = x.K.bounded (wave (t + s)) v
  rw [boundedMul x.K (waveBB t) (waveBB s), waveAdd]

/-- The collision phase is the identity on the vacuum and one-particle sectors. -/
theorem collision_low {p : Packets x} {A : CollisionData} {full : Bool}
    (h : GeneratorLaw p A full) (t : ℝ) {v : x.H.E} (hv : finiteCount x 1 v) :
    collision x t v = v := by
  have hz := (graphZero x.K freqMeas).mp (h.2.2.2 v hv)
  change x.K.bounded (wave t) v = v
  refine (boundedCongr x.K (waveBB t) bbOne ?_).trans (boundedOne x.K v)
  filter_upwards [hz] with e he
  have he₀ : e = 0 := Complex.ofReal_eq_zero.mp he
  simp [he₀, wave]

/-- The collision half-phase followed by the inverse energy identification. -/
def waveUnitary (x : Realized c) (out : Bool) : Unitary x.H x.H :=
  (collisionUnitary x (if out then -1 / 2 else 1 / 2)).trans x.energyMap.symm

@[simp] theorem waveUnitary_apply (x : Realized c) (out : Bool) (v : x.H.E) :
    waveUnitary x out v = waveMap x out v := rfl

theorem waveUnitary_comp (x : Realized c) (v : x.H.E) :
    (waveUnitary x true).symm (waveUnitary x false v) = collision x 1 v := by
  apply (waveUnitary x true).injective
  rw [(waveUnitary x true).apply_symm_apply, waveUnitary_apply, waveUnitary_apply]
  change x.energyMap.symm (collision x (1 / 2) v) =
    x.energyMap.symm (collision x (-1 / 2) (collision x 1 v))
  rw [collision_add]
  norm_num

end QG.Scalar.Scattering
