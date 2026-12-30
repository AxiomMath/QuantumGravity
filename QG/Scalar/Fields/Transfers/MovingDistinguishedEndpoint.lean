import QG.Scalar.Fields.Transfers.MovingDistinguishedDivided

/-! Linear endpoint columns for the divided distinguished operator. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private raw_add_ae raw_smul_ae from QG.Boson.Removal.Bounded
open private movingDistinguishedJoin_preserving from QG.Scalar.Fields.Transfers.MovingDistinguishedCoordinates

variable {H : Hilbert}

/-- The weighted removal is linear on the actual sector waves. Any
bounded preparation that provides sectorwise square integrability
therefore defines a linear endpoint column. -/
theorem movingDistinguished_endpoint_column (S : Sectors H) (P : Op H) (w s : Space3 → ℝ)
    (d n : ℕ) :
    let μ := (movingDistinguishedActiveMeasure d).prod ((volume : Measure Space3).prod (dm n))
    let f (u : H.E) := movingDistinguishedDividedWave (d := d) (n := n) w s
      (S.wave (1+(d+n)) (P u))
    (∀ u, MemLp (f u) 2 μ) →
      ∃ A : H.E →ₗ[ℂ] Lp ℂ 2 μ, ∀ u, (A u : MovingDistinguishedActive d × (Space3 × Modes n) → ℂ)
        =ᵐ[μ] f u := by
  intro μ f h
  let R (u : H.E) := (h u).toLp (f u)
  have hRep (u : H.E) :
      (R u : MovingDistinguishedActive d × (Space3 × Modes n) → ℂ) =ᵐ[μ] f u :=
    (h u).coeFn_toLp
  let A : H.E →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := R
      map_add' := by
        intro u v
        apply Lp.ext
        have hWave := (movingDistinguishedJoin_preserving d n).quasiMeasurePreserving.ae
          (raw_add_ae S 1 (d+n) (P u) (P v))
        filter_upwards [hRep (u+v),hRep u,hRep v,Lp.coeFn_add (R u) (R v),hWave] with p h₁ h₂ h₃ h₄ hp
        simp only [h₁,h₂,h₃,h₄,Pi.add_apply,f,movingDistinguishedDividedWave,
          movingDistinguishedSoftWave,movingDistinguishedCoordinates,movingDistinguishedWave,
          map_add,hp,mul_add]
      map_smul' := by
        intro c v
        apply Lp.ext
        have hWave := (movingDistinguishedJoin_preserving d n).quasiMeasurePreserving.ae
          (raw_smul_ae S 1 (d+n) c (P v))
        filter_upwards [hRep (c • v),hRep v,Lp.coeFn_smul c (R v),hWave] with p h₁ h₂ h₃ hp
        simp only [h₁,h₂,h₃,Pi.smul_apply,f,movingDistinguishedDividedWave,
          movingDistinguishedSoftWave,movingDistinguishedCoordinates,movingDistinguishedWave,
          map_smul,hp,RingHom.id_apply,smul_eq_mul]
        ring }
  exact ⟨A,hRep⟩

end QG.Scalar.Fields
