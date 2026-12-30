import QG.Scalar.BlackHoles.Barriers.RadialWaves.StaticProfileFree

/-! The stationary two-port covariance on the free exterior. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped ComplexConjugate

namespace QG.Scalar.Barriers

/-- Transmission and reflection at the free end exhaust one port. -/
theorem taper_free_port_balance (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {k : ℝ} (hk : 0 < k) :
    ‖(conj (d.A i k))⁻¹‖^2 + ‖conj (d.B i k)/conj (d.A i k)‖^2 = 1 := by
  have hA : ‖d.A i k‖ ≠ 0 := (zero_lt_one.trans_le (taper_A_lower d hi hk)).ne'
  have hflux := (d.jost i hi k hk).2.2.2.2
  rw [norm_inv,norm_div,Complex.norm_conj,Complex.norm_conj,inv_pow,div_pow,
    ← one_div,← add_div,div_eq_one_iff_eq (pow_ne_zero _ hA)]
  linarith only [hflux]

private theorem freeProfile_mul_conj (k u v : ℝ) :
    cis (-k*u) * conj (cis (-k*v)) = cis (-k*(u-v)) := by
  rw [show conj (cis (-k*v)) = cis (-(-k*v)) by simp [cis,← Complex.exp_conj]]
  simp only [cis,← Complex.exp_add,← mul_add,← Complex.ofReal_add]
  congr 2
  ring

/-- Adding the two ground-state ports gives exactly unit coefficients
on the two direct null phases. Only the crossed phases carry a
reflection coefficient. -/
theorem profileWave_free_ground (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {k : ℝ} (hk : 0 < k) {p q : Plane} (hp : 3*d.D/4 ≤ p.2) (hq : 3*d.D/4 ≤ q.2) :
    let u (z : Plane) := z.1-tortoise z.2
    let v (z : Plane) := z.1+tortoise z.2
    let B := conj (d.B i k)/conj (d.A i k)
    profileWave d i k true p * conj (profileWave d i k true q) +
      profileWave d i k false p * conj (profileWave d i k false q) =
      (cis (-k*(u p-u q)) + cis (-k*(v p-v q)) +
        B*cis (-k*(u p-v q)) + conj B*cis (-k*(v p-u q))) / (4*Real.pi*k : ℝ) := by
  dsimp only
  rw [profileWave_free_hole d hi hk hp,profileWave_free_hole d hi hk hq,
    profileWave_free_in d hi hk hp,profileWave_free_in d hi hk hq]
  let T := (conj (d.A i k))⁻¹
  let B := conj (d.B i k)/conj (d.A i k)
  let K : ℂ := ↑(Real.sqrt (4*Real.pi*k))
  have hK : K * K = ((4*Real.pi*k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (by positivity))
  have hconjK : conj K = K := Complex.conj_ofReal _
  have hbalance : T*conj T + B*conj B = 1 := by
    simpa only [Complex.mul_conj',← Complex.ofReal_add,← Complex.ofReal_pow,← Complex.ofReal_one]
      using congrArg Complex.ofReal (taper_free_port_balance d hi hk)
  let up := cis (-k*(p.1-tortoise p.2))
  let uq := cis (-k*(q.1-tortoise q.2))
  let vp := cis (-k*(p.1+tortoise p.2))
  let vq := cis (-k*(q.1+tortoise q.2))
  change up/(conj (d.A i k)*K) * conj (uq/(conj (d.A i k)*K)) +
    ((vp+B*up)/K)*conj ((vq+B*uq)/K) =
    (cis (-k*(p.1-tortoise p.2-(q.1-tortoise q.2)))+cis (-k*(p.1+tortoise p.2-(q.1+tortoise q.2)))+
      B*cis (-k*(p.1-tortoise p.2-(q.1+tortoise q.2)))+
        conj B*cis (-k*(p.1+tortoise p.2-(q.1-tortoise q.2))))/((4*Real.pi*k : ℝ):ℂ)
  rw [← div_div (a := up), ← div_div (a := uq)]
  change ((up*T)/K)*conj ((uq*T)/K) + ((vp+B*up)/K)*conj ((vq+B*uq)/K) = _
  simp only [map_div₀, hconjK, map_mul, map_add, div_mul_div_comm, ← add_div, hK]
  rw [← freeProfile_mul_conj k (p.1-tortoise p.2) (q.1-tortoise q.2),
    ← freeProfile_mul_conj k (p.1+tortoise p.2) (q.1+tortoise q.2),
    ← freeProfile_mul_conj k (p.1-tortoise p.2) (q.1+tortoise q.2),
    ← freeProfile_mul_conj k (p.1+tortoise p.2) (q.1-tortoise q.2)]
  change _ = (up*conj uq + vp*conj vq + B*(up*conj vq) + conj B*(vp*conj uq)) / _
  congr 1
  linear_combination up*conj uq*hbalance

/-- In the free exterior the thermal excess of the horizon port is
purely outgoing. Its spectral amplitude is the same `capped` used by
the loss law. -/
theorem profileWave_free_thermal (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {k : ℝ} (hk : 0 < k) {p q : Plane} (hp : 3*d.D/4 ≤ p.2) (hq : 3*d.D/4 ≤ q.2) :
    (2*thermal k : ℝ) * (profileWave d i k true p * conj (profileWave d i k true q)) =
      (capped d i k/(2*Real.pi*k) : ℝ) *
        cis (-k*((p.1-tortoise p.2)-(q.1-tortoise q.2))) := by
  rw [profileWave_free_hole d hi hk hp,profileWave_free_hole d hi hk hq]
  let A := conj (d.A i k)
  let R : ℝ := Real.sqrt (4*Real.pi*k)
  let up := cis (-k*(p.1-tortoise p.2))
  let uq := cis (-k*(q.1-tortoise q.2))
  have hR : 0 ≤ 4*Real.pi*k := by positivity
  have hT : A⁻¹*conj A⁻¹ = (‖(d.A i k)⁻¹‖^2 : ℝ) := by
    simp only [A,Complex.mul_conj',norm_inv,Complex.norm_conj,Complex.ofReal_pow]
  change (↑(2*thermal k) : ℂ) * (up/(A*R)*conj (uq/(A*R))) = _
  rw [← freeProfile_mul_conj, ← div_div (a := up), ← div_div (a := uq)]
  simp only [div_eq_mul_inv,map_mul, map_inv₀,Complex.conj_ofReal]
  rw [show up*A⁻¹*(R:ℂ)⁻¹*(conj uq*(conj A)⁻¹*(R:ℂ)⁻¹) =
    (A⁻¹*conj A⁻¹)*((R:ℂ)*(R:ℂ))⁻¹*(up*conj uq) by rw [map_inv₀,mul_inv]; ring,
    hT,← Complex.ofReal_mul,Real.mul_self_sqrt hR]
  simp only [capped,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  change (2 * (thermal k : ℂ)) * ((‖(d.A i k)⁻¹‖ : ℂ)^2 *
    ((4:ℂ)*Real.pi*k)⁻¹ * (up*conj uq)) =
      (‖(d.A i k)⁻¹‖ : ℂ)^2 * (thermal k : ℂ) * (2*(Real.pi:ℂ)*k)⁻¹ * (up*conj uq)
  ring

end QG.Scalar.Barriers
