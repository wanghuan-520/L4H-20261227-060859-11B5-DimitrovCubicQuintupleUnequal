import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace DimitrovNormExclusion

/-- The norm from factoring the sum of two cubes has no nontrivial zero over
a prime field of order 2 modulo 3. The proof includes p = 2. -/
theorem norm_eq_zero {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    (u v : ZMod p) (h : u ^ 2 - u * v + v ^ 2 = 0) :
    u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · rw [hv] at h
    simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    exact ⟨by_contra fun hu => pow_ne_zero _ hu h, hv⟩
  · let a := -u / v
    have hu3 : u ^ 3 + v ^ 3 = 0 := by
      calc
        u ^ 3 + v ^ 3 = (u + v) * (u ^ 2 - u * v + v ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    have ha3 : a ^ 3 = 1 := by
      dsimp only [a]
      rw [div_pow, neg_pow]
      norm_num
      apply (div_eq_iff (pow_ne_zero _ hv)).2
      linear_combination -hu3
    have ha : a ≠ 0 := by
      intro h0
      rw [h0] at ha3
      norm_num at ha3
    have hpower := ZMod.pow_card_sub_one_eq_one ha
    have hp' : p - 1 = 3 * (p / 3) + 1 := by omega
    rw [hp', pow_succ, pow_mul, ha3, one_pow, one_mul] at hpower
    have hu : u = -v := by
      have hneg := (div_eq_iff hv).mp (show -u / v = 1 from hpower)
      linear_combination -hneg
    have hp3 : (3 : ZMod p) ≠ 0 := by
      intro hz
      have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast hz)
      have he : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd |>.resolve_left
        (Fact.out : p.Prime).ne_one
      omega
    have h3 : (3 : ZMod p) * v ^ 2 = 0 := by
      rw [hu] at h
      linear_combination h
    exact (pow_ne_zero 2 hv ((mul_eq_zero.mp h3).resolve_left hp3)).elim

theorem no_prime_dvd_primitive_norm {p u v : ℕ} (hp : p.Prime)
    (hmod : p % 3 = 2) (hcop : Nat.Coprime u v) :
    ¬ p ∣ (u ^ 2 + v ^ 2 - u * v) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hdiv
  have huv : u * v ≤ u ^ 2 + v ^ 2 := by
    zify
    nlinarith [sq_nonneg ((u : ℤ) - (v : ℤ))]
  have h0 : ((u ^ 2 + v ^ 2 - u * v : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).2 hdiv
  push_cast [Nat.cast_sub huv] at h0
  have hf : (u : ZMod p) ^ 2 - (u : ZMod p) * v + (v : ZMod p) ^ 2 = 0 := by
    linear_combination h0
  obtain ⟨hu, hv⟩ := norm_eq_zero hmod (u : ZMod p) (v : ZMod p) hf
  have hdu := (ZMod.natCast_eq_zero_iff u p).mp hu
  have hdv := (ZMod.natCast_eq_zero_iff v p).mp hv
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdu hdv)

#print axioms DimitrovNormExclusion.norm_eq_zero
#print axioms DimitrovNormExclusion.no_prime_dvd_primitive_norm

end DimitrovNormExclusion
