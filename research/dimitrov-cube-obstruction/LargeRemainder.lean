import NormExclusion

namespace DimitrovNormExclusion

theorem prime_dvd_add_of_dvd_cubes {p t w : ℕ}
    (hp : p.Prime) (hmod : p % 3 = 2) (hd : p ∣ t ^ 3 + w ^ 3) :
    p ∣ t + w := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h : ((t : ZMod p) ^ 3 + (w : ZMod p) ^ 3) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (t ^ 3 + w ^ 3) p).2 hd
  have hfactor : ((t : ZMod p) + w) *
      ((t : ZMod p) ^ 2 - (t : ZMod p) * w + (w : ZMod p) ^ 2) = 0 := by
    linear_combination h
  apply (ZMod.natCast_eq_zero_iff (t + w) p).1
  push_cast
  rcases mul_eq_zero.mp hfactor with hsum | hnorm
  · exact hsum
  · obtain ⟨ht, hw⟩ := norm_eq_zero hmod _ _ hnorm
    simp [ht, hw]

theorem no_positive_cube_sum_of_large_prime {p N : ℕ}
    (hp : p.Prime) (hmod : p % 3 = 2) (hd : p ∣ N) (hsize : 4 * N < p ^ 3) :
    ¬ ∃ t w : ℕ, 0 < t ∧ 0 < w ∧ N = t ^ 3 + w ^ 3 := by
  rintro ⟨t, w, ht, hw, rfl⟩
  have hd' := prime_dvd_add_of_dvd_cubes hp hmod hd
  have hs := Nat.le_of_dvd (by omega : 0 < t + w) hd'
  have hcube := Nat.pow_le_pow_left hs 3
  have hbalance : (t + w)^3 ≤ 4 * (t^3 + w^3) := by
    zify
    nlinarith [mul_nonneg (sq_nonneg ((t : ℤ) - w)) (by positivity : 0 ≤ (t : ℤ) + w)]
  omega

set_option maxRecDepth 50000 in
theorem large_remainder_excluded :
    ¬ ∃ t w : ℕ, 0 < t ∧ 0 < w ∧ 27931569718017695906990 = t ^ 3 + w ^ 3 := by
  apply no_positive_cube_sum_of_large_prime (p := 2141225297)
  · norm_num
  · decide
  · decide
  · decide

#print axioms large_remainder_excluded

end DimitrovNormExclusion
