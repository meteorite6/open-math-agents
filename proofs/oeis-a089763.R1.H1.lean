import OMAReductions.R_oeis_a089763_R1

/-!
For each length from 2 through 100, the table supplies a decimal witness.
Large primes are checked by Lucas certificates, in order of increasing candidate.
The digit check uses only 4, 6, 8 and 9 at composite positions.
-/

namespace OMA.A089763

/-- Modular exponentiation that consumes one hexadecimal digit of the exponent at a time. -/
private def modPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n => (modPow p a fuel (n / 16) ^ 16 * a ^ (n % 16)) % p

private theorem modPow_cast (p a fuel n : ℕ) (hn : n < 16 ^ fuel) :
    (modPow p a fuel n : ZMod p) = (a : ZMod p) ^ n := by
  induction fuel generalizing n with
  | zero =>
    have hzero : n = 0 := by simpa using hn
    simp [modPow, hzero]
  | succ fuel ih =>
    have hdiv : n / 16 < 16 ^ fuel := by
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [pow_succ] using hn)
    simp only [modPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hdiv]
    rw [← pow_mul, ← pow_add, Nat.mul_comm (n / 16) 16, Nat.div_add_mod]

private def PrimeFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | (q, _) :: rest => q.Prime ∧ PrimeFactors rest

private theorem prime_factor_in_list {q : ℕ} (hq : q.Prime)
    (factors : List (ℕ × ℕ)) (hp : PrimeFactors factors)
    (hd : q ∣ (factors.map (fun f => f.1 ^ f.2)).prod) :
    ∃ e, (q, e) ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons f factors ih =>
    obtain ⟨r, e⟩ := f
    change r.Prime ∧ PrimeFactors factors at hp
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hp.1).mp (hq.dvd_of_dvd_pow hd)
      exact ⟨e, by simp [heq]⟩
    · obtain ⟨e, he⟩ := ih hp.2 hd
      exact ⟨e, List.mem_cons_of_mem _ he⟩

private def checkPowers (p a fuel : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  decide (modPow p a fuel (p - 1) = 1) &&
  factors.all (fun f => decide (modPow p a fuel ((p - 1) / f.1) % p ≠ 1 % p))

private theorem prime_of_lucas {p : ℕ} (a fuel : ℕ) (factors : List (ℕ × ℕ))
    (hbound : p - 1 < 16 ^ fuel)
    (hproduct : (factors.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hprime : PrimeFactors factors) (hchecked : checkPowers p a fuel factors = true) :
    p.Prime := by
  simp only [checkPowers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchecked
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← modPow_cast p a fuel _ hbound, hchecked.1, Nat.cast_one]
  · intro q hq hd
    obtain ⟨e, he⟩ := prime_factor_in_list hq factors hprime (by rwa [hproduct])
    have hb := (Nat.div_le_self (p - 1) q).trans_lt hbound
    rw [← modPow_cast p a fuel _ hb]
    intro h
    have hc : (modPow p a fuel ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_one] using h
    exact hchecked.2 (q, e) he ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hc)

private def decimalDigit (p i : ℕ) : ℕ :=
  p / 10 ^ i % 10

private def checkDigits (n p : ℕ) : Bool :=
  decide (10 ^ (n - 1) ≤ p ∧ p < 10 ^ n ∧ decimalDigit p (n - 1) = 1) &&
  decide (∀ i : Fin (n + 1), 2 ≤ i.val →
    if i.val.Prime then decimalDigit p (n - i.val) ∈ [2, 3, 5, 7]
    else decimalDigit p (n - i.val) ∈ [4, 6, 8, 9])

private theorem good_of_checked_digits {n p : ℕ} (hp : p.Prime)
    (hd : checkDigits n p = true) : OMA.S_oeis_a089763.Good n p := by
  simp only [checkDigits, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨hlo, hhi, hfirst⟩, hpositions⟩ := hd
  have hlength_le := (Nat.digits_length_le_iff (b := 10) (k := n) (by decide) p).2 hhi
  have hlength_gt := (Nat.lt_digits_length_iff (b := 10) (k := n - 1) (by decide) p).2 hlo
  have digit_eq (i : ℕ) : (Nat.digits 10 p).getD i 0 = decimalDigit p i :=
    Nat.getD_digits p i (by decide)
  refine ⟨hp, by omega, (digit_eq _).trans hfirst, ?_⟩
  intro k hk hkn
  rw [digit_eq]
  have h := hpositions ⟨k, Nat.lt_succ_of_le hkn⟩ hk
  change (if k.Prime then decimalDigit p (n - k) ∈ [2, 3, 5, 7]
    else decimalDigit p (n - k) ∈ [4, 6, 8, 9]) at h
  by_cases hprime : k.Prime
  · rw [if_pos hprime] at h
    have h' : (decimalDigit p (n - k)).Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> rw [h] <;> decide
    exact iff_of_true h' hprime
  · rw [if_neg hprime] at h
    have h' : ¬ (decimalDigit p (n - k)).Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> rw [h] <;> decide
    exact iff_of_false h' hprime

/- Certificates are ordered by candidate, so each large factor was checked earlier.
   `PLift` declarations keep the arithmetic checks sequential during elaboration. -/

set_option maxRecDepth 4096 in
private def certificate_1 : PLift (Nat.Prime
    100907) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (13, 1), (3881, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_2 : PLift (Nat.Prime
    101161) :=
  ⟨prime_of_lucas 13 5
    [(2, 3), (3, 2), (5, 1), (281, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_3 : PLift (Nat.Prime
    101611) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (3, 2), (5, 1), (1129, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_4 : PLift (Nat.Prime
    102499) :=
  ⟨prime_of_lucas 3 5
    [(2, 1), (3, 1), (11, 1), (1553, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_5 : PLift (Nat.Prime
    105533) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (7, 1), (3769, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_6 : PLift (Nat.Prime
    107137) :=
  ⟨prime_of_lucas 10 5
    [(2, 7), (3, 3), (31, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_7 : PLift (Nat.Prime
    109859) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (7, 2), (19, 1), (59, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_8 : PLift (Nat.Prime
    110581) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (3, 1), (5, 1), (19, 1), (97, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_9 : PLift (Nat.Prime
    121123) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (3, 3), (2243, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_10 : PLift (Nat.Prime
    121259) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (19, 1), (3191, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_11 : PLift (Nat.Prime
    121867) :=
  ⟨prime_of_lucas 3 5
    [(2, 1), (3, 1), (19, 1), (1069, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_12 : PLift (Nat.Prime
    124847) :=
  ⟨prime_of_lucas 5 5
    [(2, 1), (62423, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_13 : PLift (Nat.Prime
    130981) :=
  ⟨prime_of_lucas 6 5
    [(2, 2), (3, 1), (5, 1), (37, 1), (59, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_14 : PLift (Nat.Prime
    132967) :=
  ⟨prime_of_lucas 3 5
    [(2, 1), (3, 2), (83, 1), (89, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_15 : PLift (Nat.Prime
    134591) :=
  ⟨prime_of_lucas 13 5
    [(2, 1), (5, 1), (43, 1), (313, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_16 : PLift (Nat.Prime
    139397) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (34849, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_17 : PLift (Nat.Prime
    139619) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (69809, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_18 : PLift (Nat.Prime
    140939) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (7, 1), (10067, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_19 : PLift (Nat.Prime
    148429) :=
  ⟨prime_of_lucas 13 5
    [(2, 2), (3, 2), (7, 1), (19, 1), (31, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_20 : PLift (Nat.Prime
    154523) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (77261, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_21 : PLift (Nat.Prime
    157141) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (3, 4), (5, 1), (97, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_22 : PLift (Nat.Prime
    160841) :=
  ⟨prime_of_lucas 3 5
    [(2, 3), (5, 1), (4021, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_23 : PLift (Nat.Prime
    163673) :=
  ⟨prime_of_lucas 3 5
    [(2, 3), (41, 1), (499, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_24 : PLift (Nat.Prime
    163733) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (40933, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_25 : PLift (Nat.Prime
    165049) :=
  ⟨prime_of_lucas 7 5
    [(2, 3), (3, 1), (13, 1), (23, 2)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_26 : PLift (Nat.Prime
    167017) :=
  ⟨prime_of_lucas 5 5
    [(2, 3), (3, 1), (6959, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_27 : PLift (Nat.Prime
    167407) :=
  ⟨prime_of_lucas 5 5
    [(2, 1), (3, 1), (27901, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_28 : PLift (Nat.Prime
    168281) :=
  ⟨prime_of_lucas 6 5
    [(2, 3), (5, 1), (7, 1), (601, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_29 : PLift (Nat.Prime
    172031) :=
  ⟨prime_of_lucas 19 5
    [(2, 1), (5, 1), (17203, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_30 : PLift (Nat.Prime
    172421) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (5, 1), (37, 1), (233, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_31 : PLift (Nat.Prime
    173629) :=
  ⟨prime_of_lucas 6 5
    [(2, 2), (3, 2), (7, 1), (13, 1), (53, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_32 : PLift (Nat.Prime
    175277) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (29, 1), (1511, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_33 : PLift (Nat.Prime
    178559) :=
  ⟨prime_of_lucas 19 5
    [(2, 1), (73, 1), (1223, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_34 : PLift (Nat.Prime
    181787) :=
  ⟨prime_of_lucas 5 5
    [(2, 1), (11, 1), (8263, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_35 : PLift (Nat.Prime
    187637) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (61, 1), (769, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_36 : PLift (Nat.Prime
    190783) :=
  ⟨prime_of_lucas 3 5
    [(2, 1), (3, 3), (3533, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_37 : PLift (Nat.Prime
    190811) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (5, 1), (19081, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_38 : PLift (Nat.Prime
    196277) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (49069, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_39 : PLift (Nat.Prime
    197803) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (3, 5), (11, 1), (37, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_40 : PLift (Nat.Prime
    200891) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (5, 1), (20089, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_41 : PLift (Nat.Prime
    202031) :=
  ⟨prime_of_lucas 7 5
    [(2, 1), (5, 1), (89, 1), (227, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_42 : PLift (Nat.Prime
    219377) :=
  ⟨prime_of_lucas 3 5
    [(2, 4), (13711, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_43 : PLift (Nat.Prime
    226871) :=
  ⟨prime_of_lucas 13 5
    [(2, 1), (5, 1), (7, 2), (463, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_44 : PLift (Nat.Prime
    226943) :=
  ⟨prime_of_lucas 5 5
    [(2, 1), (233, 1), (487, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_45 : PLift (Nat.Prime
    229037) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (57259, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_46 : PLift (Nat.Prime
    229639) :=
  ⟨prime_of_lucas 3 5
    [(2, 1), (3, 1), (38273, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_47 : PLift (Nat.Prime
    232681) :=
  ⟨prime_of_lucas 13 5
    [(2, 3), (3, 1), (5, 1), (7, 1), (277, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_48 : PLift (Nat.Prime
    233917) :=
  ⟨prime_of_lucas 6 5
    [(2, 2), (3, 1), (101, 1), (193, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_49 : PLift (Nat.Prime
    240437) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (7, 1), (31, 1), (277, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_50 : PLift (Nat.Prime
    242519) :=
  ⟨prime_of_lucas 7 5
    [(2, 1), (121259, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_10.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_51 : PLift (Nat.Prime
    243301) :=
  ⟨prime_of_lucas 6 5
    [(2, 2), (3, 1), (5, 2), (811, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_52 : PLift (Nat.Prime
    243643) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (3, 1), (7, 1), (5801, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_53 : PLift (Nat.Prime
    245279) :=
  ⟨prime_of_lucas 11 5
    [(2, 1), (11, 1), (11149, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_54 : PLift (Nat.Prime
    245411) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (5, 1), (11, 1), (23, 1), (97, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_55 : PLift (Nat.Prime
    248579) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (11, 1), (11299, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_56 : PLift (Nat.Prime
    251623) :=
  ⟨prime_of_lucas 6 5
    [(2, 1), (3, 2), (7, 1), (1997, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_57 : PLift (Nat.Prime
    251857) :=
  ⟨prime_of_lucas 13 5
    [(2, 4), (3, 3), (11, 1), (53, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_58 : PLift (Nat.Prime
    252037) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (3, 2), (7001, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_59 : PLift (Nat.Prime
    274007) :=
  ⟨prime_of_lucas 5 5
    [(2, 1), (17, 1), (8059, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_60 : PLift (Nat.Prime
    274627) :=
  ⟨prime_of_lucas 13 5
    [(2, 1), (3, 2), (11, 1), (19, 1), (73, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_61 : PLift (Nat.Prime
    282461) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (5, 1), (29, 1), (487, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_62 : PLift (Nat.Prime
    284023) :=
  ⟨prime_of_lucas 5 5
    [(2, 1), (3, 2), (31, 1), (509, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_63 : PLift (Nat.Prime
    292319) :=
  ⟨prime_of_lucas 11 5
    [(2, 1), (13, 1), (11243, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_64 : PLift (Nat.Prime
    303491) :=
  ⟨prime_of_lucas 11 5
    [(2, 1), (5, 1), (11, 1), (31, 1), (89, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_65 : PLift (Nat.Prime
    309929) :=
  ⟨prime_of_lucas 3 5
    [(2, 3), (19, 1), (2039, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_66 : PLift (Nat.Prime
    312583) :=
  ⟨prime_of_lucas 6 5
    [(2, 1), (3, 1), (59, 1), (883, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_67 : PLift (Nat.Prime
    327347) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (163673, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_23.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_68 : PLift (Nat.Prime
    332489) :=
  ⟨prime_of_lucas 3 5
    [(2, 3), (13, 1), (23, 1), (139, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_69 : PLift (Nat.Prime
    333349) :=
  ⟨prime_of_lucas 10 5
    [(2, 2), (3, 1), (27779, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_70 : PLift (Nat.Prime
    334297) :=
  ⟨prime_of_lucas 7 5
    [(2, 3), (3, 2), (4643, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_71 : PLift (Nat.Prime
    359041) :=
  ⟨prime_of_lucas 23 5
    [(2, 7), (3, 1), (5, 1), (11, 1), (17, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_72 : PLift (Nat.Prime
    363211) :=
  ⟨prime_of_lucas 17 5
    [(2, 1), (3, 1), (5, 1), (12107, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_73 : PLift (Nat.Prime
    367651) :=
  ⟨prime_of_lucas 3 5
    [(2, 1), (3, 2), (5, 2), (19, 1), (43, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_74 : PLift (Nat.Prime
    372653) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (7, 1), (13309, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_75 : PLift (Nat.Prime
    388931) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (5, 1), (19, 1), (23, 1), (89, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_76 : PLift (Nat.Prime
    392519) :=
  ⟨prime_of_lucas 7 5
    [(2, 1), (7, 1), (23, 2), (53, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_77 : PLift (Nat.Prime
    392827) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (3, 1), (7, 1), (47, 1), (199, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_78 : PLift (Nat.Prime
    403783) :=
  ⟨prime_of_lucas 5 5
    [(2, 1), (3, 1), (173, 1), (389, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_79 : PLift (Nat.Prime
    418051) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (3, 2), (5, 2), (929, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_80 : PLift (Nat.Prime
    429277) :=
  ⟨prime_of_lucas 11 5
    [(2, 2), (3, 1), (83, 1), (431, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_81 : PLift (Nat.Prime
    432277) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (3, 1), (13, 1), (17, 1), (163, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_82 : PLift (Nat.Prime
    436841) :=
  ⟨prime_of_lucas 3 5
    [(2, 3), (5, 1), (67, 1), (163, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_83 : PLift (Nat.Prime
    440821) :=
  ⟨prime_of_lucas 6 5
    [(2, 2), (3, 2), (5, 1), (31, 1), (79, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_84 : PLift (Nat.Prime
    456557) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (157, 1), (727, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_85 : PLift (Nat.Prime
    488861) :=
  ⟨prime_of_lucas 3 5
    [(2, 2), (5, 1), (24443, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_86 : PLift (Nat.Prime
    508171) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (3, 1), (5, 1), (13, 1), (1303, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_87 : PLift (Nat.Prime
    511361) :=
  ⟨prime_of_lucas 6 5
    [(2, 7), (5, 1), (17, 1), (47, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_88 : PLift (Nat.Prime
    520393) :=
  ⟨prime_of_lucas 5 5
    [(2, 3), (3, 1), (21683, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_89 : PLift (Nat.Prime
    530567) :=
  ⟨prime_of_lucas 5 5
    [(2, 1), (311, 1), (853, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_90 : PLift (Nat.Prime
    538019) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (13, 1), (20693, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_91 : PLift (Nat.Prime
    551801) :=
  ⟨prime_of_lucas 3 5
    [(2, 3), (5, 2), (31, 1), (89, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_92 : PLift (Nat.Prime
    557551) :=
  ⟨prime_of_lucas 3 5
    [(2, 1), (3, 3), (5, 2), (7, 1), (59, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_93 : PLift (Nat.Prime
    560863) :=
  ⟨prime_of_lucas 5 5
    [(2, 1), (3, 2), (31159, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_94 : PLift (Nat.Prime
    578399) :=
  ⟨prime_of_lucas 19 5
    [(2, 1), (19, 1), (31, 1), (491, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_95 : PLift (Nat.Prime
    578819) :=
  ⟨prime_of_lucas 6 5
    [(2, 1), (23, 1), (12583, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_96 : PLift (Nat.Prime
    578827) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (3, 6), (397, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_97 : PLift (Nat.Prime
    579011) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (5, 1), (57901, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_98 : PLift (Nat.Prime
    652651) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (3, 1), (5, 2), (19, 1), (229, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_99 : PLift (Nat.Prime
    663601) :=
  ⟨prime_of_lucas 17 5
    [(2, 4), (3, 1), (5, 2), (7, 1), (79, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_100 : PLift (Nat.Prime
    712199) :=
  ⟨prime_of_lucas 11 5
    [(2, 1), (17, 1), (20947, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_101 : PLift (Nat.Prime
    734557) :=
  ⟨prime_of_lucas 5 5
    [(2, 2), (3, 1), (41, 1), (1493, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_102 : PLift (Nat.Prime
    762529) :=
  ⟨prime_of_lucas 14 5
    [(2, 5), (3, 1), (13, 2), (47, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_103 : PLift (Nat.Prime
    764293) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (3, 1), (63691, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_104 : PLift (Nat.Prime
    798923) :=
  ⟨prime_of_lucas 2 5
    [(2, 1), (53, 1), (7537, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_105 : PLift (Nat.Prime
    810473) :=
  ⟨prime_of_lucas 3 5
    [(2, 3), (13, 1), (7793, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_106 : PLift (Nat.Prime
    817837) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (3, 1), (17, 1), (19, 1), (211, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_107 : PLift (Nat.Prime
    825509) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (47, 1), (4391, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_108 : PLift (Nat.Prime
    878167) :=
  ⟨prime_of_lucas 3 5
    [(2, 1), (3, 2), (48787, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_109 : PLift (Nat.Prime
    882461) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (5, 1), (44123, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_110 : PLift (Nat.Prime
    934463) :=
  ⟨prime_of_lucas 5 5
    [(2, 1), (659, 1), (709, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_111 : PLift (Nat.Prime
    942847) :=
  ⟨prime_of_lucas 3 5
    [(2, 1), (3, 1), (157141, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_21.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_112 : PLift (Nat.Prime
    1018613) :=
  ⟨prime_of_lucas 2 5
    [(2, 2), (7, 2), (5197, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_113 : PLift (Nat.Prime
    1030951) :=
  ⟨prime_of_lucas 6 5
    [(2, 1), (3, 2), (5, 2), (29, 1), (79, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_114 : PLift (Nat.Prime
    1051663) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 1), (175277, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_32.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_115 : PLift (Nat.Prime
    1111577) :=
  ⟨prime_of_lucas 6 6
    [(2, 3), (19, 1), (71, 1), (103, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_116 : PLift (Nat.Prime
    1117169) :=
  ⟨prime_of_lucas 3 6
    [(2, 4), (13, 1), (41, 1), (131, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_117 : PLift (Nat.Prime
    1130123) :=
  ⟨prime_of_lucas 5 6
    [(2, 1), (7, 1), (89, 1), (907, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_118 : PLift (Nat.Prime
    1130527) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 2), (181, 1), (347, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_119 : PLift (Nat.Prime
    1146043) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 3), (19, 1), (1117, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_120 : PLift (Nat.Prime
    1155899) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (17, 1), (33997, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_121 : PLift (Nat.Prime
    1167653) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (251, 1), (1163, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_122 : PLift (Nat.Prime
    1184077) :=
  ⟨prime_of_lucas 5 6
    [(2, 2), (3, 2), (31, 1), (1061, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_123 : PLift (Nat.Prime
    1198849) :=
  ⟨prime_of_lucas 13 6
    [(2, 8), (3, 1), (7, 1), (223, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_124 : PLift (Nat.Prime
    1206701) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (5, 2), (11, 1), (1097, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_125 : PLift (Nat.Prime
    1306733) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (7, 2), (59, 1), (113, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_126 : PLift (Nat.Prime
    1338343) :=
  ⟨prime_of_lucas 6 6
    [(2, 1), (3, 1), (17, 1), (13121, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_127 : PLift (Nat.Prime
    1347211) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 2), (5, 1), (14969, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_128 : PLift (Nat.Prime
    1405699) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 1), (7, 1), (33469, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_129 : PLift (Nat.Prime
    1429801) :=
  ⟨prime_of_lucas 11 6
    [(2, 3), (3, 1), (5, 2), (2383, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_130 : PLift (Nat.Prime
    1492499) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (7, 1), (17, 1), (6271, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_131 : PLift (Nat.Prime
    1506229) :=
  ⟨prime_of_lucas 10 6
    [(2, 2), (3, 1), (31, 1), (4049, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_132 : PLift (Nat.Prime
    1514633) :=
  ⟨prime_of_lucas 3 6
    [(2, 3), (7, 1), (17, 1), (37, 1), (43, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_133 : PLift (Nat.Prime
    1554613) :=
  ⟨prime_of_lucas 5 6
    [(2, 2), (3, 1), (353, 1), (367, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_134 : PLift (Nat.Prime
    1571309) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (392827, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_77.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_135 : PLift (Nat.Prime
    1571393) :=
  ⟨prime_of_lucas 3 6
    [(2, 6), (43, 1), (571, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_136 : PLift (Nat.Prime
    1649773) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (3, 2), (45827, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_137 : PLift (Nat.Prime
    1709969) :=
  ⟨prime_of_lucas 3 6
    [(2, 4), (13, 1), (8221, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_138 : PLift (Nat.Prime
    1729109) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (432277, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_81.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_139 : PLift (Nat.Prime
    1817687) :=
  ⟨prime_of_lucas 5 6
    [(2, 1), (13, 1), (69911, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_140 : PLift (Nat.Prime
    1849423) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 1), (19, 1), (16223, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_141 : PLift (Nat.Prime
    1878281) :=
  ⟨prime_of_lucas 7 6
    [(2, 3), (5, 1), (46957, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_142 : PLift (Nat.Prime
    1880509) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (3, 1), (7, 1), (61, 1), (367, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_143 : PLift (Nat.Prime
    1935691) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 1), (5, 1), (113, 1), (571, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_144 : PLift (Nat.Prime
    1939381) :=
  ⟨prime_of_lucas 7 6
    [(2, 2), (3, 1), (5, 1), (32323, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_145 : PLift (Nat.Prime
    1979119) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 2), (43, 1), (2557, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_146 : PLift (Nat.Prime
    2003971) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 1), (5, 1), (67, 1), (997, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_147 : PLift (Nat.Prime
    2129419) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 2), (281, 1), (421, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_148 : PLift (Nat.Prime
    2136593) :=
  ⟨prime_of_lucas 3 6
    [(2, 4), (41, 1), (3257, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_149 : PLift (Nat.Prime
    2178271) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 2), (5, 1), (24203, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_150 : PLift (Nat.Prime
    2299397) :=
  ⟨prime_of_lucas 3 6
    [(2, 2), (11, 1), (52259, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_151 : PLift (Nat.Prime
    2306023) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 1), (29, 2), (457, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_152 : PLift (Nat.Prime
    2311147) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 3), (127, 1), (337, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_153 : PLift (Nat.Prime
    2311823) :=
  ⟨prime_of_lucas 5 6
    [(2, 1), (23, 1), (29, 1), (1733, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_154 : PLift (Nat.Prime
    2413981) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (3, 2), (5, 1), (13411, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_155 : PLift (Nat.Prime
    2471713) :=
  ⟨prime_of_lucas 5 6
    [(2, 5), (3, 1), (25747, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_156 : PLift (Nat.Prime
    2508307) :=
  ⟨prime_of_lucas 26 6
    [(2, 1), (3, 1), (418051, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_79.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_157 : PLift (Nat.Prime
    2551877) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (97, 1), (6577, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_158 : PLift (Nat.Prime
    2658289) :=
  ⟨prime_of_lucas 19 6
    [(2, 4), (3, 1), (55381, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_159 : PLift (Nat.Prime
    2943179) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (7, 1), (43, 1), (4889, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_160 : PLift (Nat.Prime
    3194273) :=
  ⟨prime_of_lucas 3 6
    [(2, 5), (173, 1), (577, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_161 : PLift (Nat.Prime
    3295771) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 1), (5, 1), (109859, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_7.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_162 : PLift (Nat.Prime
    3350857) :=
  ⟨prime_of_lucas 7 6
    [(2, 3), (3, 1), (139619, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_17.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_163 : PLift (Nat.Prime
    3536801) :=
  ⟨prime_of_lucas 3 6
    [(2, 5), (5, 2), (4421, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_164 : PLift (Nat.Prime
    3730901) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (5, 2), (37309, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_165 : PLift (Nat.Prime
    3814691) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (5, 1), (11, 1), (34679, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_166 : PLift (Nat.Prime
    3835969) :=
  ⟨prime_of_lucas 13 6
    [(2, 6), (3, 1), (19979, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_167 : PLift (Nat.Prime
    4471393) :=
  ⟨prime_of_lucas 5 6
    [(2, 5), (3, 1), (47, 1), (991, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_168 : PLift (Nat.Prime
    4499947) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 2), (11, 1), (22727, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_169 : PLift (Nat.Prime
    4764619) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 2), (223, 1), (1187, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_170 : PLift (Nat.Prime
    4845397) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (3, 1), (403783, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_78.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_171 : PLift (Nat.Prime
    4944341) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (5, 1), (173, 1), (1429, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_172 : PLift (Nat.Prime
    5073379) :=
  ⟨prime_of_lucas 12 6
    [(2, 1), (3, 1), (17, 1), (49739, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_173 : PLift (Nat.Prime
    5450801) :=
  ⟨prime_of_lucas 3 6
    [(2, 4), (5, 2), (13627, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_174 : PLift (Nat.Prime
    5788271) :=
  ⟨prime_of_lucas 11 6
    [(2, 1), (5, 1), (578827, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_96.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_175 : PLift (Nat.Prime
    5815223) :=
  ⟨prime_of_lucas 5 6
    [(2, 1), (7, 5), (173, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_176 : PLift (Nat.Prime
    5871139) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 1), (7, 1), (13, 1), (10753, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_177 : PLift (Nat.Prime
    5902033) :=
  ⟨prime_of_lucas 15 6
    [(2, 4), (3, 1), (41, 1), (2999, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_178 : PLift (Nat.Prime
    6381559) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 3), (59, 1), (2003, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_179 : PLift (Nat.Prime
    6819013) :=
  ⟨prime_of_lucas 5 6
    [(2, 2), (3, 3), (103, 1), (613, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_180 : PLift (Nat.Prime
    7005373) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (3, 1), (11, 1), (73, 1), (727, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_181 : PLift (Nat.Prime
    7075603) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 2), (67, 1), (5867, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_182 : PLift (Nat.Prime
    7105477) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (3, 1), (7, 1), (84589, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_183 : PLift (Nat.Prime
    7625291) :=
  ⟨prime_of_lucas 6 6
    [(2, 1), (5, 1), (762529, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_102.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_184 : PLift (Nat.Prime
    7638541) :=
  ⟨prime_of_lucas 22 6
    [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (1399, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_185 : PLift (Nat.Prime
    8002721) :=
  ⟨prime_of_lucas 6 6
    [(2, 5), (5, 1), (11, 1), (4547, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_186 : PLift (Nat.Prime
    8088323) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (11, 1), (367651, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_73.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_187 : PLift (Nat.Prime
    8218027) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (3, 2), (456557, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_84.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_188 : PLift (Nat.Prime
    8327827) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 3), (13, 1), (11863, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_189 : PLift (Nat.Prime
    8340803) :=
  ⟨prime_of_lucas 2 6
    [(2, 1), (1153, 1), (3617, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_190 : PLift (Nat.Prime
    8407433) :=
  ⟨prime_of_lucas 3 6
    [(2, 3), (11, 1), (95539, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_191 : PLift (Nat.Prime
    8543317) :=
  ⟨prime_of_lucas 2 6
    [(2, 2), (3, 1), (17, 1), (41879, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_192 : PLift (Nat.Prime
    8671937) :=
  ⟨prime_of_lucas 3 6
    [(2, 6), (7, 1), (13, 1), (1489, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_193 : PLift (Nat.Prime
    9411833) :=
  ⟨prime_of_lucas 3 6
    [(2, 3), (349, 1), (3371, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_194 : PLift (Nat.Prime
    9691489) :=
  ⟨prime_of_lucas 7 6
    [(2, 5), (3, 4), (3739, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_195 : PLift (Nat.Prime
    9892891) :=
  ⟨prime_of_lucas 12 6
    [(2, 1), (3, 2), (5, 1), (7, 1), (41, 1), (383, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_196 : PLift (Nat.Prime
    10132399) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 3), (187637, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_35.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_197 : PLift (Nat.Prime
    11517949) :=
  ⟨prime_of_lucas 14 6
    [(2, 2), (3, 2), (13, 1), (24611, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_198 : PLift (Nat.Prime
    11600401) :=
  ⟨prime_of_lucas 11 6
    [(2, 4), (3, 1), (5, 2), (7, 1), (1381, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_199 : PLift (Nat.Prime
    11836751) :=
  ⟨prime_of_lucas 19 6
    [(2, 1), (5, 3), (113, 1), (419, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_200 : PLift (Nat.Prime
    12418309) :=
  ⟨prime_of_lucas 10 6
    [(2, 2), (3, 2), (7, 1), (49279, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_201 : PLift (Nat.Prime
    14911087) :=
  ⟨prime_of_lucas 3 6
    [(2, 1), (3, 1), (19, 1), (139, 1), (941, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_202 : PLift (Nat.Prime
    17259659) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (13, 1), (17, 2), (2297, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_203 : PLift (Nat.Prime
    17385839) :=
  ⟨prime_of_lucas 7 7
    [(2, 1), (23, 1), (151, 1), (2503, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_204 : PLift (Nat.Prime
    17448449) :=
  ⟨prime_of_lucas 3 7
    [(2, 9), (53, 1), (643, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_205 : PLift (Nat.Prime
    17629369) :=
  ⟨prime_of_lucas 11 7
    [(2, 3), (3, 1), (734557, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_101.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_206 : PLift (Nat.Prime
    18466429) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (3, 1), (139, 1), (11071, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_207 : PLift (Nat.Prime
    18468101) :=
  ⟨prime_of_lucas 13 7
    [(2, 2), (5, 2), (7, 2), (3769, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_208 : PLift (Nat.Prime
    18595741) :=
  ⟨prime_of_lucas 6 7
    [(2, 2), (3, 1), (5, 1), (309929, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_65.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_209 : PLift (Nat.Prime
    18823667) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (9411833, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_193.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_210 : PLift (Nat.Prime
    19704361) :=
  ⟨prime_of_lucas 11 7
    [(2, 3), (3, 1), (5, 1), (13, 1), (17, 1), (743, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_211 : PLift (Nat.Prime
    22411523) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (7, 2), (23, 1), (61, 1), (163, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_212 : PLift (Nat.Prime
    23289887) :=
  ⟨prime_of_lucas 5 7
    [(2, 1), (41, 1), (284023, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_62.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_213 : PLift (Nat.Prime
    24272839) :=
  ⟨prime_of_lucas 3 7
    [(2, 1), (3, 3), (17, 1), (137, 1), (193, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_214 : PLift (Nat.Prime
    24621791) :=
  ⟨prime_of_lucas 17 7
    [(2, 1), (5, 1), (821, 1), (2999, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_215 : PLift (Nat.Prime
    24662843) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (229, 1), (53849, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_216 : PLift (Nat.Prime
    25467217) :=
  ⟨prime_of_lucas 5 7
    [(2, 4), (3, 1), (530567, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_89.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_217 : PLift (Nat.Prime
    25582441) :=
  ⟨prime_of_lucas 21 7
    [(2, 3), (3, 1), (5, 1), (13, 1), (23, 2), (31, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_218 : PLift (Nat.Prime
    26489989) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (3, 2), (7, 2), (15017, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_219 : PLift (Nat.Prime
    27886387) :=
  ⟨prime_of_lucas 7 7
    [(2, 1), (3, 1), (11, 2), (71, 1), (541, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_220 : PLift (Nat.Prime
    27972563) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (359, 1), (38959, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_221 : PLift (Nat.Prime
    29086037) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (7, 1), (19, 1), (54673, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_222 : PLift (Nat.Prime
    34868257) :=
  ⟨prime_of_lucas 5 7
    [(2, 5), (3, 1), (363211, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_72.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_223 : PLift (Nat.Prime
    35009297) :=
  ⟨prime_of_lucas 5 7
    [(2, 4), (7, 1), (312583, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_66.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_224 : PLift (Nat.Prime
    36635713) :=
  ⟨prime_of_lucas 31 7
    [(2, 6), (3, 1), (190811, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_37.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_225 : PLift (Nat.Prime
    36851413) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (3, 1), (13, 1), (19, 1), (12433, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_226 : PLift (Nat.Prime
    39546289) :=
  ⟨prime_of_lucas 7 7
    [(2, 4), (3, 2), (274627, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_60.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_227 : PLift (Nat.Prime
    41617127) :=
  ⟨prime_of_lucas 5 7
    [(2, 1), (587, 1), (35449, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_228 : PLift (Nat.Prime
    42110443) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (3, 5), (11, 1), (7877, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_229 : PLift (Nat.Prime
    43403411) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (5, 1), (19, 1), (31, 1), (7369, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_230 : PLift (Nat.Prime
    43705687) :=
  ⟨prime_of_lucas 3 7
    [(2, 1), (3, 1), (941, 1), (7741, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_231 : PLift (Nat.Prime
    44240003) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (3301, 1), (6701, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_232 : PLift (Nat.Prime
    44719823) :=
  ⟨prime_of_lucas 5 7
    [(2, 1), (7, 1), (3194273, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_160.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_233 : PLift (Nat.Prime
    48768089) :=
  ⟨prime_of_lucas 3 7
    [(2, 3), (73, 1), (113, 1), (739, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_234 : PLift (Nat.Prime
    49673237) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (12418309, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_200.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_235 : PLift (Nat.Prime
    52475537) :=
  ⟨prime_of_lucas 3 7
    [(2, 4), (1811, 2)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_236 : PLift (Nat.Prime
    52502041) :=
  ⟨prime_of_lucas 17 7
    [(2, 3), (3, 3), (5, 1), (173, 1), (281, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_237 : PLift (Nat.Prime
    55252649) :=
  ⟨prime_of_lucas 3 7
    [(2, 3), (11, 1), (137, 1), (4583, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_238 : PLift (Nat.Prime
    64254467) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (19, 1), (311, 1), (5437, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_239 : PLift (Nat.Prime
    65349077) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (13, 1), (659, 1), (1907, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_240 : PLift (Nat.Prime
    65520563) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (37, 1), (43, 1), (59, 1), (349, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_241 : PLift (Nat.Prime
    65999291) :=
  ⟨prime_of_lucas 6 7
    [(2, 1), (5, 1), (7, 1), (942847, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_111.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_242 : PLift (Nat.Prime
    68515043) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (151, 1), (226871, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_43.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_243 : PLift (Nat.Prime
    69444559) :=
  ⟨prime_of_lucas 6 7
    [(2, 1), (3, 2), (17, 1), (226943, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_44.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_244 : PLift (Nat.Prime
    76570453) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (3, 2), (7, 1), (41, 1), (7411, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_245 : PLift (Nat.Prime
    77094739) :=
  ⟨prime_of_lucas 19 7
    [(2, 1), (3, 2), (7, 3), (12487, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_246 : PLift (Nat.Prime
    85286629) :=
  ⟨prime_of_lucas 6 7
    [(2, 2), (3, 3), (7, 1), (37, 1), (3049, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_247 : PLift (Nat.Prime
    86806823) :=
  ⟨prime_of_lucas 5 7
    [(2, 1), (43403411, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_229.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_248 : PLift (Nat.Prime
    87731561) :=
  ⟨prime_of_lucas 3 7
    [(2, 3), (5, 1), (7, 2), (17, 1), (2633, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_249 : PLift (Nat.Prime
    88979399) :=
  ⟨prime_of_lucas 11 7
    [(2, 1), (2081, 1), (21379, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_250 : PLift (Nat.Prime
    95552621) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (5, 1), (73, 1), (65447, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_251 : PLift (Nat.Prime
    96914891) :=
  ⟨prime_of_lucas 6 7
    [(2, 1), (5, 1), (9691489, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_194.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_252 : PLift (Nat.Prime
    99181967) :=
  ⟨prime_of_lucas 5 7
    [(2, 1), (13, 1), (3814691, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_165.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_253 : PLift (Nat.Prime
    100934311) :=
  ⟨prime_of_lucas 3 7
    [(2, 1), (3, 1), (5, 1), (71, 1), (47387, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_254 : PLift (Nat.Prime
    112611217) :=
  ⟨prime_of_lucas 5 7
    [(2, 4), (3, 1), (347, 1), (6761, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_255 : PLift (Nat.Prime
    118226167) :=
  ⟨prime_of_lucas 3 7
    [(2, 1), (3, 1), (19704361, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_210.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_256 : PLift (Nat.Prime
    121055437) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (3, 2), (17, 1), (197803, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_39.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_257 : PLift (Nat.Prime
    124631989) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (3, 1), (13, 1), (798923, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_104.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_258 : PLift (Nat.Prime
    131998583) :=
  ⟨prime_of_lucas 5 7
    [(2, 1), (65999291, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_241.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_259 : PLift (Nat.Prime
    139977317) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (29, 1), (1206701, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_124.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_260 : PLift (Nat.Prime
    147730747) :=
  ⟨prime_of_lucas 3 7
    [(2, 1), (3, 1), (24621791, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_214.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_261 : PLift (Nat.Prime
    148936747) :=
  ⟨prime_of_lucas 2 7
    [(2, 1), (3, 1), (7, 1), (61, 2), (953, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_262 : PLift (Nat.Prime
    158286257) :=
  ⟨prime_of_lucas 3 7
    [(2, 4), (9892891, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_195.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_263 : PLift (Nat.Prime
    164648359) :=
  ⟨prime_of_lucas 6 7
    [(2, 1), (3, 2), (7, 1), (1306733, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_125.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_264 : PLift (Nat.Prime
    177958799) :=
  ⟨prime_of_lucas 7 7
    [(2, 1), (88979399, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_249.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_265 : PLift (Nat.Prime
    181359949) :=
  ⟨prime_of_lucas 10 7
    [(2, 2), (3, 1), (7, 1), (11, 1), (196277, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_38.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_266 : PLift (Nat.Prime
    188504717) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (41, 1), (71, 1), (16189, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_267 : PLift (Nat.Prime
    206641349) :=
  ⟨prime_of_lucas 2 7
    [(2, 2), (313, 1), (165049, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_25.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_268 : PLift (Nat.Prime
    214369409) :=
  ⟨prime_of_lucas 3 7
    [(2, 7), (11, 2), (13841, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_269 : PLift (Nat.Prime
    221464543) :=
  ⟨prime_of_lucas 6 7
    [(2, 1), (3, 1), (13, 1), (17, 1), (167017, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_26.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_270 : PLift (Nat.Prime
    254764841) :=
  ⟨prime_of_lucas 3 7
    [(2, 3), (5, 1), (11, 1), (579011, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_97.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_271 : PLift (Nat.Prime
    299376529) :=
  ⟨prime_of_lucas 19 8
    [(2, 4), (3, 1), (11, 1), (17, 1), (33353, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_272 : PLift (Nat.Prime
    306344183) :=
  ⟨prime_of_lucas 5 8
    [(2, 1), (17, 1), (19, 1), (199, 1), (2383, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_273 : PLift (Nat.Prime
    349880483) :=
  ⟨prime_of_lucas 2 8
    [(2, 1), (7, 2), (911, 1), (3919, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_274 : PLift (Nat.Prime
    373583447) :=
  ⟨prime_of_lucas 5 8
    [(2, 1), (101, 1), (1849423, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_140.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_275 : PLift (Nat.Prime
    510375401) :=
  ⟨prime_of_lucas 3 8
    [(2, 3), (5, 2), (2551877, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_157.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_276 : PLift (Nat.Prime
    515888441) :=
  ⟨prime_of_lucas 6 8
    [(2, 3), (5, 1), (2791, 1), (4621, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_277 : PLift (Nat.Prime
    573315727) :=
  ⟨prime_of_lucas 5 8
    [(2, 1), (3, 1), (95552621, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_250.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_278 : PLift (Nat.Prime
    645862207) :=
  ⟨prime_of_lucas 5 8
    [(2, 1), (3, 1), (11, 1), (2713, 1), (3607, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_279 : PLift (Nat.Prime
    726591263) :=
  ⟨prime_of_lucas 5 8
    [(2, 1), (317, 1), (1146043, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_119.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_280 : PLift (Nat.Prime
    765725621) :=
  ⟨prime_of_lucas 2 8
    [(2, 2), (5, 1), (11, 1), (229, 1), (15199, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_281 : PLift (Nat.Prime
    793649671) :=
  ⟨prime_of_lucas 3 8
    [(2, 1), (3, 1), (5, 1), (11, 1), (29, 1), (127, 1), (653, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_282 : PLift (Nat.Prime
    913792153) :=
  ⟨prime_of_lucas 5 8
    [(2, 3), (3, 1), (7, 1), (13, 1), (71, 2), (83, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_283 : PLift (Nat.Prime
    938919617) :=
  ⟨prime_of_lucas 3 8
    [(2, 6), (23, 1), (211, 1), (3023, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_284 : PLift (Nat.Prime
    1126112171) :=
  ⟨prime_of_lucas 2 8
    [(2, 1), (5, 1), (112611217, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_254.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_285 : PLift (Nat.Prime
    1223759237) :=
  ⟨prime_of_lucas 2 8
    [(2, 2), (7, 1), (43705687, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_230.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_286 : PLift (Nat.Prime
    1267680559) :=
  ⟨prime_of_lucas 3 8
    [(2, 1), (3, 1), (23, 1), (41, 1), (449, 1), (499, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_287 : PLift (Nat.Prime
    1314534919) :=
  ⟨prime_of_lucas 3 8
    [(2, 1), (3, 1), (149, 1), (743, 1), (1979, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_288 : PLift (Nat.Prime
    1329582889) :=
  ⟨prime_of_lucas 7 8
    [(2, 3), (3, 2), (18466429, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_206.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_289 : PLift (Nat.Prime
    1362201299) :=
  ⟨prime_of_lucas 2 8
    [(2, 1), (167, 1), (223, 1), (18289, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_290 : PLift (Nat.Prime
    1365509767) :=
  ⟨prime_of_lucas 3 8
    [(2, 1), (3, 1), (61, 1), (3730901, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_164.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_291 : PLift (Nat.Prime
    1373063117) :=
  ⟨prime_of_lucas 2 8
    [(2, 2), (29, 1), (11836751, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_199.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_292 : PLift (Nat.Prime
    1443423013) :=
  ⟨prime_of_lucas 2 8
    [(2, 2), (3, 1), (17, 1), (7075603, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_181.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_293 : PLift (Nat.Prime
    1527919429) :=
  ⟨prime_of_lucas 2 8
    [(2, 2), (3, 1), (7, 1), (19, 1), (47, 1), (20369, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_294 : PLift (Nat.Prime
    1742320093) :=
  ⟨prime_of_lucas 7 8
    [(2, 2), (3, 1), (41, 1), (53, 1), (109, 1), (613, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_295 : PLift (Nat.Prime
    2135659609) :=
  ⟨prime_of_lucas 7 8
    [(2, 3), (3, 4), (3295771, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_161.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_296 : PLift (Nat.Prime
    2195508533) :=
  ⟨prime_of_lucas 2 8
    [(2, 2), (7, 1), (743, 1), (105533, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_5.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_297 : PLift (Nat.Prime
    2479696189) :=
  ⟨prime_of_lucas 2 8
    [(2, 2), (3, 1), (206641349, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_267.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_298 : PLift (Nat.Prime
    2849152627) :=
  ⟨prime_of_lucas 2 8
    [(2, 1), (3, 2), (158286257, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_262.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_299 : PLift (Nat.Prime
    2881612337) :=
  ⟨prime_of_lucas 3 8
    [(2, 4), (17, 1), (139, 1), (199, 1), (383, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_300 : PLift (Nat.Prime
    2942559821) :=
  ⟨prime_of_lucas 7 8
    [(2, 2), (5, 1), (29, 1), (5073379, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_172.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_301 : PLift (Nat.Prime
    3117147493) :=
  ⟨prime_of_lucas 2 8
    [(2, 2), (3, 1), (7577, 1), (34283, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_302 : PLift (Nat.Prime
    3196681403) :=
  ⟨prime_of_lucas 2 8
    [(2, 1), (283, 1), (1733, 1), (3259, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_303 : PLift (Nat.Prime
    3248112281) :=
  ⟨prime_of_lucas 6 8
    [(2, 3), (5, 1), (7, 1), (11600401, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_198.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_304 : PLift (Nat.Prime
    3719664761) :=
  ⟨prime_of_lucas 3 8
    [(2, 3), (5, 1), (7, 1), (37, 1), (359041, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_71.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_305 : PLift (Nat.Prime
    4246076869) :=
  ⟨prime_of_lucas 2 8
    [(2, 2), (3, 1), (11, 1), (239, 1), (134591, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_15.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_306 : PLift (Nat.Prime
    4767940589) :=
  ⟨prime_of_lucas 2 9
    [(2, 2), (13033, 1), (91459, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_307 : PLift (Nat.Prime
    5675117603) :=
  ⟨prime_of_lucas 5 9
    [(2, 1), (7, 1), (11, 1), (36851413, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_225.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_308 : PLift (Nat.Prime
    6915231079) :=
  ⟨prime_of_lucas 3 9
    [(2, 1), (3, 1), (7, 1), (164648359, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_263.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_309 : PLift (Nat.Prime
    7404593177) :=
  ⟨prime_of_lucas 3 9
    [(2, 3), (163, 1), (631, 1), (8999, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_310 : PLift (Nat.Prime
    8210935897) :=
  ⟨prime_of_lucas 5 9
    [(2, 3), (3, 1), (293, 1), (1167653, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_121.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_311 : PLift (Nat.Prime
    9454767809) :=
  ⟨prime_of_lucas 3 9
    [(2, 6), (147730747, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_260.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_312 : PLift (Nat.Prime
    9673560977) :=
  ⟨prime_of_lucas 3 9
    [(2, 4), (647, 1), (934463, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_110.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_313 : PLift (Nat.Prime
    11828599997) :=
  ⟨prime_of_lucas 2 9
    [(2, 2), (53, 1), (1613, 1), (34591, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_314 : PLift (Nat.Prime
    12481335569) :=
  ⟨prime_of_lucas 3 9
    [(2, 4), (13, 1), (31, 1), (1935691, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_143.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_315 : PLift (Nat.Prime
    12823977637) :=
  ⟨prime_of_lucas 2 9
    [(2, 2), (3, 2), (47, 1), (149, 1), (50867, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_316 : PLift (Nat.Prime
    12991561591) :=
  ⟨prime_of_lucas 6 9
    [(2, 1), (3, 1), (5, 1), (7, 2), (229, 1), (38593, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_317 : PLift (Nat.Prime
    13986670237) :=
  ⟨prime_of_lucas 2 9
    [(2, 2), (3, 1), (7, 1), (11, 2), (17, 1), (61, 1), (1327, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_318 : PLift (Nat.Prime
    14497871513) :=
  ⟨prime_of_lucas 3 9
    [(2, 3), (997, 1), (1817687, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_139.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_319 : PLift (Nat.Prime
    14531825261) :=
  ⟨prime_of_lucas 2 9
    [(2, 2), (5, 1), (726591263, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_279.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_320 : PLift (Nat.Prime
    15256133083) :=
  ⟨prime_of_lucas 3 9
    [(2, 1), (3, 4), (23, 1), (557, 1), (7351, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_321 : PLift (Nat.Prime
    17363838683) :=
  ⟨prime_of_lucas 2 9
    [(2, 1), (29, 1), (299376529, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_271.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_322 : PLift (Nat.Prime
    18353036903) :=
  ⟨prime_of_lucas 5 9
    [(2, 1), (17, 2), (97, 1), (327347, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_67.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_323 : PLift (Nat.Prime
    20765418833) :=
  ⟨prime_of_lucas 3 9
    [(2, 4), (37, 1), (227, 1), (154523, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_20.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_324 : PLift (Nat.Prime
    22027666267) :=
  ⟨prime_of_lucas 2 9
    [(2, 1), (3, 2), (1223759237, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_285.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_325 : PLift (Nat.Prime
    22893913681) :=
  ⟨prime_of_lucas 52 9
    [(2, 4), (3, 1), (5, 1), (11, 1), (8671937, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_192.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_326 : PLift (Nat.Prime
    24023742107) :=
  ⟨prime_of_lucas 2 9
    [(2, 1), (7, 1), (13, 1), (131998583, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_258.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_327 : PLift (Nat.Prime
    26384839937) :=
  ⟨prime_of_lucas 3 9
    [(2, 8), (7, 1), (13, 1), (17, 2), (3919, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_328 : PLift (Nat.Prime
    27412132739) :=
  ⟨prime_of_lucas 2 9
    [(2, 1), (79, 1), (227, 1), (764293, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_103.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_329 : PLift (Nat.Prime
    35685823447) :=
  ⟨prime_of_lucas 3 9
    [(2, 1), (3, 2), (7, 1), (13, 1), (19, 1), (131, 1), (8753, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_330 : PLift (Nat.Prime
    35961561511) :=
  ⟨prime_of_lucas 15 9
    [(2, 1), (3, 1), (5, 1), (7, 1), (3467, 1), (49393, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_331 : PLift (Nat.Prime
    36662144777) :=
  ⟨prime_of_lucas 3 9
    [(2, 3), (173, 1), (26489989, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_218.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_332 : PLift (Nat.Prime
    45689926783) :=
  ⟨prime_of_lucas 3 9
    [(2, 1), (3, 1), (37, 1), (421, 1), (488861, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_85.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_333 : PLift (Nat.Prime
    52414489741) :=
  ⟨prime_of_lucas 2 9
    [(2, 2), (3, 1), (5, 1), (139, 1), (167, 1), (37633, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_334 : PLift (Nat.Prime
    52953991301) :=
  ⟨prime_of_lucas 14 9
    [(2, 2), (5, 2), (7, 2), (29, 1), (372653, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_74.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_335 : PLift (Nat.Prime
    57086628479) :=
  ⟨prime_of_lucas 11 9
    [(2, 1), (11, 2), (14737, 1), (16007, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_336 : PLift (Nat.Prime
    57662299873) :=
  ⟨prime_of_lucas 5 9
    [(2, 5), (3, 3), (19, 1), (29, 1), (121123, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_9.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_337 : PLift (Nat.Prime
    75618839399) :=
  ⟨prime_of_lucas 11 10
    [(2, 1), (23, 1), (67, 1), (599, 1), (40961, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_338 : PLift (Nat.Prime
    86987229079) :=
  ⟨prime_of_lucas 6 10
    [(2, 1), (3, 1), (14497871513, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_318.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_339 : PLift (Nat.Prime
    94981319269) :=
  ⟨prime_of_lucas 2 10
    [(2, 2), (3, 1), (11, 1), (2857, 1), (251857, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_57.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_340 : PLift (Nat.Prime
    104595238799) :=
  ⟨prime_of_lucas 7 10
    [(2, 1), (683, 1), (76570453, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_244.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_341 : PLift (Nat.Prime
    143808932221) :=
  ⟨prime_of_lucas 2 10
    [(2, 2), (3, 1), (5, 1), (157, 1), (1787, 1), (8543, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_342 : PLift (Nat.Prime
    173924366929) :=
  ⟨prime_of_lucas 7 10
    [(2, 4), (3, 1), (13, 1), (163, 1), (1709969, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_137.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_343 : PLift (Nat.Prime
    184512104323) :=
  ⟨prime_of_lucas 5 10
    [(2, 1), (3, 1), (7, 1), (13, 1), (349, 1), (733, 1), (1321, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_344 : PLift (Nat.Prime
    204761615119) :=
  ⟨prime_of_lucas 3 10
    [(2, 1), (3, 1), (43, 1), (793649671, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_281.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_345 : PLift (Nat.Prime
    215593633639) :=
  ⟨prime_of_lucas 3 10
    [(2, 1), (3, 4), (257, 1), (1549, 1), (3343, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_346 : PLift (Nat.Prime
    220140423803) :=
  ⟨prime_of_lucas 2 10
    [(2, 1), (13, 3), (23, 1), (2178271, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_149.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_347 : PLift (Nat.Prime
    316920139751) :=
  ⟨prime_of_lucas 13 10
    [(2, 1), (5, 3), (1267680559, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_286.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_348 : PLift (Nat.Prime
    327546921781) :=
  ⟨prime_of_lucas 6 10
    [(2, 2), (3, 2), (5, 1), (13, 1), (139977317, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_259.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_349 : PLift (Nat.Prime
    335830140263) :=
  ⟨prime_of_lucas 5 10
    [(2, 1), (1693, 1), (99181967, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_252.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_350 : PLift (Nat.Prime
    342209158013) :=
  ⟨prime_of_lucas 2 10
    [(2, 2), (23, 1), (3719664761, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_304.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_351 : PLift (Nat.Prime
    345973799239) :=
  ⟨prime_of_lucas 3 10
    [(2, 1), (3, 1), (57662299873, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_336.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_352 : PLift (Nat.Prime
    359615615111) :=
  ⟨prime_of_lucas 7 10
    [(2, 1), (5, 1), (35961561511, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_330.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_353 : PLift (Nat.Prime
    422353124387) :=
  ⟨prime_of_lucas 2 10
    [(2, 1), (1181, 1), (1669, 1), (107137, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_6.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_354 : PLift (Nat.Prime
    432471592187) :=
  ⟨prime_of_lucas 2 10
    [(2, 1), (47, 1), (53, 1), (86806823, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_247.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_355 : PLift (Nat.Prime
    446345314021) :=
  ⟨prime_of_lucas 7 10
    [(2, 2), (3, 2), (5, 1), (2479696189, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_297.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_356 : PLift (Nat.Prime
    449479529969) :=
  ⟨prime_of_lucas 3 10
    [(2, 4), (7, 2), (573315727, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_277.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_357 : PLift (Nat.Prime
    477178959479) :=
  ⟨prime_of_lucas 17 10
    [(2, 1), (13, 1), (18353036903, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_322.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_358 : PLift (Nat.Prime
    506080828613) :=
  ⟨prime_of_lucas 2 10
    [(2, 2), (1931, 1), (65520563, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_240.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_359 : PLift (Nat.Prime
    561838742537) :=
  ⟨prime_of_lucas 3 10
    [(2, 3), (199, 1), (8999, 1), (39217, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_360 : PLift (Nat.Prime
    671660280527) :=
  ⟨prime_of_lucas 5 10
    [(2, 1), (335830140263, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_349.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_361 : PLift (Nat.Prime
    721895593997) :=
  ⟨prime_of_lucas 2 10
    [(2, 2), (67891, 1), (2658289, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_158.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_362 : PLift (Nat.Prime
    783635788751) :=
  ⟨prime_of_lucas 14 10
    [(2, 1), (5, 4), (23, 1), (29, 1), (337, 1), (2789, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_363 : PLift (Nat.Prime
    828914010139) :=
  ⟨prime_of_lucas 3 10
    [(2, 1), (3, 5), (3041, 1), (560863, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_93.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_364 : PLift (Nat.Prime
    907426072789) :=
  ⟨prime_of_lucas 2 10
    [(2, 2), (3, 1), (75618839399, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_337.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_365 : PLift (Nat.Prime
    954357918959) :=
  ⟨prime_of_lucas 7 10
    [(2, 1), (477178959479, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_357.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_366 : PLift (Nat.Prime
    999203056517) :=
  ⟨prime_of_lucas 2 10
    [(2, 2), (7, 1), (35685823447, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_329.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_367 : PLift (Nat.Prime
    1141732569581) :=
  ⟨prime_of_lucas 2 11
    [(2, 2), (5, 1), (57086628479, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_335.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_368 : PLift (Nat.Prime
    1208487902981) :=
  ⟨prime_of_lucas 2 11
    [(2, 2), (5, 1), (71, 2), (599, 1), (20011, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_369 : PLift (Nat.Prime
    1218401858521) :=
  ⟨prime_of_lucas 29 11
    [(2, 3), (3, 3), (5, 1), (7, 1), (11, 1), (17, 1), (37, 1), (23293, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_370 : PLift (Nat.Prime
    1590173226989) :=
  ⟨prime_of_lucas 2 11
    [(2, 2), (31, 1), (12823977637, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_315.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_371 : PLift (Nat.Prime
    1737265130813) :=
  ⟨prime_of_lucas 2 11
    [(2, 2), (227, 1), (4457, 1), (429277, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_80.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_372 : PLift (Nat.Prime
    1759782949297) :=
  ⟨prime_of_lucas 5 11
    [(2, 4), (3, 1), (36662144777, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_331.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_373 : PLift (Nat.Prime
    2086253441479) :=
  ⟨prime_of_lucas 3 11
    [(2, 1), (3, 2), (1669, 1), (69444559, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_243.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_374 : PLift (Nat.Prime
    2549922997673) :=
  ⟨prime_of_lucas 3 11
    [(2, 3), (39829, 1), (8002721, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_185.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_375 : PLift (Nat.Prime
    2583767338723) :=
  ⟨prime_of_lucas 2 11
    [(2, 1), (3, 2), (59, 1), (14533, 1), (167407, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_27.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_376 : PLift (Nat.Prime
    2709608846011) :=
  ⟨prime_of_lucas 3 11
    [(2, 1), (3, 1), (5, 1), (11, 1), (8210935897, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_310.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_377 : PLift (Nat.Prime
    4426963846951) :=
  ⟨prime_of_lucas 3 11
    [(2, 1), (3, 1), (5, 2), (79, 1), (373583447, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_274.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_378 : PLift (Nat.Prime
    5031791015137) :=
  ⟨prime_of_lucas 5 11
    [(2, 5), (3, 1), (52414489741, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_333.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_379 : PLift (Nat.Prime
    5217597514387) :=
  ⟨prime_of_lucas 11 11
    [(2, 1), (3, 2), (19, 1), (15256133083, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_320.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_380 : PLift (Nat.Prime
    6194151297641) :=
  ⟨prime_of_lucas 6 11
    [(2, 3), (5, 1), (67003, 1), (2311147, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_152.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_381 : PLift (Nat.Prime
    6266945448277) :=
  ⟨prime_of_lucas 2 11
    [(2, 2), (3, 1), (67, 1), (1097, 1), (7105477, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_182.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_382 : PLift (Nat.Prime
    6481194066407) :=
  ⟨prime_of_lucas 5 11
    [(2, 1), (223, 1), (14531825261, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_319.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_383 : PLift (Nat.Prime
    9094093113701) :=
  ⟨prime_of_lucas 10 11
    [(2, 2), (5, 2), (7, 1), (12991561591, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_316.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_384 : PLift (Nat.Prime
    10527070141219) :=
  ⟨prime_of_lucas 2 11
    [(2, 1), (3, 1), (19, 1), (233, 1), (1019, 1), (388931, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_75.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_385 : PLift (Nat.Prime
    12388302595283) :=
  ⟨prime_of_lucas 2 11
    [(2, 1), (6194151297641, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_380.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_386 : PLift (Nat.Prime
    13494720463163) :=
  ⟨prime_of_lucas 2 11
    [(2, 1), (30467, 1), (221464543, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_269.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_387 : PLift (Nat.Prime
    15742834692929) :=
  ⟨prime_of_lucas 3 11
    [(2, 6), (7, 2), (17, 1), (67, 1), (443, 1), (9949, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_388 : PLift (Nat.Prime
    17000041083769) :=
  ⟨prime_of_lucas 11 11
    [(2, 3), (3, 2), (877, 1), (1481, 1), (181787, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_34.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_389 : PLift (Nat.Prime
    17549778199829) :=
  ⟨prime_of_lucas 2 11
    [(2, 2), (7, 2), (66463, 1), (1347211, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_127.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_390 : PLift (Nat.Prime
    19425647262193) :=
  ⟨prime_of_lucas 10 12
    [(2, 4), (3, 1), (163733, 1), (2471713, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_24.down, certificate_155.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_391 : PLift (Nat.Prime
    21895832328317) :=
  ⟨prime_of_lucas 2 12
    [(2, 2), (61, 1), (463, 1), (769, 1), (252037, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_58.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_392 : PLift (Nat.Prime
    30638625372941) :=
  ⟨prime_of_lucas 2 12
    [(2, 2), (5, 1), (13, 2), (1663, 1), (5450801, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_173.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_393 : PLift (Nat.Prime
    33118778142479) :=
  ⟨prime_of_lucas 7 12
    [(2, 1), (7, 1), (1523, 1), (9029, 1), (172031, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_29.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_394 : PLift (Nat.Prime
    33261485217707) :=
  ⟨prime_of_lucas 2 12
    [(2, 1), (37, 1), (449479529969, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_356.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_395 : PLift (Nat.Prime
    33733334668597) :=
  ⟨prime_of_lucas 2 12
    [(2, 2), (3, 1), (131, 1), (223, 1), (2377, 1), (40483, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_396 : PLift (Nat.Prime
    123629286874369) :=
  ⟨prime_of_lucas 7 12
    [(2, 8), (3, 1), (11, 1), (151, 1), (96914891, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_251.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_397 : PLift (Nat.Prime
    124033511705143) :=
  ⟨prime_of_lucas 5 12
    [(2, 1), (3, 1), (13, 1), (1590173226989, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_370.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_398 : PLift (Nat.Prime
    138358047602221) :=
  ⟨prime_of_lucas 2 12
    [(2, 2), (3, 1), (5, 1), (19, 1), (102499, 1), (1184077, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_4.down, certificate_122.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_399 : PLift (Nat.Prime
    153933854418247) :=
  ⟨prime_of_lucas 3 12
    [(2, 1), (3, 1), (7, 1), (17, 1), (215593633639, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_345.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_400 : PLift (Nat.Prime
    208703900575481) :=
  ⟨prime_of_lucas 3 12
    [(2, 3), (5, 1), (5217597514387, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_379.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_401 : PLift (Nat.Prime
    227302362326797) :=
  ⟨prime_of_lucas 5 12
    [(2, 2), (3, 1), (1018613, 1), (18595741, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_112.down, certificate_208.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_402 : PLift (Nat.Prime
    266164353540119) :=
  ⟨prime_of_lucas 11 12
    [(2, 1), (11, 2), (19, 1), (2273, 1), (25467217, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_216.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_403 : PLift (Nat.Prime
    327770216897177) :=
  ⟨prime_of_lucas 3 13
    [(2, 3), (61, 1), (671660280527, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_360.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_404 : PLift (Nat.Prime
    351523799217881) :=
  ⟨prime_of_lucas 3 13
    [(2, 3), (5, 1), (61, 1), (3643, 1), (39546289, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_226.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_405 : PLift (Nat.Prime
    355178037085139) :=
  ⟨prime_of_lucas 2 13
    [(2, 1), (67, 1), (293, 1), (1867, 1), (4845397, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_170.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_406 : PLift (Nat.Prime
    411741072126401) :=
  ⟨prime_of_lucas 3 13
    [(2, 6), (5, 2), (172421, 1), (1492499, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_30.down, certificate_130.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_407 : PLift (Nat.Prime
    419230845628519) :=
  ⟨prime_of_lucas 3 13
    [(2, 1), (3, 1), (7, 1), (11, 1), (907426072789, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_364.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_408 : PLift (Nat.Prime
    508151447632109) :=
  ⟨prime_of_lucas 2 13
    [(2, 2), (7, 1), (23, 1), (29, 1), (61723, 1), (440821, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_83.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_409 : PLift (Nat.Prime
    611939391133841) :=
  ⟨prime_of_lucas 3 13
    [(2, 4), (5, 1), (7, 1), (11, 1), (23, 1), (29, 1), (148936747, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_261.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_410 : PLift (Nat.Prime
    646813440591067) :=
  ⟨prime_of_lucas 2 13
    [(2, 1), (3, 2), (7, 1), (31, 1), (1307, 1), (4903, 1), (25841, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_411 : PLift (Nat.Prime
    719008011621013) :=
  ⟨prime_of_lucas 5 13
    [(2, 2), (3, 1), (83, 1), (721895593997, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_361.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_412 : PLift (Nat.Prime
    794294431350649) :=
  ⟨prime_of_lucas 7 13
    [(2, 3), (3, 1), (167, 1), (3881, 1), (6907, 1), (7393, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_413 : PLift (Nat.Prime
    893038584923321) :=
  ⟨prime_of_lucas 3 13
    [(2, 3), (5, 1), (11, 2), (184512104323, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_343.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_414 : PLift (Nat.Prime
    946776772767733) :=
  ⟨prime_of_lucas 2 13
    [(2, 2), (3, 1), (173, 1), (17827, 1), (25582441, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_217.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_415 : PLift (Nat.Prime
    982955480494877) :=
  ⟨prime_of_lucas 2 13
    [(2, 2), (7, 1), (47, 1), (79, 1), (9454767809, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_311.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_416 : PLift (Nat.Prime
    987000452286161) :=
  ⟨prime_of_lucas 3 13
    [(2, 4), (5, 1), (13, 2), (17, 1), (613, 1), (7005373, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_180.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_417 : PLift (Nat.Prime
    1579745684365669) :=
  ⟨prime_of_lucas 2 13
    [(2, 2), (3, 2), (271, 1), (859, 1), (188504717, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_266.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_418 : PLift (Nat.Prime
    1711103347292551) :=
  ⟨prime_of_lucas 3 13
    [(2, 1), (3, 1), (5, 2), (181, 1), (32497, 1), (1939381, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_144.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_419 : PLift (Nat.Prime
    1836901612531121) :=
  ⟨prime_of_lucas 3 13
    [(2, 4), (5, 1), (19, 1), (1208487902981, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_368.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_420 : PLift (Nat.Prime
    1891510072076719) :=
  ⟨prime_of_lucas 3 13
    [(2, 1), (3, 4), (17, 1), (71, 1), (9673560977, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_312.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_421 : PLift (Nat.Prime
    2143880260737119) :=
  ⟨prime_of_lucas 7 13
    [(2, 1), (11551, 1), (12149, 1), (7638541, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_184.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_422 : PLift (Nat.Prime
    2181974433978149) :=
  ⟨prime_of_lucas 2 13
    [(2, 2), (9497, 1), (51673, 1), (1111577, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_115.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_423 : PLift (Nat.Prime
    2504446806905773) :=
  ⟨prime_of_lucas 5 13
    [(2, 2), (3, 1), (208703900575481, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_400.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_424 : PLift (Nat.Prime
    3193972242481429) :=
  ⟨prime_of_lucas 7 13
    [(2, 2), (3, 1), (266164353540119, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_402.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_425 : PLift (Nat.Prime
    3737912295498803) :=
  ⟨prime_of_lucas 2 13
    [(2, 1), (61, 1), (30638625372941, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_392.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_426 : PLift (Nat.Prime
    6202042974473939) :=
  ⟨prime_of_lucas 2 14
    [(2, 1), (1031, 1), (4657, 1), (645862207, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_278.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_427 : PLift (Nat.Prime
    12587456995674943) :=
  ⟨prime_of_lucas 3 14
    [(2, 1), (3, 1), (31, 1), (3259, 1), (20765418833, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_323.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_428 : PLift (Nat.Prime
    15817384384664111) :=
  ⟨prime_of_lucas 13 14
    [(2, 1), (5, 1), (1583, 1), (999203056517, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_366.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_429 : PLift (Nat.Prime
    21422621719312361) :=
  ⟨prime_of_lucas 3 14
    [(2, 3), (5, 1), (17, 1), (1405699, 1), (22411523, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_128.down, certificate_211.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_430 : PLift (Nat.Prime
    33964974329004361) :=
  ⟨prime_of_lucas 7 14
    [(2, 3), (3, 2), (5, 1), (37, 1), (2549922997673, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_374.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_431 : PLift (Nat.Prime
    35159095544497543) :=
  ⟨prime_of_lucas 3 14
    [(2, 1), (3, 2), (282461, 1), (6915231079, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_61.down, certificate_308.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_432 : PLift (Nat.Prime
    37785047207315153) :=
  ⟨prime_of_lucas 3 14
    [(2, 4), (71, 1), (33261485217707, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_394.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_433 : PLift (Nat.Prime
    53168597252160457) :=
  ⟨prime_of_lucas 5 14
    [(2, 3), (3, 1), (11, 1), (3835969, 1), (52502041, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_166.down, certificate_236.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_434 : PLift (Nat.Prime
    71195235718752083) :=
  ⟨prime_of_lucas 5 14
    [(2, 1), (7, 1), (41, 1), (124033511705143, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_397.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_435 : PLift (Nat.Prime
    81909788421211403) :=
  ⟨prime_of_lucas 2 15
    [(2, 1), (37, 1), (41, 1), (499, 1), (6689, 1), (8088323, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_186.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_436 : PLift (Nat.Prime
    89379298751034767) :=
  ⟨prime_of_lucas 13 15
    [(2, 1), (17, 1), (19, 1), (138358047602221, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_398.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_437 : PLift (Nat.Prime
    91642926227082259) :=
  ⟨prime_of_lucas 2 15
    [(2, 1), (3, 1), (7, 1), (2181974433978149, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_422.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_438 : PLift (Nat.Prime
    120279901668025667) :=
  ⟨prime_of_lucas 2 15
    [(2, 1), (7, 2), (313, 1), (9643, 1), (13681, 1), (29723, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_439 : PLift (Nat.Prime
    124040859489478781) :=
  ⟨prime_of_lucas 2 15
    [(2, 2), (5, 1), (6202042974473939, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_426.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_440 : PLift (Nat.Prime
    157628266924284929) :=
  ⟨prime_of_lucas 3 15
    [(2, 10), (153933854418247, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_399.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_441 : PLift (Nat.Prime
    189481463174583247) :=
  ⟨prime_of_lucas 3 15
    [(2, 1), (3, 1), (332489, 1), (94981319269, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_68.down, certificate_339.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_442 : PLift (Nat.Prime
    232458681317299127) :=
  ⟨prime_of_lucas 5 15
    [(2, 1), (23099, 1), (5031791015137, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_378.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_443 : PLift (Nat.Prime
    317308283081209201) :=
  ⟨prime_of_lucas 13 15
    [(2, 4), (3, 1), (5, 2), (11, 1), (29, 1), (828914010139, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_363.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_444 : PLift (Nat.Prime
    425343911254779397) :=
  ⟨prime_of_lucas 2 15
    [(2, 2), (3, 1), (11, 1), (37, 1), (97, 1), (683, 1), (1314534919, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_287.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_445 : PLift (Nat.Prime
    1326242964247469363) :=
  ⟨prime_of_lucas 2 16
    [(2, 1), (19, 2), (1836901612531121, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_419.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_446 : PLift (Nat.Prime
    1340222256806324737) :=
  ⟨prime_of_lucas 7 16
    [(2, 9), (3, 1), (13, 2), (113, 1), (45689926783, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_332.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_447 : PLift (Nat.Prime
    1621589091807655067) :=
  ⟨prime_of_lucas 2 16
    [(2, 1), (107, 1), (13487, 1), (561838742537, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_359.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_448 : PLift (Nat.Prime
    1962678620880307697) :=
  ⟨prime_of_lucas 3 16
    [(2, 4), (37, 1), (6551, 1), (506080828613, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_358.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_449 : PLift (Nat.Prime
    1972017715333607047) :=
  ⟨prime_of_lucas 3 16
    [(2, 1), (3, 2), (7, 1), (1721, 1), (9094093113701, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_383.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_450 : PLift (Nat.Prime
    2934904037345013421) :=
  ⟨prime_of_lucas 2 16
    [(2, 2), (3, 2), (5, 1), (712199, 1), (22893913681, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_100.down, certificate_325.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_451 : PLift (Nat.Prime
    4019109325682324693) :=
  ⟨prime_of_lucas 3 16
    [(2, 2), (7, 1), (13, 1), (45887, 1), (274007, 1), (878167, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_59.down, certificate_108.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_452 : PLift (Nat.Prime
    4071008595291180481) :=
  ⟨prime_of_lucas 34 16
    [(2, 6), (3, 2), (5, 1), (7, 1), (1451, 1), (240437, 1), (578819, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_49.down, certificate_95.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_453 : PLift (Nat.Prime
    4987298454882600611) :=
  ⟨prime_of_lucas 2 16
    [(2, 1), (5, 1), (13, 1), (17, 1), (2003971, 1), (1126112171, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_146.down, certificate_284.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_454 : PLift (Nat.Prime
    8258055260211219989) :=
  ⟨prime_of_lucas 2 16
    [(2, 2), (7, 2), (1249, 1), (33733334668597, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_395.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_455 : PLift (Nat.Prime
    11169368293652826239) :=
  ⟨prime_of_lucas 11 16
    [(2, 1), (79, 1), (89, 1), (794294431350649, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_412.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_456 : PLift (Nat.Prime
    13265929662829692929) :=
  ⟨prime_of_lucas 3 16
    [(2, 11), (23, 1), (109, 1), (2583767338723, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_375.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_457 : PLift (Nat.Prime
    16381957684242280601) :=
  ⟨prime_of_lucas 15 16
    [(2, 3), (5, 2), (81909788421211403, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_435.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_458 : PLift (Nat.Prime
    21464222662873918049) :=
  ⟨prime_of_lucas 6 17
    [(2, 5), (11, 1), (157, 1), (2161, 1), (4019, 1), (44719823, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_232.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_459 : PLift (Nat.Prime
    24093563738672476513) :=
  ⟨prime_of_lucas 7 17
    [(2, 5), (3, 3), (2251, 1), (12388302595283, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_385.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_460 : PLift (Nat.Prime
    28660513081810856903) :=
  ⟨prime_of_lucas 5 17
    [(2, 1), (313, 1), (997, 1), (59971, 1), (765725621, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_280.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_461 : PLift (Nat.Prime
    29188603652537791207) :=
  ⟨prime_of_lucas 7 17
    [(2, 1), (3, 2), (1621589091807655067, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_447.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_462 : PLift (Nat.Prime
    30044762825740476643) :=
  ⟨prime_of_lucas 2 17
    [(2, 1), (3, 2), (23, 1), (24662843, 1), (2942559821, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_215.down, certificate_300.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_463 : PLift (Nat.Prime
    33634678006608175307) :=
  ⟨prime_of_lucas 2 17
    [(2, 1), (53, 1), (317308283081209201, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_443.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_464 : PLift (Nat.Prime
    63007167616871302189) :=
  ⟨prime_of_lucas 6 17
    [(2, 2), (3, 4), (7, 2), (13, 1), (29, 1), (10527070141219, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_384.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_465 : PLift (Nat.Prime
    67495021428117557629) :=
  ⟨prime_of_lucas 2 17
    [(2, 2), (3, 2), (587, 1), (3193972242481429, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_424.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_466 : PLift (Nat.Prime
    84501320959955344607) :=
  ⟨prime_of_lucas 5 17
    [(2, 1), (7, 1), (3191, 1), (1891510072076719, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_420.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_467 : PLift (Nat.Prime
    106638602493665414057) :=
  ⟨prime_of_lucas 3 17
    [(2, 3), (83, 1), (168281, 1), (954357918959, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_28.down, certificate_365.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_468 : PLift (Nat.Prime
    122834249826564638599) :=
  ⟨prime_of_lucas 3 17
    [(2, 1), (3, 1), (479, 1), (27972563, 1), (1527919429, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_220.down, certificate_293.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_469 : PLift (Nat.Prime
    156371156111139567347) :=
  ⟨prime_of_lucas 2 17
    [(2, 1), (7, 1), (11169368293652826239, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_455.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_470 : PLift (Nat.Prime
    193135976348883743093) :=
  ⟨prime_of_lucas 2 17
    [(2, 2), (17, 1), (118226167, 1), (24023742107, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_255.down, certificate_326.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_471 : PLift (Nat.Prime
    262966288154445634663) :=
  ⟨prime_of_lucas 3 17
    [(2, 1), (3, 2), (20807, 1), (511361, 1), (1373063117, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_87.down, certificate_291.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_472 : PLift (Nat.Prime
    290972268463665294299) :=
  ⟨prime_of_lucas 2 17
    [(2, 1), (13, 1), (127, 1), (3253, 1), (6133, 1), (10111, 1), (436841, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_82.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_473 : PLift (Nat.Prime
    291639436422735866923) :=
  ⟨prime_of_lucas 5 17
    [(2, 1), (3, 2), (109, 1), (157, 1), (946776772767733, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_414.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_474 : PLift (Nat.Prime
    376032944349473646379) :=
  ⟨prime_of_lucas 2 18
    [(2, 1), (3, 1), (11, 1), (13, 2), (65349077, 1), (515888441, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_239.down, certificate_276.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_475 : PLift (Nat.Prime
    426413220507053690831) :=
  ⟨prime_of_lucas 7 18
    [(2, 1), (5, 1), (2508307, 1), (17000041083769, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_156.down, certificate_388.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_476 : PLift (Nat.Prime
    535576439924875633133) :=
  ⟨prime_of_lucas 2 18
    [(2, 2), (283, 1), (17259659, 1), (27412132739, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_202.down, certificate_328.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_477 : PLift (Nat.Prime
    691862562314219605583) :=
  ⟨prime_of_lucas 5 18
    [(2, 1), (7, 1), (13, 1), (107, 1), (223, 1), (863, 1), (5039, 1), (36635713, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_224.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_478 : PLift (Nat.Prime
    698766139578260610707) :=
  ⟨prime_of_lucas 2 18
    [(2, 1), (19, 1), (109, 1), (130981, 1), (219377, 1), (5871139, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_13.down, certificate_42.down, certificate_176.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_479 : PLift (Nat.Prime
    865563889447873524197) :=
  ⟨prime_of_lucas 2 18
    [(2, 2), (71, 1), (89, 1), (1554613, 1), (22027666267, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_133.down, certificate_324.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_480 : PLift (Nat.Prime
    1294892430725063996801) :=
  ⟨prime_of_lucas 3 18
    [(2, 7), (5, 2), (13, 1), (751, 1), (30427, 1), (1362201299, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_289.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_481 : PLift (Nat.Prime
    1334762699292844392449) :=
  ⟨prime_of_lucas 3 18
    [(2, 15), (19, 1), (2143880260737119, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_421.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_482 : PLift (Nat.Prime
    1408753937925606442081) :=
  ⟨prime_of_lucas 11 18
    [(2, 5), (3, 1), (5, 1), (2934904037345013421, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_450.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_483 : PLift (Nat.Prime
    1512172022804911252537) :=
  ⟨prime_of_lucas 35 18
    [(2, 3), (3, 1), (63007167616871302189, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_464.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_484 : PLift (Nat.Prime
    1523451846002444450149) :=
  ⟨prime_of_lucas 2 18
    [(2, 2), (3, 1), (7, 1), (439, 1), (751, 1), (1571309, 1), (35009297, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_134.down, certificate_223.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_485 : PLift (Nat.Prime
    4761423972943161932533) :=
  ⟨prime_of_lucas 2 19
    [(2, 2), (3, 1), (19, 2), (397, 1), (3533, 1), (783635788751, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_362.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_486 : PLift (Nat.Prime
    5607580715575303487993) :=
  ⟨prime_of_lucas 3 19
    [(2, 3), (263, 1), (6473, 1), (411741072126401, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_406.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_487 : PLift (Nat.Prime
    6048688091219645010149) :=
  ⟨prime_of_lucas 2 19
    [(2, 2), (1512172022804911252537, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_483.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_488 : PLift (Nat.Prime
    11996063036724138561619) :=
  ⟨prime_of_lucas 2 19
    [(2, 1), (3, 1), (11, 1), (13, 1), (8171, 1), (1711103347292551, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_418.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_489 : PLift (Nat.Prime
    13293634692624883828883) :=
  ⟨prime_of_lucas 2 19
    [(2, 1), (7, 1), (17, 1), (103, 1), (443, 1), (23291, 1), (79201, 1), (663601, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_99.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_490 : PLift (Nat.Prime
    32694748623263565013477) :=
  ⟨prime_of_lucas 5 19
    [(2, 2), (3, 1), (7, 1), (863, 1), (4909, 1), (16189, 1), (5675117603, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_307.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_491 : PLift (Nat.Prime
    32918711144982980485577) :=
  ⟨prime_of_lucas 3 19
    [(2, 3), (243301, 1), (1429801, 1), (11828599997, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_51.down, certificate_129.down, certificate_313.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_492 : PLift (Nat.Prime
    34825758886458361448219) :=
  ⟨prime_of_lucas 2 19
    [(2, 1), (17, 1), (509, 1), (4764619, 1), (422353124387, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_169.down, certificate_353.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_493 : PLift (Nat.Prime
    36392592455575456065311) :=
  ⟨prime_of_lucas 11 19
    [(2, 1), (5, 1), (41, 1), (73, 1), (1987, 1), (611939391133841, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_409.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_494 : PLift (Nat.Prime
    48389504729757160081193) :=
  ⟨prime_of_lucas 3 19
    [(2, 3), (6048688091219645010149, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_487.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_495 : PLift (Nat.Prime
    70398298265134308842587) :=
  ⟨prime_of_lucas 2 19
    [(2, 1), (3, 1), (17, 1), (1259, 1), (6067, 1), (11939, 1), (30839, 1), (245411, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_54.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_496 : PLift (Nat.Prime
    75739020440045717179741) :=
  ⟨prime_of_lucas 6 20
    [(2, 2), (3, 1), (5, 1), (7, 1), (23, 1), (223, 1), (35159095544497543, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_431.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_497 : PLift (Nat.Prime
    151990522360073347588663) :=
  ⟨prime_of_lucas 3 20
    [(2, 1), (3, 1), (1443423013, 1), (17549778199829, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_292.down, certificate_389.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_498 : PLift (Nat.Prime
    172824346929789628284929) :=
  ⟨prime_of_lucas 3 20
    [(2, 15), (59, 1), (248579, 1), (359615615111, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_55.down, certificate_352.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_499 : PLift (Nat.Prime
    360239560686795753231083) :=
  ⟨prime_of_lucas 2 20
    [(2, 1), (479, 1), (376032944349473646379, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_474.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_500 : PLift (Nat.Prime
    428230489111932428603197) :=
  ⟨prime_of_lucas 2 20
    [(2, 2), (3, 1), (89, 1), (137, 1), (938919617, 1), (3117147493, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_283.down, certificate_301.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_501 : PLift (Nat.Prime
    578309248095756785837617) :=
  ⟨prime_of_lucas 5 20
    [(2, 4), (3, 1), (31, 1), (271, 1), (825509, 1), (1737265130813, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_107.down, certificate_371.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_502 : PLift (Nat.Prime
    702323278225683510802979) :=
  ⟨prime_of_lucas 2 20
    [(2, 1), (11, 1), (13, 2), (47, 1), (4019109325682324693, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_451.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_503 : PLift (Nat.Prime
    751374871145456442045467) :=
  ⟨prime_of_lucas 2 20
    [(2, 1), (17, 1), (19, 1), (71, 1), (16381957684242280601, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_457.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_504 : PLift (Nat.Prime
    1234365948295696243949569) :=
  ⟨prime_of_lucas 13 21
    [(2, 16), (3, 1), (6361, 1), (987000452286161, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_416.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_505 : PLift (Nat.Prime
    1906856808782352306401563) :=
  ⟨prime_of_lucas 2 21
    [(2, 1), (3, 1), (3761, 1), (84501320959955344607, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_466.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_506 : PLift (Nat.Prime
    1950279978328488017495539) :=
  ⟨prime_of_lucas 2 21
    [(2, 1), (3, 1), (19, 1), (67, 1), (13877, 1), (88843, 1), (200891, 1), (1030951, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_40.down, certificate_113.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_507 : PLift (Nat.Prime
    3100013764960783530622571) :=
  ⟨prime_of_lucas 2 21
    [(2, 1), (5, 1), (47, 1), (101, 1), (4219, 1), (44240003, 1), (349880483, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_231.down, certificate_273.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_508 : PLift (Nat.Prime
    3585666183808420397545669) :=
  ⟨prime_of_lucas 6 21
    [(2, 2), (3, 2), (863, 1), (3761, 1), (139397, 1), (220140423803, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_16.down, certificate_346.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_509 : PLift (Nat.Prime
    3679282059543691964826977) :=
  ⟨prime_of_lucas 3 21
    [(2, 5), (313, 1), (433, 1), (509, 1), (578399, 1), (2881612337, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_94.down, certificate_299.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_510 : PLift (Nat.Prime
    4614256570276687223803673) :=
  ⟨prime_of_lucas 3 21
    [(2, 3), (11, 1), (3083, 1), (6791, 1), (2504446806905773, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_423.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_511 : PLift (Nat.Prime
    5215826710960557779114429) :=
  ⟨prime_of_lucas 2 21
    [(2, 2), (19, 1), (53, 1), (1294892430725063996801, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_480.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_512 : PLift (Nat.Prime
    10472763098655161363523703) :=
  ⟨prime_of_lucas 3 21
    [(2, 1), (3, 1), (7, 1), (229639, 1), (245279, 1), (4426963846951, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_46.down, certificate_53.down, certificate_377.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_513 : PLift (Nat.Prime
    11809115382542987042386693) :=
  ⟨prime_of_lucas 5 21
    [(2, 2), (3, 1), (7, 1), (83, 1), (863, 1), (1962678620880307697, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_448.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_514 : PLift (Nat.Prime
    15503244386075144283822487) :=
  ⟨prime_of_lucas 3 21
    [(2, 1), (3, 1), (71, 1), (36392592455575456065311, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_493.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_515 : PLift (Nat.Prime
    17385939997479987954843649) :=
  ⟨prime_of_lucas 11 21
    [(2, 19), (3, 1), (7, 1), (243643, 1), (6481194066407, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_52.down, certificate_382.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_516 : PLift (Nat.Prime
    37712961447141653721638627) :=
  ⟨prime_of_lucas 2 22
    [(2, 1), (10039, 1), (75703, 1), (3350857, 1), (7404593177, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_162.down, certificate_309.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_517 : PLift (Nat.Prime
    38276784732489686776502017) :=
  ⟨prime_of_lucas 7 22
    [(2, 8), (3, 1), (19, 1), (101, 1), (73883, 1), (351523799217881, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_404.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_518 : PLift (Nat.Prime
    45754153382088819018964897) :=
  ⟨prime_of_lucas 5 22
    [(2, 5), (3, 1), (139, 1), (313, 1), (3691, 1), (5815223, 1), (510375401, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_175.down, certificate_275.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_519 : PLift (Nat.Prime
    60439738311156482309433319) :=
  ⟨prime_of_lucas 6 22
    [(2, 1), (3, 1), (7, 1), (19, 1), (75739020440045717179741, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_496.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_520 : PLift (Nat.Prime
    62646294110211468458422531) :=
  ⟨prime_of_lucas 28 22
    [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (190783, 1), (120279901668025667, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_36.down, certificate_438.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_521 : PLift (Nat.Prime
    63130863295927887089972021) :=
  ⟨prime_of_lucas 2 22
    [(2, 2), (5, 1), (7, 2), (2207, 1), (29188603652537791207, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_461.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_522 : PLift (Nat.Prime
    68658972108853486528301701) :=
  ⟨prime_of_lucas 11 22
    [(2, 2), (3, 1), (5, 2), (7, 1), (32694748623263565013477, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_490.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_523 : PLift (Nat.Prime
    120685132354210852680195109) :=
  ⟨prime_of_lucas 2 22
    [(2, 2), (3, 1), (11, 2), (59, 1), (1408753937925606442081, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_482.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_524 : PLift (Nat.Prime
    124022057568051603650155957) :=
  ⟨prime_of_lucas 5 22
    [(2, 2), (3, 4), (7, 1), (17, 1), (149, 1), (317, 1), (2539, 1), (6317, 1), (4246076869, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_305.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_525 : PLift (Nat.Prime
    131414392767630939364261499) :=
  ⟨prime_of_lucas 2 22
    [(2, 1), (59, 1), (269, 1), (77867, 1), (53168597252160457, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_433.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_526 : PLift (Nat.Prime
    132426246929249654584639489) :=
  ⟨prime_of_lucas 23 22
    [(2, 18), (3, 3), (13, 1), (3433, 1), (419230845628519, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_407.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_527 : PLift (Nat.Prime
    269492109612622662200329523) :=
  ⟨prime_of_lucas 2 22
    [(2, 1), (233, 1), (578309248095756785837617, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_501.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_528 : PLift (Nat.Prime
    596018570881512293134168099) :=
  ⟨prime_of_lucas 10 23
    [(2, 1), (3, 1), (11, 1), (41, 1), (7331, 1), (30044762825740476643, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_462.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_529 : PLift (Nat.Prime
    1122912827235652264271566913) :=
  ⟨prime_of_lucas 3 23
    [(2, 6), (13, 1), (17, 1), (127, 1), (317, 1), (1972017715333607047, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_449.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_530 : PLift (Nat.Prime
    1135347022096523321147622493) :=
  ⟨prime_of_lucas 2 23
    [(2, 2), (3, 1), (17, 1), (31, 1), (617, 1), (290972268463665294299, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_472.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_531 : PLift (Nat.Prime
    1274385996562884567898298849) :=
  ⟨prime_of_lucas 3 23
    [(2, 5), (823, 1), (48389504729757160081193, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_494.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_532 : PLift (Nat.Prime
    2042643580753300183111734451) :=
  ⟨prime_of_lucas 3 23
    [(2, 1), (3, 2), (5, 2), (13, 1), (79, 1), (62081, 1), (71195235718752083, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_434.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_533 : PLift (Nat.Prime
    2243982849907693662338004737) :=
  ⟨prime_of_lucas 3 23
    [(2, 8), (43, 1), (16943, 1), (21283, 1), (23289887, 1), (24272839, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_212.down, certificate_213.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_534 : PLift (Nat.Prime
    6467074870579177799704181333) :=
  ⟨prime_of_lucas 2 24
    [(2, 2), (53, 1), (89, 1), (349, 1), (4073, 1), (557551, 1), (432471592187, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_92.down, certificate_354.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_535 : PLift (Nat.Prime
    6467769363475900185742845661) :=
  ⟨prime_of_lucas 2 24
    [(2, 2), (3, 1), (5, 1), (173, 1), (29086037, 1), (21422621719312361, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_221.down, certificate_429.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_536 : PLift (Nat.Prime
    9954139289630503364624905351) :=
  ⟨prime_of_lucas 3 24
    [(2, 1), (3, 1), (5, 2), (17, 1), (181, 1), (3209, 1), (64254467, 1), (104595238799, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_238.down, certificate_340.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_537 : PLift (Nat.Prime
    12793656943828443978442946993) :=
  ⟨prime_of_lucas 3 24
    [(2, 4), (223, 1), (3585666183808420397545669, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_508.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_538 : PLift (Nat.Prime
    13112408559393270448951698179) :=
  ⟨prime_of_lucas 2 24
    [(2, 1), (11, 1), (596018570881512293134168099, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_528.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_539 : PLift (Nat.Prime
    13562137278229796605128910051) :=
  ⟨prime_of_lucas 3 24
    [(2, 1), (3, 2), (5, 2), (137, 1), (557, 2), (178559, 1), (882461, 1), (4499947, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_33.down, certificate_109.down, certificate_168.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_540 : PLift (Nat.Prime
    14915372730599647842166932209) :=
  ⟨prime_of_lucas 3 24
    [(2, 4), (17, 1), (967, 1), (1873, 1), (59581, 1), (508151447632109, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_408.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_541 : PLift (Nat.Prime
    32648411598301662385693145923) :=
  ⟨prime_of_lucas 2 24
    [(2, 1), (3, 2), (13, 1), (17, 1), (43, 1), (47, 1), (3769, 1), (2413981, 1), (446345314021, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_154.down, certificate_355.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_542 : PLift (Nat.Prime
    42843341677018137916201270187) :=
  ⟨prime_of_lucas 2 24
    [(2, 1), (33118778142479, 1), (646813440591067, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_393.down, certificate_410.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_543 : PLift (Nat.Prime
    61395860923034563367526595859) :=
  ⟨prime_of_lucas 2 24
    [(2, 1), (577, 1), (9883, 1), (43399, 1), (124040859489478781, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_439.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_544 : PLift (Nat.Prime
    147850099277984371881309924649) :=
  ⟨prime_of_lucas 13 25
    [(2, 3), (3, 2), (17, 1), (23, 1), (1103, 1), (4761423972943161932533, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_485.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_545 : PLift (Nat.Prime
    175458248458368856766458999439) :=
  ⟨prime_of_lucas 11 25
    [(2, 1), (7, 1), (101, 1), (139, 1), (3061, 1), (291639436422735866923, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_473.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_546 : PLift (Nat.Prime
    378087960234567001137780297601) :=
  ⟨prime_of_lucas 11 25
    [(2, 7), (3, 2), (5, 2), (7, 1), (13, 1), (35437, 1), (4071008595291180481, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_452.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_547 : PLift (Nat.Prime
    1106044964134911748328407059233) :=
  ⟨prime_of_lucas 3 25
    [(2, 5), (95947, 1), (360239560686795753231083, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_499.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_548 : PLift (Nat.Prime
    1599713844245978994772107177839) :=
  ⟨prime_of_lucas 17 26
    [(2, 1), (61, 1), (13112408559393270448951698179, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_538.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_549 : PLift (Nat.Prime
    1708829297056954372246242666427) :=
  ⟨prime_of_lucas 2 26
    [(2, 1), (3, 2), (7, 1), (13562137278229796605128910051, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_539.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_550 : PLift (Nat.Prime
    1726747684582968365899394646383) :=
  ⟨prime_of_lucas 5 26
    [(2, 1), (11, 1), (67, 1), (179, 1), (7561, 1), (865563889447873524197, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_479.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_551 : PLift (Nat.Prime
    2059976256215262782026288348567) :=
  ⟨prime_of_lucas 3 26
    [(2, 1), (3, 3), (17, 1), (2243982849907693662338004737, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_533.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_552 : PLift (Nat.Prime
    2933451123343881815725533561829) :=
  ⟨prime_of_lucas 2 26
    [(2, 2), (3, 1), (19, 1), (149, 1), (1559, 1), (41651, 1), (60733, 1), (21895832328317, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_391.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_553 : PLift (Nat.Prime
    3400903225068192530030837988479) :=
  ⟨prime_of_lucas 17 26
    [(2, 1), (317, 1), (17327, 1), (37489, 1), (8258055260211219989, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_454.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_554 : PLift (Nat.Prime
    4315182117069189230229112434719) :=
  ⟨prime_of_lucas 7 26
    [(2, 1), (65719, 1), (124847, 1), (262966288154445634663, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_12.down, certificate_471.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_555 : PLift (Nat.Prime
    4804813807125266661892204218847) :=
  ⟨prime_of_lucas 3 26
    [(2, 1), (3, 1), (19, 1), (2381, 1), (41617127, 1), (425343911254779397, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_227.down, certificate_444.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_556 : PLift (Nat.Prime
    7927363316879173052704850828647) :=
  ⟨prime_of_lucas 3 26
    [(2, 1), (3, 1), (379, 1), (12289, 1), (27239, 1), (45817, 1), (227302362326797, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_401.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_557 : PLift (Nat.Prime
    10260764965577927775274957910809) :=
  ⟨prime_of_lucas 7 26
    [(2, 3), (3, 2), (101, 1), (251623, 1), (5607580715575303487993, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_56.down, certificate_486.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_558 : PLift (Nat.Prime
    17367624642976495429442944892929) :=
  ⟨prime_of_lucas 7 26
    [(2, 23), (3, 1), (19, 1), (7283, 1), (4987298454882600611, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_453.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_559 : PLift (Nat.Prime
    64752650816975215305167351080321) :=
  ⟨prime_of_lucas 19 27
    [(2, 7), (3, 1), (5, 1), (509, 1), (2311823, 1), (28660513081810856903, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_153.down, certificate_460.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_560 : PLift (Nat.Prime
    64820408322187417248556750296827) :=
  ⟨prime_of_lucas 5 27
    [(2, 1), (47, 1), (73, 1), (311, 2), (1447, 1), (67495021428117557629, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_465.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_561 : PLift (Nat.Prime
    72905608867367603535469130398717) :=
  ⟨prime_of_lucas 2 27
    [(2, 2), (3, 7), (11, 1), (53, 1), (113, 1), (809, 1), (156371156111139567347, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_469.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_562 : PLift (Nat.Prime
    94807317602690746543663298341781) :=
  ⟨prime_of_lucas 2 27
    [(2, 2), (5, 1), (733, 1), (6467074870579177799704181333, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_534.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_563 : PLift (Nat.Prime
    96679723424012761810097628766091) :=
  ⟨prime_of_lucas 2 27
    [(2, 1), (5, 1), (41, 1), (109, 1), (62119, 1), (34825758886458361448219, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_492.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_564 : PLift (Nat.Prime
    121543332810515000952545390364713) :=
  ⟨prime_of_lucas 3 27
    [(2, 3), (242519, 1), (62646294110211468458422531, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_50.down, certificate_520.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_565 : PLift (Nat.Prime
    149333635178225086552473270619603) :=
  ⟨prime_of_lucas 2 27
    [(2, 1), (3, 2), (827, 1), (2953, 1), (6343, 1), (535576439924875633133, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_476.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_566 : PLift (Nat.Prime
    172428369926796924769929944629249) :=
  ⟨prime_of_lucas 22 27
    [(2, 27), (3, 1), (428230489111932428603197, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_500.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_567 : PLift (Nat.Prime
    417153144529410950849724760021313) :=
  ⟨prime_of_lucas 3 28
    [(2, 6), (19, 1), (23, 1), (14915372730599647842166932209, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_540.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_568 : PLift (Nat.Prime
    498166015529502447164110798799927) :=
  ⟨prime_of_lucas 5 28
    [(2, 1), (4057, 1), (61395860923034563367526595859, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_543.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_569 : PLift (Nat.Prime
    549594880921179613763409517559111) :=
  ⟨prime_of_lucas 7 28
    [(2, 1), (5, 1), (7, 1), (29, 1), (4447, 1), (27481, 1), (100907, 1), (121055437, 1), (181359949, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_1.down, certificate_256.down, certificate_265.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_570 : PLift (Nat.Prime
    599476370561122167593996626104287) :=
  ⟨prime_of_lucas 5 28
    [(2, 1), (271, 1), (1106044964134911748328407059233, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_547.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_571 : PLift (Nat.Prime
    1133853893950541155309997354291921) :=
  ⟨prime_of_lucas 3 28
    [(2, 4), (5, 1), (29, 1), (3719, 1), (131414392767630939364261499, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_525.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_572 : PLift (Nat.Prime
    1524345864293499265989799699283969) :=
  ⟨prime_of_lucas 3 28
    [(2, 25), (59, 1), (499, 1), (1039, 1), (93253, 1), (303491, 1), (52475537, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_64.down, certificate_235.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_573 : PLift (Nat.Prime
    1737349812172069703992847682040901) :=
  ⟨prime_of_lucas 11 28
    [(2, 2), (5, 2), (13, 1), (29, 1), (461, 1), (2017, 1), (2309, 1), (21464222662873918049, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_458.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_574 : PLift (Nat.Prime
    2449168741501132725039525015130537) :=
  ⟨prime_of_lucas 5 28
    [(2, 3), (3, 1), (67, 1), (12281, 1), (124022057568051603650155957, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_524.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_575 : PLift (Nat.Prime
    3210495495099476787290459651430937) :=
  ⟨prime_of_lucas 5 28
    [(2, 3), (3, 1), (31, 1), (4315182117069189230229112434719, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_554.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_576 : PLift (Nat.Prime
    5070082068575538536384076530037179) :=
  ⟨prime_of_lucas 2 28
    [(2, 1), (349, 1), (4767940589, 1), (1523451846002444450149, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_306.down, certificate_484.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_577 : PLift (Nat.Prime
    7183803817486143167213776060039289) :=
  ⟨prime_of_lucas 3 29
    [(2, 3), (7, 1), (29, 1), (1367, 1), (1697, 1), (1906856808782352306401563, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_505.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_578 : PLift (Nat.Prime
    9678268757688172918371248425925951) :=
  ⟨prime_of_lucas 7 29
    [(2, 1), (5, 2), (11, 2), (1599713844245978994772107177839, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_548.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_579 : PLift (Nat.Prime
    13783424492929992938965989995839489) :=
  ⟨prime_of_lucas 7 29
    [(2, 26), (3, 2), (11, 1), (2969, 1), (698766139578260610707, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_478.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_580 : PLift (Nat.Prime
    29041545260122774701006613138097567) :=
  ⟨prime_of_lucas 5 29
    [(2, 1), (7, 1), (19, 1), (53, 1), (2059976256215262782026288348567, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_551.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_581 : PLift (Nat.Prime
    152659289639288929594626669929299969) :=
  ⟨prime_of_lucas 11 30
    [(2, 27), (3, 1), (23, 1), (29, 1), (1723, 1), (3691, 1), (89379298751034767, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_436.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_582 : PLift (Nat.Prime
    1407271211948518939991883735850331699) :=
  ⟨prime_of_lucas 6 31
    [(2, 1), (11, 1), (1259, 1), (16249, 1), (101161, 1), (132967, 1), (232458681317299127, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_2.down, certificate_14.down, certificate_442.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_583 : PLift (Nat.Prime
    1524583466742664797844769694297899483) :=
  ⟨prime_of_lucas 2 31
    [(2, 1), (7, 1), (281, 1), (971, 1), (5813, 1), (68658972108853486528301701, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_522.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_584 : PLift (Nat.Prime
    2300109019307424320885500617241830869) :=
  ⟨prime_of_lucas 2 31
    [(2, 2), (7, 1), (13, 2), (353, 1), (619, 1), (11517949, 1), (193135976348883743093, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_197.down, certificate_470.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_585 : PLift (Nat.Prime
    2927751275282822567584173265377779591) :=
  ⟨prime_of_lucas 7 31
    [(2, 1), (5, 1), (7, 1), (13, 1), (17, 1), (4944341, 1), (38276784732489686776502017, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_171.down, certificate_517.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_586 : PLift (Nat.Prime
    3873951769408816675821235378040014819) :=
  ⟨prime_of_lucas 2 31
    [(2, 1), (3, 1), (881, 1), (652651, 1), (1122912827235652264271566913, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_98.down, certificate_529.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_587 : PLift (Nat.Prime
    5030788664543675404724657842271602621) :=
  ⟨prime_of_lucas 10 31
    [(2, 2), (3, 1), (5, 1), (12659, 1), (2136593, 1), (3100013764960783530622571, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_148.down, certificate_507.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_588 : PLift (Nat.Prime
    5085931138102578312759844274179848097) :=
  ⟨prime_of_lucas 5 31
    [(2, 5), (3, 1), (127, 1), (417153144529410950849724760021313, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_567.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_589 : PLift (Nat.Prime
    8735046448762260314665106810935858117) :=
  ⟨prime_of_lucas 2 31
    [(2, 2), (3, 1), (131, 1), (2849152627, 1), (1950279978328488017495539, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_298.down, certificate_506.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_590 : PLift (Nat.Prime
    17243979985928995929663669942959996929) :=
  ⟨prime_of_lucas 7 31
    [(2, 30), (3, 3), (13, 1), (45754153382088819018964897, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_518.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_591 : PLift (Nat.Prime
    43304759792170148690067379716688435813) :=
  ⟨prime_of_lucas 2 32
    [(2, 2), (3, 2), (13, 1), (1429, 1), (64752650816975215305167351080321, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_559.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_592 : PLift (Nat.Prime
    80825448475130736514637259960182684549) :=
  ⟨prime_of_lucas 2 32
    [(2, 2), (7, 3), (11, 1), (538019, 1), (9954139289630503364624905351, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_90.down, certificate_536.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_593 : PLift (Nat.Prime
    132878584479298928784926868429799948289) :=
  ⟨prime_of_lucas 3 32
    [(2, 30), (109, 1), (1135347022096523321147622493, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_530.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_594 : PLift (Nat.Prime
    361400708407812163492267008599160707027) :=
  ⟨prime_of_lucas 2 33
    [(2, 1), (1553, 1), (30071, 1), (1051663, 1), (3679282059543691964826977, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_114.down, certificate_509.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_595 : PLift (Nat.Prime
    369615960057785306890263557546788991423) :=
  ⟨prime_of_lucas 5 33
    [(2, 1), (389, 1), (419, 1), (1133853893950541155309997354291921, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_571.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_596 : PLift (Nat.Prime
    376451930581173106634925231975654320123) :=
  ⟨prime_of_lucas 2 33
    [(2, 1), (7, 1), (10979, 1), (2449168741501132725039525015130537, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_574.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_597 : PLift (Nat.Prime
    454207927441162495200555770069924917691) :=
  ⟨prime_of_lucas 2 33
    [(2, 1), (5, 1), (13, 1), (113, 1), (283, 1), (23549, 1), (140939, 1), (32918711144982980485577, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_18.down, certificate_491.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_598 : PLift (Nat.Prime
    1175052499385198777348818864805731761349) :=
  ⟨prime_of_lucas 2 33
    [(2, 2), (3, 1), (333349, 1), (1878281, 1), (6819013, 1), (18823667, 1), (1218401858521, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_69.down, certificate_141.down, certificate_179.down, certificate_209.down, certificate_369.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_599 : PLift (Nat.Prime
    1336785998392669282484269969297498963969) :=
  ⟨prime_of_lucas 19 33
    [(2, 31), (3, 3), (17, 1), (1931, 1), (702323278225683510802979, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_502.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_600 : PLift (Nat.Prime
    1494711356352909073128747135381158797027) :=
  ⟨prime_of_lucas 2 33
    [(2, 1), (3, 1), (6353, 1), (7517, 1), (1130527, 1), (4614256570276687223803673, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_118.down, certificate_510.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_601 : PLift (Nat.Prime
    2080496494320682054799137870745825202353) :=
  ⟨prime_of_lucas 3 33
    [(2, 4), (31, 1), (73, 1), (577, 1), (3209, 1), (817837, 1), (1117169, 1), (33964974329004361, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_106.down, certificate_116.down, certificate_430.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_602 : PLift (Nat.Prime
    2549086233313289172807622569905714509213) :=
  ⟨prime_of_lucas 2 33
    [(2, 2), (3, 1), (6569, 1), (292319, 1), (1571393, 1), (70398298265134308842587, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_63.down, certificate_135.down, certificate_495.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_603 : PLift (Nat.Prime
    17362639942454943828445488993639489426883) :=
  ⟨prime_of_lucas 2 34
    [(2, 1), (3, 1), (37, 1), (8081, 1), (9678268757688172918371248425925951, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_578.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_604 : PLift (Nat.Prime
    25349184174178664791725552878899231929997) :=
  ⟨prime_of_lucas 2 34
    [(2, 2), (3, 1), (17, 1), (19, 1), (23, 1), (269, 1), (100934311, 1), (10472763098655161363523703, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_253.down, certificate_512.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_605 : PLift (Nat.Prime
    43463507586174809858349604137344208304687) :=
  ⟨prime_of_lucas 3 34
    [(2, 1), (3, 1), (2927, 1), (3761, 1), (17448449, 1), (37712961447141653721638627, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_204.down, certificate_516.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_606 : PLift (Nat.Prime
    135456248838296936299959896429598949244929) :=
  ⟨prime_of_lucas 11 35
    [(2, 33), (3, 1), (7, 1), (23, 1), (32648411598301662385693145923, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_541.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_607 : PLift (Nat.Prime
    181593956045730552494789455813139979174011) :=
  ⟨prime_of_lucas 2 35
    [(2, 1), (5, 1), (23, 1), (8327827, 1), (94807317602690746543663298341781, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_188.down, certificate_562.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_608 : PLift (Nat.Prime
    215910324204252869861017665872456589652331) :=
  ⟨prime_of_lucas 2 35
    [(2, 1), (5, 1), (311, 1), (4759, 1), (4973, 1), (2933451123343881815725533561829, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_552.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_609 : PLift (Nat.Prime
    244410919872121345688554323879592206360593) :=
  ⟨prime_of_lucas 3 35
    [(2, 4), (13, 1), (1175052499385198777348818864805731761349, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_598.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_610 : PLift (Nat.Prime
    467683926765229419448945569857547990872369) :=
  ⟨prime_of_lucas 3 35
    [(2, 4), (53, 1), (89, 1), (10337, 1), (599476370561122167593996626104287, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_570.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_611 : PLift (Nat.Prime
    707380050102274106992907154886203128677409) :=
  ⟨prime_of_lucas 3 35
    [(2, 5), (7, 1), (53, 1), (34868257, 1), (1708829297056954372246242666427, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_222.down, certificate_549.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_612 : PLift (Nat.Prime
    996047548526829437033697962341122575243693) :=
  ⟨prime_of_lucas 2 35
    [(2, 2), (11, 1), (19, 1), (73, 1), (4621, 1), (1729109, 1), (2042643580753300183111734451, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_138.down, certificate_532.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_613 : PLift (Nat.Prime
    1758767989262989262949749699393498482999297) :=
  ⟨prime_of_lucas 5 36
    [(2, 37), (3, 1), (26497, 1), (232681, 1), (691862562314219605583, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_47.down, certificate_477.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_614 : PLift (Nat.Prime
    2365433051680779106531426475358095474961383) :=
  ⟨prime_of_lucas 5 36
    [(2, 1), (11, 1), (17, 1), (19, 1), (520393, 1), (10132399, 1), (63130863295927887089972021, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_88.down, certificate_196.down, certificate_521.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_615 : PLift (Nat.Prime
    2445904672616640554097162050349817447184363) :=
  ⟨prime_of_lucas 2 36
    [(2, 1), (42110443, 1), (29041545260122774701006613138097567, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_228.down, certificate_580.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_616 : PLift (Nat.Prime
    8170910116342098083251274711822797295623829) :=
  ⟨prime_of_lucas 2 36
    [(2, 2), (67, 1), (2306023, 1), (86987229079, 1), (151990522360073347588663, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_151.down, certificate_338.down, certificate_497.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_617 : PLift (Nat.Prime
    12562834485926893929492888843454969626492929) :=
  ⟨prime_of_lucas 3 36
    [(2, 35), (7, 1), (23, 1), (97, 1), (2333, 1), (2633, 1), (4153, 1), (6381559, 1), (143808932221, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_178.down, certificate_341.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_618 : PLift (Nat.Prime
    62619765881200717741323343765110047454243487) :=
  ⟨prime_of_lucas 3 37
    [(2, 1), (3, 1), (7, 1), (41, 1), (3449, 1), (27886387, 1), (378087960234567001137780297601, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_219.down, certificate_546.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_619 : PLift (Nat.Prime
    123879788624586939564438848638398949289838289) :=
  ⟨prime_of_lucas 17 37
    [(2, 4), (3, 2), (7, 2), (3083, 1), (87853, 1), (64820408322187417248556750296827, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_560.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_620 : PLift (Nat.Prime
    330660142729698848310841615987505769797340961) :=
  ⟨prime_of_lucas 7 37
    [(2, 5), (3, 3), (5, 1), (947, 1), (80825448475130736514637259960182684549, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_592.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_621 : PLift (Nat.Prime
    1234583969293964583866299496293969992999763969) :=
  ⟨prime_of_lucas 7 38
    [(2, 39), (3, 1), (61, 1), (83, 1), (147850099277984371881309924649, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_544.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_622 : PLift (Nat.Prime
    6100168878165125279715998732817705585435084169) :=
  ⟨prime_of_lucas 23 39
    [(2, 3), (3, 1), (7, 1), (109, 1), (1741, 1), (1979119, 1), (96679723424012761810097628766091, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_145.down, certificate_563.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_623 : PLift (Nat.Prime
    7534995007296382135834029077645669087925235081) :=
  ⟨prime_of_lucas 11 39
    [(2, 3), (3, 1), (5, 1), (13, 1), (1649773, 1), (2927751275282822567584173265377779591, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_136.down, certificate_585.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_624 : PLift (Nat.Prime
    13365859942426682429493899995626999929993428993) :=
  ⟨prime_of_lucas 7 39
    [(2, 42), (3, 4), (17, 1), (227, 1), (810473, 1), (11996063036724138561619, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_105.down, certificate_488.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_625 : PLift (Nat.Prime
    172876386959786439768829994959588968398929788929) :=
  ⟨prime_of_lucas 3 40
    [(2, 39), (181, 1), (1737349812172069703992847682040901, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_573.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_626 : PLift (Nat.Prime
    229002867891102184161246871146392549167288089853) :=
  ⟨prime_of_lucas 5 40
    [(2, 2), (3, 1), (7, 1), (17, 1), (163, 1), (204761615119, 1), (4804813807125266661892204218847, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_344.down, certificate_555.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_627 : PLift (Nat.Prime
    415098952183546709384605267111422104033373319703) :=
  ⟨prime_of_lucas 5 40
    [(2, 1), (229037, 1), (233917, 1), (3873951769408816675821235378040014819, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_45.down, certificate_48.down, certificate_586.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_628 : PLift (Nat.Prime
    1184424755743568318214876034092249380287963453631) :=
  ⟨prime_of_lucas 11 40
    [(2, 1), (5, 1), (11, 1), (503, 1), (2086253441479, 1), (10260764965577927775274957910809, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_373.down, certificate_557.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_629 : PLift (Nat.Prime
    1279585484295996397949398649395944845894397984769) :=
  ⟨prime_of_lucas 21 40
    [(2, 41), (3, 4), (7183803817486143167213776060039289, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_577.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_630 : PLift (Nat.Prime
    2158030054229705039938511839446823542875712879409) :=
  ⟨prime_of_lucas 13 41
    [(2, 4), (3, 2), (7, 1), (19, 1), (67, 1), (334297, 1), (5030788664543675404724657842271602621, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_70.down, certificate_587.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_631 : PLift (Nat.Prime
    3611299975873754165591871249828081706577569828049) :=
  ⟨prime_of_lucas 3 41
    [(2, 4), (37, 1), (6100168878165125279715998732817705585435084169, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_622.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_632 : PLift (Nat.Prime
    13366290523676188083039968365132537046121188188999) :=
  ⟨prime_of_lucas 3 41
    [(2, 1), (3, 1), (11, 2), (457, 1), (78017, 1), (160841, 1), (3210495495099476787290459651430937, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_22.down, certificate_575.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_633 : PLift (Nat.Prime
    15283634492924885959997999997829969439695828942849) :=
  ⟨prime_of_lucas 7 41
    [(2, 41), (3, 2), (17, 1), (89, 1), (179, 1), (23627, 1), (120685132354210852680195109, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_523.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_634 : PLift (Nat.Prime
    23901084393623940364831472931567146557585311698743) :=
  ⟨prime_of_lucas 3 42
    [(2, 1), (3, 1), (25621, 1), (121867, 1), (8543317, 1), (149333635178225086552473270619603, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_11.down, certificate_191.down, certificate_565.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_635 : PLift (Nat.Prime
    43150076043506828085179303843197965103034738571151) :=
  ⟨prime_of_lucas 6 42
    [(2, 1), (3, 2), (5, 2), (10957, 1), (23677, 1), (369615960057785306890263557546788991423, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_595.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_636 : PLift (Nat.Prime
    69291837576441162095965887273802881506028607953101) :=
  ⟨prime_of_lucas 2 42
    [(2, 2), (5, 2), (37, 1), (4471393, 1), (8407433, 1), (498166015529502447164110798799927, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_167.down, certificate_190.down, certificate_568.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_637 : PLift (Nat.Prime
    135624788929798828799674996429548984789824299859969) :=
  ⟨prime_of_lucas 3 42
    [(2, 42), (19, 1), (109, 1), (55252649, 1), (269492109612622662200329523, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_237.down, certificate_527.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_638 : PLift (Nat.Prime
    1003845544532205495322921863125820155418583091347207) :=
  ⟨prime_of_lucas 3 43
    [(2, 1), (3, 1), (7, 1), (23901084393623940364831472931567146557585311698743, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_634.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_639 : PLift (Nat.Prime
    1558387489297998797989294998542999993699787444584449) :=
  ⟨prime_of_lucas 23 43
    [(2, 43), (3, 2), (5788271, 1), (3400903225068192530030837988479, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_174.down, certificate_553.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_640 : PLift (Nat.Prime
    15745679943959497959445468992939998959992924895444993) :=
  ⟨prime_of_lucas 7 44
    [(2, 44), (3, 1), (127, 1), (797, 1), (48768089, 1), (60439738311156482309433319, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_233.down, certificate_519.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_641 : PLift (Nat.Prime
    22826369930154995629744258066201497842103527792624291) :=
  ⟨prime_of_lucas 2 44
    [(2, 1), (5, 1), (7, 1), (11, 1), (31, 2), (257, 1), (269, 1), (37785047207315153, 1), (11809115382542987042386693, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_432.down, certificate_513.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_642 : PLift (Nat.Prime
    27359505027524200496340453100506828876578287885147303) :=
  ⟨prime_of_lucas 3 44
    [(2, 1), (3, 1), (2113, 1), (2158030054229705039938511839446823542875712879409, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_630.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_643 : PLift (Nat.Prime
    146623552812269386957186189474757652853499019665816801) :=
  ⟨prime_of_lucas 3 45
    [(2, 5), (5, 2), (7, 1), (11, 2), (577, 1), (17477, 1), (14911087, 1), (13494720463163, 1), (106638602493665414057, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_201.down, certificate_386.down, certificate_467.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_644 : PLift (Nat.Prime
    157829748938598929298928996858396498596634796834684929) :=
  ⟨prime_of_lucas 11 45
    [(2, 46), (3, 2), (7, 2), (5085931138102578312759844274179848097, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_588.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_645 : PLift (Nat.Prime
    214688397426890129911795622340954612022076247149080493) :=
  ⟨prime_of_lucas 2 45
    [(2, 2), (7, 1), (1667, 1), (1880509, 1), (2445904672616640554097162050349817447184363, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_142.down, certificate_615.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_646 : PLift (Nat.Prime
    219100790416706954547444135559764711322062458347705363) :=
  ⟨prime_of_lucas 2 45
    [(2, 1), (3, 1), (17, 1), (31, 1), (69291837576441162095965887273802881506028607953101, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_636.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_647 : PLift (Nat.Prime
    1354243898393968562999296469287848847844783949346888549) :=
  ⟨prime_of_lucas 6 45
    [(2, 2), (3, 1), (35353, 1), (2135659609, 1), (1494711356352909073128747135381158797027, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_295.down, certificate_600.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_648 : PLift (Nat.Prime
    2769506580256829176139053301846269718833343887491300509) :=
  ⟨prime_of_lucas 10 46
    [(2, 2), (7, 1), (37, 1), (5417, 1), (1365509767, 1), (361400708407812163492267008599160707027, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_290.down, certificate_594.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_649 : PLift (Nat.Prime
    12297478692959485979892866942839949929982629892899995649) :=
  ⟨prime_of_lucas 29 46
    [(2, 47), (3, 4), (7, 1), (67, 1), (2300109019307424320885500617241830869, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_584.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_650 : PLift (Nat.Prime
    133463346895845650066584821317679268651223673834124585837) :=
  ⟨prime_of_lucas 2 47
    [(2, 2), (3, 1), (311, 1), (773, 1), (254764841, 1), (181593956045730552494789455813139979174011, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_270.down, certificate_607.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_651 : PLift (Nat.Prime
    157636788429299638298629999424566968299928244436984659969) :=
  ⟨prime_of_lucas 11 47
    [(2, 48), (3, 2), (137, 1), (454207927441162495200555770069924917691, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_597.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_652 : PLift (Nat.Prime
    1558287968347668363469566846792466945494392964786449789669) :=
  ⟨prime_of_lucas 2 48
    [(2, 2), (29, 1), (491, 1), (27359505027524200496340453100506828876578287885147303, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_642.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_653 : PLift (Nat.Prime
    17792639842829882958897499997654899429447959492989493968897) :=
  ⟨prime_of_lucas 3 49
    [(2, 51), (37, 1), (211, 1), (443, 1), (4157, 1), (549594880921179613763409517559111, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_569.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_654 : PLift (Nat.Prime
    127828366929346826544938899624298489249639389859966959484929) :=
  ⟨prime_of_lucas 11 50
    [(2, 52), (3, 1), (19, 1), (127, 1), (229, 1), (3011, 1), (18253, 1), (59729, 1), (5215826710960557779114429, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_511.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_655 : PLift (Nat.Prime
    134247835636890816841454187957798433517992699813886154400523) :=
  ⟨prime_of_lucas 2 50
    [(2, 1), (101, 1), (173, 1), (551801, 1), (2943179, 1), (2365433051680779106531426475358095474961383, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_91.down, certificate_159.down, certificate_614.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_656 : PLift (Nat.Prime
    282239409297159034766785172961100228880914064345739394146223) :=
  ⟨prime_of_lucas 6 50
    [(2, 1), (3, 2), (13, 1), (19, 1), (61, 1), (3248112281, 1), (426413220507053690831, 1), (751374871145456442045467, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_303.down, certificate_475.down, certificate_503.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_657 : PLift (Nat.Prime
    1379545499782969595999369944297989992699395486388989298999297) :=
  ⟨prime_of_lucas 3 50
    [(2, 53), (3536801, 1), (43304759792170148690067379716688435813, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_163.down, certificate_591.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_658 : PLift (Nat.Prime
    4422685815397052966165602511872932152919462800074989898762223) :=
  ⟨prime_of_lucas 5 51
    [(2, 1), (131, 1), (823, 1), (327546921781, 1), (62619765881200717741323343765110047454243487, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_348.down, certificate_618.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_659 : PLift (Nat.Prime
    13242959692859497959995699963824496634992659442994863488892929) :=
  ⟨prime_of_lucas 7 51
    [(2, 54), (3, 1), (1487, 1), (85286629, 1), (124631989, 1), (15503244386075144283822487, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_246.down, certificate_257.down, certificate_514.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_660 : PLift (Nat.Prime
    125438598476368959789929846658396848566876398429869938894858589) :=
  ⟨prime_of_lucas 2 52
    [(2, 2), (17, 2), (1627, 1), (18468101, 1), (3611299975873754165591871249828081706577569828049, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_207.down, certificate_631.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_661 : PLift (Nat.Prime
    1729585449242464587964799849543649482469392994599949396468563969) :=
  ⟨prime_of_lucas 3 53
    [(2, 58), (17, 1), (499, 1), (707380050102274106992907154886203128677409, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_611.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_662 : PLift (Nat.Prime
    15582436883858983839992869987939644429992939982999962998892658689) :=
  ⟨prime_of_lucas 3 54
    [(2, 56), (59, 1), (1069, 1), (392519, 1), (8735046448762260314665106810935858117, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_76.down, certificate_589.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_663 : PLift (Nat.Prime
    177659264656798939266434999928794499289939298954988928996829298689) :=
  ⟨prime_of_lucas 3 55
    [(2, 57), (61, 1), (1429, 1), (37567, 1), (376451930581173106634925231975654320123, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_596.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_664 : PLift (Nat.Prime
    976140295161424957755621424059979866721484087913426343091288690197) :=
  ⟨prime_of_lucas 11 55
    [(2, 2), (3, 1), (7, 1), (673, 1), (719, 1), (941, 1), (2731, 1), (7625291, 1), (189481463174583247, 1), (6467769363475900185742845661, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_183.down, certificate_441.down, certificate_535.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_665 : PLift (Nat.Prime
    1256795999795689242994249894385699687869763866296898599986392989697) :=
  ⟨prime_of_lucas 15 55
    [(2, 62), (3, 3), (19, 2), (1789, 1), (214369409, 1), (72905608867367603535469130398717, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_268.down, certificate_561.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_666 : PLift (Nat.Prime
    17597956493978967839942664485859696974485836992969492994865839996929) :=
  ⟨prime_of_lucas 3 56
    [(2, 59), (11699, 1), (60037, 1), (43463507586174809858349604137344208304687, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_605.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_667 : PLift (Nat.Prime
    153428366878299829798638489876768499296626299429696924969828286988289) :=
  ⟨prime_of_lucas 14 57
    [(2, 60), (3, 1), (13, 1), (313, 1), (13099, 1), (19425647262193, 1), (42843341677018137916201270187, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_390.down, certificate_542.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_668 : PLift (Nat.Prime
    1358765869395649242949294699282699962849742996289699368999282894962689) :=
  ⟨prime_of_lucas 3 58
    [(2, 64), (331, 1), (673, 1), (330660142729698848310841615987505769797340961, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_620.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_669 : PLift (Nat.Prime
    5068078662809525850947750430333403365639676308015017357302386646242761) :=
  ⟨prime_of_lucas 3 58
    [(2, 3), (5, 1), (19, 1), (49673237, 1), (134247835636890816841454187957798433517992699813886154400523, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_234.down, certificate_655.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_670 : PLift (Nat.Prime
    17385974942926495958993896982959999959895878993986492949892979849428993) :=
  ⟨prime_of_lucas 5 59
    [(2, 62), (3, 4), (7, 1), (11, 1), (13, 1), (46681, 1), (996047548526829437033697962341122575243693, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_612.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_671 : PLift (Nat.Prime
    135658399929399659289929866679786994299424289979969939669934396489596929) :=
  ⟨prime_of_lucas 11 60
    [(2, 63), (3, 4), (70687, 1), (1198849, 1), (17629369, 1), (121543332810515000952545390364713, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_123.down, certificate_205.down, certificate_564.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_672 : PLift (Nat.Prime
    1328763889283998282849799648593989983948267969798986299499267894642999297) :=
  ⟨prime_of_lucas 5 60
    [(2, 64), (3, 1), (5303, 1), (893038584923321, 1), (5070082068575538536384076530037179, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_413.down, certificate_576.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_673 : PLift (Nat.Prime
    12582826697939967429997989847436984458942429895994992864892429989658492929) :=
  ⟨prime_of_lucas 6 61
    [(2, 70), (13, 1), (19, 1), (43150076043506828085179303843197965103034738571151, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_635.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_674 : PLift (Nat.Prime
    137679599629296934286938689678744649799929244929699924988938299699298828289) :=
  ⟨prime_of_lucas 3 62
    [(2, 66), (7, 1), (11, 1), (137, 1), (491, 1), (5801, 1), (101611, 1), (77094739, 1), (7927363316879173052704850828647, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_3.down, certificate_245.down, certificate_556.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_675 : PLift (Nat.Prime
    377284007292402167601748623871768654871976460056943814574686607319017723553) :=
  ⟨prime_of_lucas 5 62
    [(2, 5), (3, 4), (17, 1), (4243, 1), (6343, 1), (316920139751, 1), (1003845544532205495322921863125820155418583091347207, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_347.down, certificate_638.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_676 : PLift (Nat.Prime
    1559393986343694267684364448583949685648563449246868548986795696945698395689) :=
  ⟨prime_of_lucas 3 63
    [(2, 3), (1979, 1), (19267, 1), (1155899, 1), (4422685815397052966165602511872932152919462800074989898762223, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_120.down, certificate_658.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_677 : PLift (Nat.Prime
    13763636692979962479865999967928696674947929693848897989885934999976665939969) :=
  ⟨prime_of_lucas 3 64
    [(2, 73), (13, 1), (479, 1), (617, 1), (32797, 1), (8218027, 1), (1407271211948518939991883735850331699, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_187.down, certificate_582.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_678 : PLift (Nat.Prime
    16689553832110301485388312030041539712338413227653608821407024812893158022897) :=
  ⟨prime_of_lucas 5 64
    [(2, 4), (3, 1), (13, 1), (83, 1), (1141732569581, 1), (282239409297159034766785172961100228880914064345739394146223, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_367.down, certificate_656.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_679 : PLift (Nat.Prime
    127476569478544636396859994856599846386636788479994956668958269999266676366669) :=
  ⟨prime_of_lucas 2 65
    [(2, 2), (19, 1), (607, 1), (68515043, 1), (87731561, 1), (982955480494877, 1), (467683926765229419448945569857547990872369, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_242.down, certificate_248.down, certificate_415.down, certificate_610.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_680 : PLift (Nat.Prime
    1524362986265949292869298889795849693969293996569844346949783949682999392468993) :=
  ⟨prime_of_lucas 5 65
    [(2, 72), (3, 1), (11, 1), (4231, 1), (2299397, 1), (2195508533, 1), (26384839937, 1), (52953991301, 1), (327770216897177, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_150.down, certificate_296.down, certificate_327.down, certificate_334.down, certificate_403.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_681 : PLift (Nat.Prime
    15262828997824992628993466995928996439943434992996967489885859669678897839996929) :=
  ⟨prime_of_lucas 3 66
    [(2, 71), (7, 1), (11, 1), (131, 1), (971, 1), (43867, 1), (5902033, 1), (2549086233313289172807622569905714509213, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_177.down, certificate_602.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_682 : PLift (Nat.Prime
    172636744839348958564856699638749686784428546426848929648634264664566826588846569) :=
  ⟨prime_of_lucas 22 67
    [(2, 3), (3, 1), (431, 1), (16689553832110301485388312030041539712338413227653608821407024812893158022897, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_678.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_683 : PLift (Nat.Prime
    1274297868597989297649368896265849942499282699386648799489392899993989742998847489) :=
  ⟨prime_of_lucas 7 68
    [(2, 75), (3, 3), (47, 1), (5507, 1), (7573, 1), (306344183, 1), (2080496494320682054799137870745825202353, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_272.down, certificate_601.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_684 : PLift (Nat.Prime
    17565438885976493478945966463824664429685438842469943899442978646879847656468636997) :=
  ⟨prime_of_lucas 2 69
    [(2, 2), (13003, 1), (345973799239, 1), (976140295161424957755621424059979866721484087913426343091288690197, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_351.down, certificate_664.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_685 : PLift (Nat.Prime
    137438299626298934289829996429798999344928244426996429699929794989249629296869244929) :=
  ⟨prime_of_lucas 3 70
    [(2, 76), (202031, 1), (355178037085139, 1), (25349184174178664791725552878899231929997, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_41.down, certificate_405.down, certificate_604.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_686 : PLift (Nat.Prime
    1336793888282889792964299499742968997499392699244649799998297994642986363994995949569) :=
  ⟨prime_of_lucas 7 70
    [(2, 76), (3, 1), (2129419, 1), (2769506580256829176139053301846269718833343887491300509, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_147.down, certificate_648.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_687 : PLift (Nat.Prime
    17585626993928962639993994982976998929662829485994665669497429999629692936646859685889) :=
  ⟨prime_of_lucas 6 71
    [(2, 77), (19, 1), (263, 1), (1742320093, 1), (13366290523676188083039968365132537046121188188999, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_294.down, certificate_632.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_688 : PLift (Nat.Prime
    175428766939299454299658894979396699549878249474969439499928589984269658399469299826689) :=
  ⟨prime_of_lucas 3 72
    [(2, 80), (443, 1), (1340222256806324737, 1), (244410919872121345688554323879592206360593, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_446.down, certificate_609.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_689 : PLift (Nat.Prime
    1379282848292894593949396984297999897889382664298948544896265998892999792884962964799489) :=
  ⟨prime_of_lucas 7 73
    [(2, 79), (3, 2), (79, 1), (2709608846011, 1), (1184424755743568318214876034092249380287963453631, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_376.down, certificate_628.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_690 : PLift (Nat.Prime
    13582974997929842959997969447929989978992929982699895999992924888974692628699926962896897) :=
  ⟨prime_of_lucas 5 74
    [(2, 82), (3, 2), (7, 1), (17291, 1), (342209158013, 1), (7534995007296382135834029077645669087925235081, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_350.down, certificate_623.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_691 : PLift (Nat.Prime
    127439789929264629368928999929594449294929268939694956984626799496749829398469396479868929) :=
  ⟨prime_of_lucas 7 75
    [(2, 81), (3, 1), (508171, 1), (1514633, 1), (22826369930154995629744258066201497842103527792624291, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_86.down, certificate_132.down, certificate_641.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_692 : PLift (Nat.Prime
    1378395689295686782964394499347994695846262894294898296969582699992489293949497999294988289) :=
  ⟨prime_of_lucas 7 75
    [(2, 82), (3, 2), (37, 1), (3737912295498803, 1), (229002867891102184161246871146392549167288089853, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_425.down, certificate_626.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_693 : PLift (Nat.Prime
    17762858882629442924992499997458889956993879893498662994992928989929982929966629462996942849) :=
  ⟨prime_of_lucas 11 76
    [(2, 83), (3, 1), (17, 1), (148429, 1), (1130123, 1), (214688397426890129911795622340954612022076247149080493, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_19.down, certificate_117.down, certificate_645.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_694 : PLift (Nat.Prime
    127678596839394639766929999936589988798479784839999929896928299996584936248694288924664659969) :=
  ⟨prime_of_lucas 31 77
    [(2, 85), (3, 2), (7, 1), (17, 1), (23, 1), (913792153, 1), (146623552812269386957186189474757652853499019665816801, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_282.down, certificate_643.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_695 : PLift (Nat.Prime
    1776263888743689292998289988287989885699293948299898299468593944482999362894942499299496296449) :=
  ⟨prime_of_lucas 3 78
    [(2, 85), (17, 1), (71, 1), (91642926227082259, 1), (415098952183546709384605267111422104033373319703, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_437.down, certificate_627.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_696 : PLift (Nat.Prime
    15542859895824865929895649963924999636895479642998682999942876466976845439984479892684842886849) :=
  ⟨prime_of_lucas 7 79
    [(2, 6), (3, 2), (5693, 1), (1506229, 1), (8340803, 1), (377284007292402167601748623871768654871976460056943814574686607319017723553, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, certificate_131.down, certificate_189.down, certificate_675.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_697 : PLift (Nat.Prime
    155828369929296978399426999828749898794959269429994959966656768449294676549998249926694658899969) :=
  ⟨prime_of_lucas 22 80
    [(2, 87), (3, 1), (7, 1), (61, 1), (349, 1), (433, 1), (24093563738672476513, 1), (215910324204252869861017665872456589652331, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, certificate_459.down, certificate_608.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_698 : PLift (Nat.Prime
    1556745686392849592968244968783646483948762949794489298668282444865694767944682484394989364449963) :=
  ⟨prime_of_lucas 2 80
    [(2, 1), (3, 5), (11, 1), (47, 1), (110581, 1), (12481335569, 1), (33634678006608175307, 1), (133463346895845650066584821317679268651223673834124585837, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_8.down, certificate_314.down, certificate_463.down, certificate_650.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_699 : PLift (Nat.Prime
    12547954997879643926993469493424649826992424965498893944693979466479482438994836662694997999484929) :=
  ⟨prime_of_lucas 3 81
    [(2, 91), (5068078662809525850947750430333403365639676308015017357302386646242761, 1)]
    (by decide) (by decide) ⟨by norm_num, certificate_669.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_700 : PLift (Nat.Prime
    152878764958589829798829868628264648249959399956946439984429299498299929288698266956448926969888769) :=
  ⟨prime_of_lucas 23 82
    [(2, 96), (3, 2), (443, 1), (691, 1), (3196681403, 1), (219100790416706954547444135559764711322062458347705363, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, by norm_num, by norm_num, certificate_302.down, certificate_646.down, trivial⟩ (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def certificate_701 : PLift (Nat.Prime
    1759392889783669567668244898792866695688297996288484796696247866645998565498683848746488294969945449) :=
  ⟨prime_of_lucas 13 83
    [(2, 3), (3, 3), (13986670237, 1), (6266945448277, 1), (719008011621013, 1), (15817384384664111, 1), (8170910116342098083251274711822797295623829, 1)]
    (by decide) (by decide) ⟨by norm_num, by norm_num, certificate_317.down, certificate_381.down, certificate_411.down, certificate_428.down, certificate_616.down, trivial⟩ (by decide +kernel)⟩

/- A witness for each length, with the digits checked separately. -/

set_option maxRecDepth 4096 in
private def witness_2 : PLift (∃ p, OMA.S_oeis_a089763.Good 2 p) :=
  ⟨⟨13,
    good_of_checked_digits (by norm_num) (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_3 : PLift (∃ p, OMA.S_oeis_a089763.Good 3 p) :=
  ⟨⟨157,
    good_of_checked_digits (by norm_num) (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_4 : PLift (∃ p, OMA.S_oeis_a089763.Good 4 p) :=
  ⟨⟨1279,
    good_of_checked_digits (by norm_num) (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_5 : PLift (∃ p, OMA.S_oeis_a089763.Good 5 p) :=
  ⟨⟨17783,
    good_of_checked_digits (by norm_num) (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_6 : PLift (∃ p, OMA.S_oeis_a089763.Good 6 p) :=
  ⟨⟨173629,
    good_of_checked_digits certificate_31.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_7 : PLift (∃ p, OMA.S_oeis_a089763.Good 7 p) :=
  ⟨⟨1338343,
    good_of_checked_digits certificate_126.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_8 : PLift (∃ p, OMA.S_oeis_a089763.Good 8 p) :=
  ⟨⟨17385839,
    good_of_checked_digits certificate_203.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_9 : PLift (∃ p, OMA.S_oeis_a089763.Good 9 p) :=
  ⟨⟨177958799,
    good_of_checked_digits certificate_264.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_10 : PLift (∃ p, OMA.S_oeis_a089763.Good 10 p) :=
  ⟨⟨1329582889,
    good_of_checked_digits certificate_288.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_11 : PLift (∃ p, OMA.S_oeis_a089763.Good 11 p) :=
  ⟨⟨17363838683,
    good_of_checked_digits certificate_321.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_12 : PLift (∃ p, OMA.S_oeis_a089763.Good 12 p) :=
  ⟨⟨173924366929,
    good_of_checked_digits certificate_342.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_13 : PLift (∃ p, OMA.S_oeis_a089763.Good 13 p) :=
  ⟨⟨1759782949297,
    good_of_checked_digits certificate_372.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_14 : PLift (∃ p, OMA.S_oeis_a089763.Good 14 p) :=
  ⟨⟨15742834692929,
    good_of_checked_digits certificate_387.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_15 : PLift (∃ p, OMA.S_oeis_a089763.Good 15 p) :=
  ⟨⟨123629286874369,
    good_of_checked_digits certificate_396.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_16 : PLift (∃ p, OMA.S_oeis_a089763.Good 16 p) :=
  ⟨⟨1579745684365669,
    good_of_checked_digits certificate_417.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_17 : PLift (∃ p, OMA.S_oeis_a089763.Good 17 p) :=
  ⟨⟨12587456995674943,
    good_of_checked_digits certificate_427.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_18 : PLift (∃ p, OMA.S_oeis_a089763.Good 18 p) :=
  ⟨⟨157628266924284929,
    good_of_checked_digits certificate_440.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_19 : PLift (∃ p, OMA.S_oeis_a089763.Good 19 p) :=
  ⟨⟨1326242964247469363,
    good_of_checked_digits certificate_445.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_20 : PLift (∃ p, OMA.S_oeis_a089763.Good 20 p) :=
  ⟨⟨13265929662829692929,
    good_of_checked_digits certificate_456.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_21 : PLift (∃ p, OMA.S_oeis_a089763.Good 21 p) :=
  ⟨⟨122834249826564638599,
    good_of_checked_digits certificate_468.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_22 : PLift (∃ p, OMA.S_oeis_a089763.Good 22 p) :=
  ⟨⟨1334762699292844392449,
    good_of_checked_digits certificate_481.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_23 : PLift (∃ p, OMA.S_oeis_a089763.Good 23 p) :=
  ⟨⟨13293634692624883828883,
    good_of_checked_digits certificate_489.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_24 : PLift (∃ p, OMA.S_oeis_a089763.Good 24 p) :=
  ⟨⟨172824346929789628284929,
    good_of_checked_digits certificate_498.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_25 : PLift (∃ p, OMA.S_oeis_a089763.Good 25 p) :=
  ⟨⟨1234365948295696243949569,
    good_of_checked_digits certificate_504.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_26 : PLift (∃ p, OMA.S_oeis_a089763.Good 26 p) :=
  ⟨⟨17385939997479987954843649,
    good_of_checked_digits certificate_515.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_27 : PLift (∃ p, OMA.S_oeis_a089763.Good 27 p) :=
  ⟨⟨132426246929249654584639489,
    good_of_checked_digits certificate_526.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_28 : PLift (∃ p, OMA.S_oeis_a089763.Good 28 p) :=
  ⟨⟨1274385996562884567898298849,
    good_of_checked_digits certificate_531.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_29 : PLift (∃ p, OMA.S_oeis_a089763.Good 29 p) :=
  ⟨⟨12793656943828443978442946993,
    good_of_checked_digits certificate_537.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_30 : PLift (∃ p, OMA.S_oeis_a089763.Good 30 p) :=
  ⟨⟨175458248458368856766458999439,
    good_of_checked_digits certificate_545.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_31 : PLift (∃ p, OMA.S_oeis_a089763.Good 31 p) :=
  ⟨⟨1726747684582968365899394646383,
    good_of_checked_digits certificate_550.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_32 : PLift (∃ p, OMA.S_oeis_a089763.Good 32 p) :=
  ⟨⟨17367624642976495429442944892929,
    good_of_checked_digits certificate_558.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_33 : PLift (∃ p, OMA.S_oeis_a089763.Good 33 p) :=
  ⟨⟨172428369926796924769929944629249,
    good_of_checked_digits certificate_566.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_34 : PLift (∃ p, OMA.S_oeis_a089763.Good 34 p) :=
  ⟨⟨1524345864293499265989799699283969,
    good_of_checked_digits certificate_572.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_35 : PLift (∃ p, OMA.S_oeis_a089763.Good 35 p) :=
  ⟨⟨13783424492929992938965989995839489,
    good_of_checked_digits certificate_579.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_36 : PLift (∃ p, OMA.S_oeis_a089763.Good 36 p) :=
  ⟨⟨152659289639288929594626669929299969,
    good_of_checked_digits certificate_581.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_37 : PLift (∃ p, OMA.S_oeis_a089763.Good 37 p) :=
  ⟨⟨1524583466742664797844769694297899483,
    good_of_checked_digits certificate_583.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_38 : PLift (∃ p, OMA.S_oeis_a089763.Good 38 p) :=
  ⟨⟨17243979985928995929663669942959996929,
    good_of_checked_digits certificate_590.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_39 : PLift (∃ p, OMA.S_oeis_a089763.Good 39 p) :=
  ⟨⟨132878584479298928784926868429799948289,
    good_of_checked_digits certificate_593.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_40 : PLift (∃ p, OMA.S_oeis_a089763.Good 40 p) :=
  ⟨⟨1336785998392669282484269969297498963969,
    good_of_checked_digits certificate_599.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_41 : PLift (∃ p, OMA.S_oeis_a089763.Good 41 p) :=
  ⟨⟨17362639942454943828445488993639489426883,
    good_of_checked_digits certificate_603.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_42 : PLift (∃ p, OMA.S_oeis_a089763.Good 42 p) :=
  ⟨⟨135456248838296936299959896429598949244929,
    good_of_checked_digits certificate_606.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_43 : PLift (∃ p, OMA.S_oeis_a089763.Good 43 p) :=
  ⟨⟨1758767989262989262949749699393498482999297,
    good_of_checked_digits certificate_613.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_44 : PLift (∃ p, OMA.S_oeis_a089763.Good 44 p) :=
  ⟨⟨12562834485926893929492888843454969626492929,
    good_of_checked_digits certificate_617.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_45 : PLift (∃ p, OMA.S_oeis_a089763.Good 45 p) :=
  ⟨⟨123879788624586939564438848638398949289838289,
    good_of_checked_digits certificate_619.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_46 : PLift (∃ p, OMA.S_oeis_a089763.Good 46 p) :=
  ⟨⟨1234583969293964583866299496293969992999763969,
    good_of_checked_digits certificate_621.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_47 : PLift (∃ p, OMA.S_oeis_a089763.Good 47 p) :=
  ⟨⟨13365859942426682429493899995626999929993428993,
    good_of_checked_digits certificate_624.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_48 : PLift (∃ p, OMA.S_oeis_a089763.Good 48 p) :=
  ⟨⟨172876386959786439768829994959588968398929788929,
    good_of_checked_digits certificate_625.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_49 : PLift (∃ p, OMA.S_oeis_a089763.Good 49 p) :=
  ⟨⟨1279585484295996397949398649395944845894397984769,
    good_of_checked_digits certificate_629.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_50 : PLift (∃ p, OMA.S_oeis_a089763.Good 50 p) :=
  ⟨⟨15283634492924885959997999997829969439695828942849,
    good_of_checked_digits certificate_633.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_51 : PLift (∃ p, OMA.S_oeis_a089763.Good 51 p) :=
  ⟨⟨135624788929798828799674996429548984789824299859969,
    good_of_checked_digits certificate_637.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_52 : PLift (∃ p, OMA.S_oeis_a089763.Good 52 p) :=
  ⟨⟨1558387489297998797989294998542999993699787444584449,
    good_of_checked_digits certificate_639.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_53 : PLift (∃ p, OMA.S_oeis_a089763.Good 53 p) :=
  ⟨⟨15745679943959497959445468992939998959992924895444993,
    good_of_checked_digits certificate_640.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_54 : PLift (∃ p, OMA.S_oeis_a089763.Good 54 p) :=
  ⟨⟨157829748938598929298928996858396498596634796834684929,
    good_of_checked_digits certificate_644.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_55 : PLift (∃ p, OMA.S_oeis_a089763.Good 55 p) :=
  ⟨⟨1354243898393968562999296469287848847844783949346888549,
    good_of_checked_digits certificate_647.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_56 : PLift (∃ p, OMA.S_oeis_a089763.Good 56 p) :=
  ⟨⟨12297478692959485979892866942839949929982629892899995649,
    good_of_checked_digits certificate_649.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_57 : PLift (∃ p, OMA.S_oeis_a089763.Good 57 p) :=
  ⟨⟨157636788429299638298629999424566968299928244436984659969,
    good_of_checked_digits certificate_651.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_58 : PLift (∃ p, OMA.S_oeis_a089763.Good 58 p) :=
  ⟨⟨1558287968347668363469566846792466945494392964786449789669,
    good_of_checked_digits certificate_652.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_59 : PLift (∃ p, OMA.S_oeis_a089763.Good 59 p) :=
  ⟨⟨17792639842829882958897499997654899429447959492989493968897,
    good_of_checked_digits certificate_653.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_60 : PLift (∃ p, OMA.S_oeis_a089763.Good 60 p) :=
  ⟨⟨127828366929346826544938899624298489249639389859966959484929,
    good_of_checked_digits certificate_654.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_61 : PLift (∃ p, OMA.S_oeis_a089763.Good 61 p) :=
  ⟨⟨1379545499782969595999369944297989992699395486388989298999297,
    good_of_checked_digits certificate_657.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_62 : PLift (∃ p, OMA.S_oeis_a089763.Good 62 p) :=
  ⟨⟨13242959692859497959995699963824496634992659442994863488892929,
    good_of_checked_digits certificate_659.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_63 : PLift (∃ p, OMA.S_oeis_a089763.Good 63 p) :=
  ⟨⟨125438598476368959789929846658396848566876398429869938894858589,
    good_of_checked_digits certificate_660.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_64 : PLift (∃ p, OMA.S_oeis_a089763.Good 64 p) :=
  ⟨⟨1729585449242464587964799849543649482469392994599949396468563969,
    good_of_checked_digits certificate_661.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_65 : PLift (∃ p, OMA.S_oeis_a089763.Good 65 p) :=
  ⟨⟨15582436883858983839992869987939644429992939982999962998892658689,
    good_of_checked_digits certificate_662.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_66 : PLift (∃ p, OMA.S_oeis_a089763.Good 66 p) :=
  ⟨⟨177659264656798939266434999928794499289939298954988928996829298689,
    good_of_checked_digits certificate_663.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_67 : PLift (∃ p, OMA.S_oeis_a089763.Good 67 p) :=
  ⟨⟨1256795999795689242994249894385699687869763866296898599986392989697,
    good_of_checked_digits certificate_665.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_68 : PLift (∃ p, OMA.S_oeis_a089763.Good 68 p) :=
  ⟨⟨17597956493978967839942664485859696974485836992969492994865839996929,
    good_of_checked_digits certificate_666.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_69 : PLift (∃ p, OMA.S_oeis_a089763.Good 69 p) :=
  ⟨⟨153428366878299829798638489876768499296626299429696924969828286988289,
    good_of_checked_digits certificate_667.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_70 : PLift (∃ p, OMA.S_oeis_a089763.Good 70 p) :=
  ⟨⟨1358765869395649242949294699282699962849742996289699368999282894962689,
    good_of_checked_digits certificate_668.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_71 : PLift (∃ p, OMA.S_oeis_a089763.Good 71 p) :=
  ⟨⟨17385974942926495958993896982959999959895878993986492949892979849428993,
    good_of_checked_digits certificate_670.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_72 : PLift (∃ p, OMA.S_oeis_a089763.Good 72 p) :=
  ⟨⟨135658399929399659289929866679786994299424289979969939669934396489596929,
    good_of_checked_digits certificate_671.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_73 : PLift (∃ p, OMA.S_oeis_a089763.Good 73 p) :=
  ⟨⟨1328763889283998282849799648593989983948267969798986299499267894642999297,
    good_of_checked_digits certificate_672.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_74 : PLift (∃ p, OMA.S_oeis_a089763.Good 74 p) :=
  ⟨⟨12582826697939967429997989847436984458942429895994992864892429989658492929,
    good_of_checked_digits certificate_673.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_75 : PLift (∃ p, OMA.S_oeis_a089763.Good 75 p) :=
  ⟨⟨137679599629296934286938689678744649799929244929699924988938299699298828289,
    good_of_checked_digits certificate_674.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_76 : PLift (∃ p, OMA.S_oeis_a089763.Good 76 p) :=
  ⟨⟨1559393986343694267684364448583949685648563449246868548986795696945698395689,
    good_of_checked_digits certificate_676.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_77 : PLift (∃ p, OMA.S_oeis_a089763.Good 77 p) :=
  ⟨⟨13763636692979962479865999967928696674947929693848897989885934999976665939969,
    good_of_checked_digits certificate_677.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_78 : PLift (∃ p, OMA.S_oeis_a089763.Good 78 p) :=
  ⟨⟨127476569478544636396859994856599846386636788479994956668958269999266676366669,
    good_of_checked_digits certificate_679.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_79 : PLift (∃ p, OMA.S_oeis_a089763.Good 79 p) :=
  ⟨⟨1524362986265949292869298889795849693969293996569844346949783949682999392468993,
    good_of_checked_digits certificate_680.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_80 : PLift (∃ p, OMA.S_oeis_a089763.Good 80 p) :=
  ⟨⟨15262828997824992628993466995928996439943434992996967489885859669678897839996929,
    good_of_checked_digits certificate_681.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_81 : PLift (∃ p, OMA.S_oeis_a089763.Good 81 p) :=
  ⟨⟨172636744839348958564856699638749686784428546426848929648634264664566826588846569,
    good_of_checked_digits certificate_682.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_82 : PLift (∃ p, OMA.S_oeis_a089763.Good 82 p) :=
  ⟨⟨1274297868597989297649368896265849942499282699386648799489392899993989742998847489,
    good_of_checked_digits certificate_683.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_83 : PLift (∃ p, OMA.S_oeis_a089763.Good 83 p) :=
  ⟨⟨17565438885976493478945966463824664429685438842469943899442978646879847656468636997,
    good_of_checked_digits certificate_684.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_84 : PLift (∃ p, OMA.S_oeis_a089763.Good 84 p) :=
  ⟨⟨137438299626298934289829996429798999344928244426996429699929794989249629296869244929,
    good_of_checked_digits certificate_685.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_85 : PLift (∃ p, OMA.S_oeis_a089763.Good 85 p) :=
  ⟨⟨1336793888282889792964299499742968997499392699244649799998297994642986363994995949569,
    good_of_checked_digits certificate_686.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_86 : PLift (∃ p, OMA.S_oeis_a089763.Good 86 p) :=
  ⟨⟨17585626993928962639993994982976998929662829485994665669497429999629692936646859685889,
    good_of_checked_digits certificate_687.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_87 : PLift (∃ p, OMA.S_oeis_a089763.Good 87 p) :=
  ⟨⟨175428766939299454299658894979396699549878249474969439499928589984269658399469299826689,
    good_of_checked_digits certificate_688.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_88 : PLift (∃ p, OMA.S_oeis_a089763.Good 88 p) :=
  ⟨⟨1379282848292894593949396984297999897889382664298948544896265998892999792884962964799489,
    good_of_checked_digits certificate_689.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_89 : PLift (∃ p, OMA.S_oeis_a089763.Good 89 p) :=
  ⟨⟨13582974997929842959997969447929989978992929982699895999992924888974692628699926962896897,
    good_of_checked_digits certificate_690.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_90 : PLift (∃ p, OMA.S_oeis_a089763.Good 90 p) :=
  ⟨⟨127439789929264629368928999929594449294929268939694956984626799496749829398469396479868929,
    good_of_checked_digits certificate_691.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_91 : PLift (∃ p, OMA.S_oeis_a089763.Good 91 p) :=
  ⟨⟨1378395689295686782964394499347994695846262894294898296969582699992489293949497999294988289,
    good_of_checked_digits certificate_692.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_92 : PLift (∃ p, OMA.S_oeis_a089763.Good 92 p) :=
  ⟨⟨17762858882629442924992499997458889956993879893498662994992928989929982929966629462996942849,
    good_of_checked_digits certificate_693.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_93 : PLift (∃ p, OMA.S_oeis_a089763.Good 93 p) :=
  ⟨⟨127678596839394639766929999936589988798479784839999929896928299996584936248694288924664659969,
    good_of_checked_digits certificate_694.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_94 : PLift (∃ p, OMA.S_oeis_a089763.Good 94 p) :=
  ⟨⟨1776263888743689292998289988287989885699293948299898299468593944482999362894942499299496296449,
    good_of_checked_digits certificate_695.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_95 : PLift (∃ p, OMA.S_oeis_a089763.Good 95 p) :=
  ⟨⟨15542859895824865929895649963924999636895479642998682999942876466976845439984479892684842886849,
    good_of_checked_digits certificate_696.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_96 : PLift (∃ p, OMA.S_oeis_a089763.Good 96 p) :=
  ⟨⟨155828369929296978399426999828749898794959269429994959966656768449294676549998249926694658899969,
    good_of_checked_digits certificate_697.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_97 : PLift (∃ p, OMA.S_oeis_a089763.Good 97 p) :=
  ⟨⟨1556745686392849592968244968783646483948762949794489298668282444865694767944682484394989364449963,
    good_of_checked_digits certificate_698.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_98 : PLift (∃ p, OMA.S_oeis_a089763.Good 98 p) :=
  ⟨⟨12547954997879643926993469493424649826992424965498893944693979466479482438994836662694997999484929,
    good_of_checked_digits certificate_699.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_99 : PLift (∃ p, OMA.S_oeis_a089763.Good 99 p) :=
  ⟨⟨152878764958589829798829868628264648249959399956946439984429299498299929288698266956448926969888769,
    good_of_checked_digits certificate_700.down (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
private def witness_100 : PLift (∃ p, OMA.S_oeis_a089763.Good 100 p) :=
  ⟨⟨1759392889783669567668244898792866695688297996288484796696247866645998565498683848746488294969945449,
    good_of_checked_digits certificate_701.down (by decide +kernel)⟩⟩

end OMA.A089763

theorem OMA.solution : OMA.R_oeis_a089763_R1.H1 := by
  intro n hmin hmax
  interval_cases n
  · exact OMA.A089763.witness_2.down
  · exact OMA.A089763.witness_3.down
  · exact OMA.A089763.witness_4.down
  · exact OMA.A089763.witness_5.down
  · exact OMA.A089763.witness_6.down
  · exact OMA.A089763.witness_7.down
  · exact OMA.A089763.witness_8.down
  · exact OMA.A089763.witness_9.down
  · exact OMA.A089763.witness_10.down
  · exact OMA.A089763.witness_11.down
  · exact OMA.A089763.witness_12.down
  · exact OMA.A089763.witness_13.down
  · exact OMA.A089763.witness_14.down
  · exact OMA.A089763.witness_15.down
  · exact OMA.A089763.witness_16.down
  · exact OMA.A089763.witness_17.down
  · exact OMA.A089763.witness_18.down
  · exact OMA.A089763.witness_19.down
  · exact OMA.A089763.witness_20.down
  · exact OMA.A089763.witness_21.down
  · exact OMA.A089763.witness_22.down
  · exact OMA.A089763.witness_23.down
  · exact OMA.A089763.witness_24.down
  · exact OMA.A089763.witness_25.down
  · exact OMA.A089763.witness_26.down
  · exact OMA.A089763.witness_27.down
  · exact OMA.A089763.witness_28.down
  · exact OMA.A089763.witness_29.down
  · exact OMA.A089763.witness_30.down
  · exact OMA.A089763.witness_31.down
  · exact OMA.A089763.witness_32.down
  · exact OMA.A089763.witness_33.down
  · exact OMA.A089763.witness_34.down
  · exact OMA.A089763.witness_35.down
  · exact OMA.A089763.witness_36.down
  · exact OMA.A089763.witness_37.down
  · exact OMA.A089763.witness_38.down
  · exact OMA.A089763.witness_39.down
  · exact OMA.A089763.witness_40.down
  · exact OMA.A089763.witness_41.down
  · exact OMA.A089763.witness_42.down
  · exact OMA.A089763.witness_43.down
  · exact OMA.A089763.witness_44.down
  · exact OMA.A089763.witness_45.down
  · exact OMA.A089763.witness_46.down
  · exact OMA.A089763.witness_47.down
  · exact OMA.A089763.witness_48.down
  · exact OMA.A089763.witness_49.down
  · exact OMA.A089763.witness_50.down
  · exact OMA.A089763.witness_51.down
  · exact OMA.A089763.witness_52.down
  · exact OMA.A089763.witness_53.down
  · exact OMA.A089763.witness_54.down
  · exact OMA.A089763.witness_55.down
  · exact OMA.A089763.witness_56.down
  · exact OMA.A089763.witness_57.down
  · exact OMA.A089763.witness_58.down
  · exact OMA.A089763.witness_59.down
  · exact OMA.A089763.witness_60.down
  · exact OMA.A089763.witness_61.down
  · exact OMA.A089763.witness_62.down
  · exact OMA.A089763.witness_63.down
  · exact OMA.A089763.witness_64.down
  · exact OMA.A089763.witness_65.down
  · exact OMA.A089763.witness_66.down
  · exact OMA.A089763.witness_67.down
  · exact OMA.A089763.witness_68.down
  · exact OMA.A089763.witness_69.down
  · exact OMA.A089763.witness_70.down
  · exact OMA.A089763.witness_71.down
  · exact OMA.A089763.witness_72.down
  · exact OMA.A089763.witness_73.down
  · exact OMA.A089763.witness_74.down
  · exact OMA.A089763.witness_75.down
  · exact OMA.A089763.witness_76.down
  · exact OMA.A089763.witness_77.down
  · exact OMA.A089763.witness_78.down
  · exact OMA.A089763.witness_79.down
  · exact OMA.A089763.witness_80.down
  · exact OMA.A089763.witness_81.down
  · exact OMA.A089763.witness_82.down
  · exact OMA.A089763.witness_83.down
  · exact OMA.A089763.witness_84.down
  · exact OMA.A089763.witness_85.down
  · exact OMA.A089763.witness_86.down
  · exact OMA.A089763.witness_87.down
  · exact OMA.A089763.witness_88.down
  · exact OMA.A089763.witness_89.down
  · exact OMA.A089763.witness_90.down
  · exact OMA.A089763.witness_91.down
  · exact OMA.A089763.witness_92.down
  · exact OMA.A089763.witness_93.down
  · exact OMA.A089763.witness_94.down
  · exact OMA.A089763.witness_95.down
  · exact OMA.A089763.witness_96.down
  · exact OMA.A089763.witness_97.down
  · exact OMA.A089763.witness_98.down
  · exact OMA.A089763.witness_99.down
  · exact OMA.A089763.witness_100.down
