import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2
-- Credit: @hiftikha

/-!
The valuation at 137089 is at least 512. The binary component and the
76801 component contribute zero because their relevant powers have odd
order modulo 137089. The component at 274177 contributes at most once.

Either a remaining component supplies a square, or at least 511 distinct
remaining components are needed. The product bounds allow at most 44
repeated odd primes, leaving 467 simple primes in the progression
minus one modulo 137089 in the latter case.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    n.factorization 137089 % 1024 = 512 → 76801 ^ 128 ∣ n →
    n.factorization 76801 % 128 = 0 →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 76801 ∧ p ≠ 274177 ∧ 137089 ^ 2 ∣ 1 + p ^ n.factorization p) → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    n.factorization 137089 % 1024 = 512 → 76801 ^ 128 ∣ n →
    n.factorization 76801 % 128 = 0 →
    467 ≤ (n.primeFactors.filter (fun p => p ≠ 274177 ∧ n.factorization p = 1 ∧ 137089 ∣ p+1)).card → padicValNat 2 n ≤ A

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

-- An element of odd order cannot have a power equal to minus one.
lemma missing_component {b e d : ℕ} (hd : d ∣ e)
    (hperiod : ((b : ZMod 137089) ^ d) ^ 1071 = 1) :
    ¬ 137089 ∣ 1 + b ^ e := by
  rintro h
  obtain ⟨m, rfl⟩ := hd
  have hzero := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at hzero
  have hneg : (b : ZMod 137089) ^ (d*m) = -1 := by linear_combination hzero
  rw [pow_mul] at hneg
  have hh : (((b : ZMod 137089)^d)^m)^1071 = -1 := by
    rw [hneg, (show Odd 1071 by decide).neg_one_pow]
  rw [← pow_mul, mul_comm m 1071, pow_mul, hperiod, one_pow] at hh
  exact (by decide : (1 : ZMod 137089) ≠ -1) hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma suppliers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 128 = 64) (ht : ¬ 274177 ^ 2 ∣ n)
    (he : n.factorization 137089 % 1024 = 512)
    (hu : n.factorization 76801 % 128 = 0) :
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 76801 ∧ p ≠ 274177 ∧ 137089 ^ 2 ∣ 1 + p ^ n.factorization p)) ∨ (511 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 76801 ∧ p ≠ 274177 ∧ 137089 ∣ 1 + p ^ n.factorization p)).card) := by
  classical
  let f (p : ℕ) := (1+p^n.factorization p).factorization 137089
  let T := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ 76801 ∧ p ≠ 274177 ∧
    137089 ∣ 1+p^n.factorization p
  have prime : Nat.Prime 137089 := by norm_num
  have htwo : 64 ∣ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have x2 : f 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (missing_component htwo (by change ((2 : ZMod 137089)^64)^1071 = 1; reduce_mod_char))
  have xu : f 76801 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (missing_component (Nat.dvd_iff_mod_eq_zero.mpr hu)
      (by change ((76801 : ZMod 137089)^128)^1071 = 1; reduce_mod_char))
  have xt : f 274177 ≤ 1 := by
    have hp : Nat.Prime 274177 := by norm_num
    have hl := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr ht
    have hcases : n.factorization 274177 = 0 ∨ n.factorization 274177 = 1 := by omega
    rcases hcases with h|h
    · simp only [f, h, pow_zero]
      rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬137089 ∣ 1+1)]
      decide
    · simp only [f, h, pow_one]
      by_contra! hh
      have := (prime.pow_dvd_iff_le_factorization (by decide : 1+274177 ≠ 0)).mpr
        (show 2 ≤ (1+274177).factorization 137089 by omega)
      exact (by decide : ¬137089^2 ∣ 1+274177) this
  have ledger := congrArg (fun v : ℕ => v.factorization 137089) (prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 137089 =
    (2*n).factorization 137089 at ledger
  rw [Nat.factorization_prod_apply (fun q (_ : q ∈ n.primeFactors) =>
      (show 1+q^n.factorization q ≠ 0 by omega)),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬137089 ∣ 2), zero_add] at ledger
  by_cases hs : (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 76801 ∧ p ≠ 274177 ∧ 137089 ^ 2 ∣ 1 + p ^ n.factorization p)
  · exact Or.inl hs
  right
  have bound : ∑ p ∈ n.primeFactors, f p ≤ T.card + 1 := by
    calc
      _ ≤ ∑ p ∈ n.primeFactors, ((if p ∈ T then 1 else 0) + (if p = 274177 then 1 else 0)) := by
        apply sum_le_sum
        intro p hp
        by_cases ht' : p = 274177
        · subst p; simp [T]; exact xt
        by_cases h2 : p = 2
        · subst p; simp [x2]
        by_cases hU : p = 76801
        · subst p; simp [xu]
        by_cases hd : 137089 ∣ 1+p^n.factorization p
        · have hm : p ∈ T := mem_filter.mpr ⟨hp,h2,hU,ht',hd⟩
          have hsq : ¬ 137089^2 ∣ 1+p^n.factorization p := fun h =>
            hs ⟨p,hp,h2,hU,ht',h⟩
          have hl := mt (prime.pow_dvd_iff_le_factorization (by omega : 1+p^n.factorization p ≠ 0)).mpr hsq
          simp [hm,ht',f]; omega
        · have hf : f p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
          simp [hf]
      _ ≤ _ := by
        rw [sum_add_distrib]
        simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
        have sub : (n.primeFactors.filter (fun p => p ∈ T)) ⊆ T := fun p hp => (mem_filter.mp hp).2
        have one : (n.primeFactors.filter (fun p => p = 274177)) ⊆ {274177} := fun p hp =>
          mem_singleton.mpr (mem_filter.mp hp).2
        have := card_le_card sub
        have hh := card_le_card one
        simp only [card_singleton] at hh
        omega
  change 511 ≤ T.card
  change ∑ p ∈ n.primeFactors, f p = n.factorization 137089 at ledger
  omega


-- The cardinality ceiling is from sepivip's merged reduction, PR 51580.
private theorem count_ceiling {S : Finset ℕ}
    (admissible : ∀ z ∈ S, S.card+3 ≤ z)
    (upper : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (thick : 5001/5000 < ∏ z∈S, (1+5/(z:ℚ))) : S.card ≤ 44 := by
  classical
  by_contra! high
  have big : (48:ℚ) ≤ (S.card:ℚ)+3 := by exact_mod_cast (show 48 ≤ S.card+3 by omega)
  let v := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))-1
  have base (z) (hz : z∈S) : (S.card:ℚ)+3 ≤ z := by exact_mod_cast admissible z hz
  have pos (z) (hz : z∈S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by linarith [base z hz]
  have eq (z) (hz : z∈S) : v z = ((S.card:ℚ)+3)/((z:ℚ)-2-(S.card:ℚ)) := by
    dsimp [v]
    field_simp [(pos z hz).ne']
    ring
  have nonneg (z) (hz : z∈S) : 0 ≤ v z := by rw [eq z hz]; exact div_nonneg (by positivity) (pos z hz).le
  have each (z) (hz : z∈S) : 1+5/(z:ℚ) ≤ 1+(5/48)*v z := by
    rw [eq z hz, ← mul_div_assoc]
    apply add_le_add le_rfl
    calc
      5/(z:ℚ) ≤ 5/((z:ℚ)-2-(S.card:ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) (pos z hz) (by
          have h : (0:ℚ) ≤ S.card := by positivity
          linarith only [h])
      _ ≤ 5/48*((S.card:ℚ)+3)/((z:ℚ)-2-(S.card:ℚ)) :=
        div_le_div_of_nonneg_right (by linarith) (pos z hz).le
  have hp := Finset.prod_le_prod (s:=S) (fun z (_ : z∈S) => (show (0:ℚ) ≤ 1+5/(z:ℚ) by positivity)) each
  have step := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.prod_one_add_mul_le S v (5/48) (by norm_num) (by norm_num) nonneg
  have heq : (∏ z∈S, (1+v z)) = ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) :=
    Finset.prod_congr rfl (fun z _ => by dsimp [v]; ring)
  rw [heq] at step
  linarith [hp.trans step]

-- At most |S| suppliers can be repeated odd prime factors. All the others
-- occur simply and are minus one modulo 137089.
lemma simple_suppliers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (small : S.card ≤ 44)
    (h : 511 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 76801 ∧ p ≠ 274177 ∧
      137089 ∣ 1+p^n.factorization p)).card) :
    467 ≤ (n.primeFactors.filter (fun p => p ≠ 274177 ∧ n.factorization p = 1 ∧
      137089 ∣ p+1)).card := by
  classical
  let V := n.primeFactors.filter (fun p => p ≠ 274177 ∧ n.factorization p = 1 ∧ 137089 ∣ p+1)
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 76801 ∧ p ≠ 274177 ∧
    137089 ∣ 1+p^n.factorization p)
  have cov : T ⊆ S ∪ V := by
    intro p hp
    obtain ⟨hpN,h2,_,ht,hd⟩ := mem_filter.mp hp
    by_cases hsq : p^2 ∣ n
    · exact mem_union_left _ ((hS p).mpr ⟨Nat.prime_of_mem_primeFactors hpN,h2,hsq⟩)
    have pr := Nat.prime_of_mem_primeFactors hpN
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpN)
    have lt := mt (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr hsq
    have e : n.factorization p = 1 := by omega
    exact mem_union_right _ (mem_filter.mpr ⟨hpN,ht,e,by simpa [e, Nat.add_comm] using hd⟩)
  have bound := (card_le_card cov).trans (card_union_le S V)
  change 511 ≤ T.card at h
  change 467 ≤ V.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall h223 h607 h48
    hthick hcard h64 h274 h137 he h768 hu
  rcases suppliers hn h64 h274 he hu with hs|hs
  · exact (hA n hn hns S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall h223 h607 h48
      hthick hcard h64 h274 h137 he h768 hu hs).trans (le_max_left _ _)
  · exact (hB n hn hns S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h32 h31 hsmall h223 h607 h48
      hthick hcard h64 h274 h137 he h768 hu (simple_suppliers hn hS
        (count_ceiling (fun z hz => (hmin z hz).2) hcap hthick) hs)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
