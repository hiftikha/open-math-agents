import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3
-- Credit: @hiftikha
/-! If the large simple supplier is 1 modulo 4, the odd part of its successor
forces two distinct repeated primes, both 2 modulo 3. Their product gives a
new lower bound on the supplier. Otherwise its ascending chain of simple
suppliers terminates in the binary component or a repeated odd component.
In the binary case the chain makes at least one strict step. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ n.primeFactors, ∃ j : ℕ,
      n.factorization p = 1 ∧
      (∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
      (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
      z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
      Odd ((1 + p ^ n.factorization p).factorization z) ∧
      p + 1 = (6*j+4)*z ∧ 25601 ≤ z ∧ 128 ∣ z-1 ∧
      892 ≤ 6*j+4 ∧ 22836091 ≤ p ∧
      ∃ w ∈ S, w ≠ z ∧ w % 3 = 2 ∧ Odd ((3*j+2).factorization w) ∧
        (z*w) ∣ p+1 ∧ 1280049999 ≤ p) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ n.primeFactors, ∃ j : ℕ,
      n.factorization p = 1 ∧
      (∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
      (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
      z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
      Odd ((1 + p ^ n.factorization p).factorization z) ∧
      p + 1 = (6*j+4)*z ∧ 25601 ≤ z ∧ 128 ∣ z-1 ∧
      892 ≤ 6*j+4 ∧ 22836091 ≤ p ∧
      p % 4 = 3 ∧ ∃ q ∈ n.primeFactors, p < q ∧ n.factorization q = 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y ∈ n.primeFactors ∧ n.factorization y = 1 ∧
        2*x ≤ y+1 ∧ x ∣ y+1) p q ∧
      q ∣ 2^padicValNat 2 n + 1 ∧ ¬ q^2 ∣ 2^padicValNat 2 n + 1) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ n.primeFactors, ∃ j : ℕ,
      n.factorization p = 1 ∧
      (∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
      (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
      z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
      Odd ((1 + p ^ n.factorization p).factorization z) ∧
      p + 1 = (6*j+4)*z ∧ 25601 ≤ z ∧ 128 ∣ z-1 ∧
      892 ≤ 6*j+4 ∧ 22836091 ≤ p ∧
      p % 4 = 3 ∧ ∃ q ∈ n.primeFactors, p ≤ q ∧ n.factorization q = 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y ∈ n.primeFactors ∧ n.factorization y = 1 ∧
        2*x ≤ y+1 ∧ x ∣ y+1) p q ∧
      ∃ r ∈ S, q ∣ r^n.factorization r + 1 ∧ ¬ q^2 ∣ r^n.factorization r + 1) → padicValNat 2 n ≤ A


open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

-- The parity transfer below is due to @Rexarrior in the grandparent reduction.
lemma odd_factor_mod_three {v : ℕ} (hv : v % 3 = 2) :
    ∃ p ∈ v.primeFactors, p % 3 = 2 ∧ Odd (v.factorization p) := by
  classical
  by_contra! h
  have term (p : ℕ) (hp : p ∈ v.primeFactors) : p ^ v.factorization p ≡ 1 [MOD 3] := by
    obtain ⟨_,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases Nat.mod_lt p (by decide : 0 < 3) |> (fun hh => show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h0|h1|h2
    · have hd3 := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    · simpa using (show p ≡ 1 [MOD 3] from h1).pow (v.factorization p)
    · have hev : Even (v.factorization p) := Nat.not_odd_iff_even.mp (h p hp h2)
      obtain ⟨k,hk⟩ := hev
      have hpow : p ^ 2 ≡ 1 [MOD 3] := ((show p ≡ 2 [MOD 3] from h2).pow 2).trans (by decide)
      rw [show v.factorization p = 2 * k by omega, pow_mul]
      simpa using hpow.pow k
  have hh : (∏ p ∈ v.primeFactors, p ^ v.factorization p) ≡ 1 [MOD 3] := by
    apply Finset.prod_induction _ (fun x : ℕ => x ≡ 1 [MOD 3])
    · intro a b ha hb
      simpa using ha.mul hb
    · rfl
    · exact term
  rw [← Nat.prod_primeFactors_pow_factorization (by omega)] at hh
  exact (by omega : ¬ v % 3 = 1) hh




lemma second_kernel {n z p j : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n) (floor : ∀ x ∈ S, 25000 ≤ x)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hz : z ∈ S) (hp : p ∈ n.primeFactors)
    (ep : n.factorization p = 1) (oddz : Odd ((1+p^n.factorization p).factorization z))
    (rel : p+1=(6*j+4)*z) (zlo : 25601 ≤ z) (plo : 22836091 ≤ p) (not3 : p%4 ≠ 3) :
    ∃ w ∈ S, w ≠ z ∧ w % 3 = 2 ∧ Odd ((3*j+2).factorization w) ∧
      (z*w) ∣ p+1 ∧ 1280049999 ≤ p := by
  have zp := ((hS z).mp hz).1
  have z2 : z ≠ 2 := by clear * - zlo; omega
  have zd : ¬ z ∣ 2 := fun d => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp d)
  have rel' : p+1 = (2*(3*j+2))*z := by rw [rel]; ring
  have oddMult : ¬ 2 ∣ 3*j+2 := by
    rintro ⟨k,hk⟩
    rw [hk] at rel'
    have hdiv : 4 ∣ p+1 := ⟨k*z, by rw [rel']; ring⟩
    clear * - hdiv not3
    omega
  obtain ⟨w,hw,wm,wo⟩ := odd_factor_mod_three (v:=3*j+2) (by clear * - j; omega)
  obtain ⟨wp,wd,_⟩ := Nat.mem_primeFactors.mp hw
  have w2 : w ≠ 2 := fun eq => oddMult (eq ▸ wd)
  have wdp : w ∣ p+1 := by rw [rel']; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right wd _) _
  have wne : w ≠ z := by
    rintro rfl
    rw [ep, pow_one, add_comm, rel', Nat.factorization_mul (by positivity) zp.ne_zero,
      Finsupp.add_apply, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd zd, zp.factorization_self] at oddz
    obtain ⟨i,hi⟩ := oddz
    obtain ⟨k,hk⟩ := wo
    clear * - hi hk
    omega
  have wn := LTS1052S4C.component_divisor hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp) (wp.coprime_iff_not_dvd.mpr
      (fun d => w2 ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp d))) (by simpa [ep] using wdp)
  have ws : w ∈ S := by
    by_contra outside
    have simple := LTS1052S4C.force_simple hn wp wn (fun h => outside ((hS w).mpr ⟨wp,w2,h⟩))
    have mem := Nat.mem_primeFactors.mpr ⟨wp,wn,hn.2.ne'⟩
    have eq5 := LTS1052S4C.no_other_small_source hn hS floor (q:=3) (r:=5) (by norm_num) (by norm_num)
      (by norm_num) mem simple (by norm_num) (by norm_num) (by norm_num) h5 (by norm_num) (by clear * - wm; omega)
    subst w
    have eq19 := LTS1052S4C.no_other_small_source hn hS floor (q:=5) (r:=19) (by norm_num) (by norm_num)
      (by norm_num) hp ep (by norm_num) (by norm_num) (by norm_num) h19 (by norm_num) wdp
    clear * - eq19 plo
    omega
  have wlo := floor w ws
  have low := Nat.le_of_dvd (by positivity : 0 < 3*j+2) wd
  have mul := Nat.mul_le_mul (show 50000 ≤ 2*(3*j+2) by clear * - low wlo; omega) zlo
  refine ⟨w,ws,wne,wm,wo,?_,by clear * - mul rel'; omega⟩
  obtain ⟨k,hk⟩ := wd
  exact ⟨2*k, by rw [rel',hk]; ring⟩

/-- Follow the simple suppliers upward. A largest reachable vertex must receive its
one copy from either the even component or an odd component of exponent at least two. -/
lemma terminal_source {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (hp : p ∈ n.primeFactors)
    (ep : n.factorization p = 1) (large : 2 < p) :
    ∃ q ∈ n.primeFactors, p ≤ q ∧ n.factorization q = 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y ∈ n.primeFactors ∧ n.factorization y = 1 ∧
        2*x ≤ y+1 ∧ x ∣ y+1) p q ∧
      ((q ∣ 2^padicValNat 2 n + 1 ∧ ¬ q^2 ∣ 2^padicValNat 2 n + 1) ∨
        ∃ r ∈ S, q ∣ r^n.factorization r + 1 ∧ ¬ q^2 ∣ r^n.factorization r + 1) := by
  classical
  let edge (x y : ℕ) := y ∈ n.primeFactors ∧ n.factorization y = 1 ∧
    2*x ≤ y+1 ∧ x ∣ y+1
  let reachable := n.primeFactors.filter fun q =>
    p ≤ q ∧ n.factorization q = 1 ∧ Relation.ReflTransGen edge p q
  have start : p ∈ reachable := Finset.mem_filter.mpr ⟨hp, le_rfl, ep, .refl⟩
  let q := reachable.max' ⟨p,start⟩
  have hq : q ∈ reachable := Finset.max'_mem _ _
  obtain ⟨hqmem, hpq, eq1, path⟩ := Finset.mem_filter.mp hq
  refine ⟨q,hqmem,hpq,eq1,path,?_⟩
  obtain ⟨hnpos, balance⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at balance
  have hprime := Nat.prime_of_mem_primeFactors hqmem
  have hodd : q ≠ 2 := by clear * - hpq large; omega
  have hdiv := Nat.dvd_of_mem_primeFactors hqmem
  have hprod : q ∣ ∏ r ∈ n.primeFactors, (1 + r^n.factorization r) := by
    rw [balance]
    exact dvd_mul_of_dvd_right hdiv _
  obtain ⟨r, hr, hqr⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  have div : q ∣ r^n.factorization r + 1 := by simpa [add_comm] using hqr
  have once : ¬ q^2 ∣ r^n.factorization r + 1 := by
    intro dbl
    have cop : (q^2).Coprime 2 := ((hprime.coprime_iff_not_dvd.mpr <| by
      intro d
      exact hodd ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp d)).pow_left 2)
    have sq := LTS1052S4C.component_divisor hn (Nat.prime_of_mem_primeFactors hr)
      (Nat.dvd_of_mem_primeFactors hr) cop dbl
    have too := (hprime.pow_dvd_iff_le_factorization hnpos.ne').mp sq
    exact (by omega : ¬ 2 ≤ n.factorization q) too
  by_cases rtwo : r = 2
  · subst r
    left
    simpa [Nat.factorization_def _ Nat.prime_two] using And.intro div once
  by_cases rs : r ∈ S
  · exact Or.inr ⟨r,rs,div,once⟩
  have rp := Nat.prime_of_mem_primeFactors hr
  have simple := LTS1052S4C.force_simple hn rp (Nat.dvd_of_mem_primeFactors hr)
    (fun sq => rs ((hS r).mpr ⟨rp,rtwo,sq⟩))
  have shift : q ∣ r+1 := by simpa [simple] using div
  obtain ⟨k,hk⟩ := shift
  have gt : 1 < k := by
    by_contra! small
    interval_cases k
    · simp at hk
    · simp only [Nat.mul_one] at hk
      have a := rp.odd_of_ne_two rtwo
      have b := hprime.odd_of_ne_two hodd
      obtain ⟨i,hi⟩ := a
      obtain ⟨j,hj⟩ := b
      clear * - hi hj hk
      omega
  have grows : 2*q ≤ r+1 := by rw [hk, mul_comm]; exact Nat.mul_le_mul_left _ gt
  have member : r ∈ reachable := Finset.mem_filter.mpr
    ⟨hr,by clear * - hpq grows large; omega,simple,path.tail (show edge q r from ⟨hr,simple,grows,k,hk⟩)⟩
  have upper : r ≤ q := Finset.le_max' _ _ member
  clear * - grows upper hpq large
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨D,hD⟩ ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max D (max A B), fun n hn hs S hS adm prod h4 h3 h5 h7 h19 res h16 h64 h31 h223 h607
    h3967 h48 thin floor h8191 neg1 neg2 h19423 gap ferm matchData => ?_⟩
  obtain ⟨z,hz,p,hp,j,ep,t1,t2,z3,v1,v2,rel,zlo,zmod,jlo,plo⟩ := matchData
  by_cases mod3 : p%4 = 3
  swap
  · have pair := second_kernel hn hS floor h5 h19 hz hp ep v2 rel zlo plo mod3
    exact (hD n hn hs S hS adm prod h4 h3 h5 h7 h19 res h16 h64 h31 h223 h607
      h3967 h48 thin floor h8191 neg1 neg2 h19423 gap ferm
      ⟨z,hz,p,hp,j,ep,t1,t2,z3,v1,v2,rel,zlo,zmod,jlo,plo,pair⟩).trans (le_max_left _ _)
  apply le_trans _ (le_max_right D (max A B))
  obtain ⟨q,hq,pq,eq1,path,src⟩ := terminal_source hn hS hp ep (by clear * - plo; omega)
  rcases src with evenSrc | oddSrc
  · have strict : p < q := by
      by_contra! rev
      have eq : q = p := le_antisymm rev pq
      have four := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.dvd_sub_one_of_two_pow_dvd_exponent
        (Nat.prime_of_mem_primeFactors hq) (by clear * - pq plo; omega) (s:=1) (by clear * - h4; omega : 2^1 ∣ padicValNat 2 n) evenSrc.1
      norm_num at four
      clear * - four eq mod3 plo
      omega
    exact (hA n hn hs S hS adm prod h4 h3 h5 h7 h19 res h16 h64 h31 h223 h607
      h3967 h48 thin floor h8191 neg1 neg2 h19423 gap ferm
      ⟨z,hz,p,hp,j,ep,t1,t2,z3,v1,v2,rel,zlo,zmod,jlo,plo,mod3,q,hq,strict,eq1,path,evenSrc⟩).trans (le_max_left _ _)
  · exact (hB n hn hs S hS adm prod h4 h3 h5 h7 h19 res h16 h64 h31 h223 h607
      h3967 h48 thin floor h8191 neg1 neg2 h19423 gap ferm
      ⟨z,hz,p,hp,j,ep,t1,t2,z3,v1,v2,rel,zlo,zmod,jlo,plo,mod3,q,hq,pq,eq1,path,oddSrc⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
