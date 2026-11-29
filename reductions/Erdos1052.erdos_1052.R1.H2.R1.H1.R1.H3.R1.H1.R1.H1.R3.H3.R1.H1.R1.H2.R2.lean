import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R1.H1.R1.H2
-- Credit: @hiftikha

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1_H2_R2

/-- Many residue-preserving dyadic edges force bounded repeated-prime incidence. -/
def H1 : Prop :=
  ∀ q B W : ℕ, ∃ A : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) → (∀ i < k, ∃ t : ℕ, f (i+1)+1 = f i * 2^t) →
    A < ((Finset.range k).filter (fun i => f i % 7 = f (i+1) % 7)).card → ∀ r ∈ S, (P.filter (fun p => r ∣ p+1)).card ≤ A

/-- Many dyadic edges ending at a prime three modulo seven force bounded incidence. -/
def H2 : Prop :=
  ∀ q B W : ℕ, ∃ A : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) → (∀ i < k, ∃ t : ℕ, f (i+1)+1 = f i * 2^t) →
    A < ((Finset.range k).filter (fun i => f (i+1) % 7 = 3)).card → ∀ r ∈ S, (P.filter (fun p => r ∣ p+1)).card ≤ A

/-- Along an increasing prime dyadic chain, all transitions away from zero
strictly decrease a six-element ranking, except loops and entrances to three. -/
theorem path_length {f t : ℕ → ℕ} {k : ℕ}
    (prime : ∀ i ≤ k, (f i).Prime) (rise : ∀ i < k, f i < f (i+1))
    (edge : ∀ i < k, f (i+1)+1 = f i * 2^(t i)) :
    k ≤ 13 + 7 * ((Finset.range k).filter (fun i => f i % 7 = f (i+1) % 7)).card
           + 7 * ((Finset.range k).filter (fun i => f (i+1) % 7 = 3)).card := by
  let rank := fun u : ℕ => if u = 3 then 5 else if u = 4 then 3 else if u = 5 then 4 else u
  have cap : ∀ u : Fin 7, rank u.val ≤ 6 := by
    dsimp only [rank]
    decide
  have table : ∀ u v m : Fin 7, u.val ≠ 0 → u.val ≠ v.val → v.val ≠ 3 →
      (m.val = 1 ∨ m.val = 2 ∨ m.val = 4) →
      (v.val + 1) % 7 = (u.val * m.val) % 7 → rank v.val < rank u.val := by
    dsimp only [rank]
    decide
  have residues (e : ℕ) : 2^e % 7 = 1 ∨ 2^e % 7 = 2 ∨ 2^e % 7 = 4 := by
    induction e with
    | zero => decide
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h | h <;> rw [h] <;> decide
  let weight := fun a : ℕ => rank (a % 7) + (if a ≤ 7 then 7 else 0)
  have cost (i : ℕ) (hi : i < k) :
      1 + weight (f (i+1)) ≤ weight (f i)
        + 7 * (if f i % 7 = f (i+1) % 7 then 1 else 0)
        + 7 * (if f (i+1) % 7 = 3 then 1 else 0) := by
    let a := f i
    let b := f (i+1)
    let u : Fin 7 := ⟨a%7, Nat.mod_lt _ (by decide)⟩
    let v : Fin 7 := ⟨b%7, Nat.mod_lt _ (by decide)⟩
    let m : Fin 7 := ⟨2^(t i)%7, Nat.mod_lt _ (by decide)⟩
    have modstep : (v.val + 1) % 7 = (u.val * m.val) % 7 := by
      change (f (i+1) % 7 + 1) % 7 = (f i % 7 * (2^(t i) % 7)) % 7
      rw [Nat.mod_add_mod, edge i hi, Nat.mul_mod]
    have ab : a < b := rise i hi
    have vb := cap v
    change 1 + (rank v.val + (if b ≤ 7 then 7 else 0)) ≤
      rank u.val + (if a ≤ 7 then 7 else 0) +
      7 * (if u.val = v.val then 1 else 0) + 7 * (if v.val = 3 then 1 else 0)
    by_cases hz : u.val = 0
    · have dv : 7 ∣ a := Nat.dvd_of_mod_eq_zero hz
      have eq := ((Nat.dvd_prime (prime i hi.le)).mp dv).resolve_left (by decide)
      split_ifs <;> omega
    · by_cases hs : u.val = v.val
      · split_ifs <;> omega
      · by_cases hv : v.val = 3
        · split_ifs <;> omega
        · have down := table u v m hz hs hv (residues (t i)) modstep
          split_ifs <;> omega
  have telescopes (j : ℕ) (hj : j ≤ k) :
      j + weight (f j) ≤ weight (f 0)
        + 7 * (∑ i ∈ Finset.range j, if f i % 7 = f (i+1) % 7 then 1 else 0)
        + 7 * (∑ i ∈ Finset.range j, if f (i+1) % 7 = 3 then 1 else 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have := cost j (by omega)
      have earlier := ih (by omega)
      omega
  have initial : weight (f 0) ≤ 13 := by
    have h := cap ⟨f 0 % 7, Nat.mod_lt _ (by decide)⟩
    change rank (f 0 % 7) ≤ 6 at h
    dsimp only [weight]
    split_ifs <;> omega
  have total := telescopes k le_rfl
  rw [Finset.card_filter, Finset.card_filter]
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1.H2 := by
  classical
  intro loops entries q B W
  obtain ⟨L,hL⟩ := loops q B W
  obtain ⟨E,hE⟩ := entries q B W
  let A := 13 + 7*L + 7*E
  refine ⟨A, ?_⟩
  intro n hn S hs three qq diff table card
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  intro _ width f k pre dyadic long r hr
  specialize hL n hn S hs three qq diff table card width f k pre dyadic
  specialize hE n hn S hs three qq diff table card width f k pre dyadic
  have elem (i) (hi : i ≤ k) : (f i).Prime ∧ f i ≠ 2 := by
    have h := Finset.mem_erase.mp (Finset.mem_filter.mp (pre i hi)).1
    exact ⟨Nat.prime_of_mem_primeFactors h.2,h.1⟩
  let t := fun i => if h : i < k then (dyadic i h).choose else 0
  have edge (i) (hi : i < k) : f (i+1)+1 = f i * 2^(t i) := by
    simpa [t,hi] using (dyadic i hi).choose_spec
  have rise (i) (hi : i < k) : f i < f (i+1) := by
    have a := elem i hi.le
    have b := elem (i+1) (by omega)
    have oa := a.1.eq_two_or_odd.resolve_left a.2
    have ob := b.1.eq_two_or_odd.resolve_left b.2
    have eqn := edge i hi
    have pos : 0 < t i := by
      by_contra! h
      have zero : t i = 0 := by omega
      rw [zero,pow_zero,mul_one] at eqn
      omega
    have mul := Nat.mul_le_mul_left (f i) (Nat.pow_le_pow_right (by decide : 0 < 2) pos)
    have two := a.1.two_le
    simp only [pow_one] at mul
    omega
  have length := path_length (fun i hi => (elem i hi).1) rise edge
  by_cases many : L < ((Finset.range k).filter (fun i => f i % 7 = f (i+1) % 7)).card
  · exact (hL many r hr).trans (by dsimp [A]; omega)
  · have visits : E < ((Finset.range k).filter (fun i => f (i+1) % 7 = 3)).card := by
      dsimp [A] at long
      omega
    exact (hE visits r hr).trans (by dsimp [A]; omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1_H2_R2
