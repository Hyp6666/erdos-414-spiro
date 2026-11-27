import Spiro
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace Spiro.LocalRouting

def Edge (x y : ℕ) : Prop := x < y ∧ x ≡ y [MOD 2*x.divisors.card]
abbrev Walk := Relation.ReflTransGen Edge

private theorem primes_in_class (a m B : ℕ) (pos : 0 < m) (unit : a.Coprime m) :
    ∃ p > B, p.Prime ∧ p ≡ a [MOD m] := by
  letI : NeZero m := ⟨pos.ne'⟩
  obtain ⟨p,hp,prime,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime a m).mpr unit) B
  exact ⟨p,hp,prime,(ZMod.natCast_eq_natCast_iff p a m).mp eq⟩

private theorem tau_prime {p : ℕ} (h : p.Prime) : p.divisors.card = 2 := by
  have eq : (p^1).divisors.card = 2 := by rw [Nat.divisors_prime_pow h]; simp
  simpa using eq

private def core (n : ℕ) := n.gcd (2*n.divisors.card)

private theorem prime_step (n B : ℕ) (pos : 0 < n) :
    ∃ p > B, p.Prime ∧ Edge n (core n*p) ∧
      core (core n*p) = (core n).gcd (4*(core n).divisors.card) := by
  let g := core n
  let m := 2*n.divisors.card
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pos
  have mp : 0 < m := Nat.mul_pos (by decide)
    (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr pos.ne'⟩)
  have dg : g ∣ m := Nat.gcd_dvd_right _ _
  have dn : g ∣ n := Nat.gcd_dvd_left _ _
  have dpos := Nat.div_pos (Nat.le_of_dvd mp dg) gp
  obtain ⟨p,large,prime,cong⟩ := primes_in_class (n/g) (m/g)
    (B+n+g+4*g.divisors.card) dpos (Nat.coprime_div_gcd_div_gcd gp)
  have cp : p.Coprime g := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt gp (by omega))
  have gd : 0 < g.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr gp.ne'⟩
  have cop : p.Coprime (4*g.divisors.card) :=
    prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have cmp := cong.mul_left' g
  rw [Nat.mul_div_cancel' dg,Nat.mul_div_cancel' dn] at cmp
  have le : p ≤ g*p := by simpa using Nat.mul_le_mul_right p gp
  refine ⟨p,by omega,prime,⟨by change n < g*p; omega,cmp.symm⟩,?_⟩
  change (g*p).gcd (2*(g*p).divisors.card) = g.gcd (4*g.divisors.card)
  rw [cp.symm.card_divisors_mul,tau_prime prime,show 2*(g.divisors.card*2)=4*g.divisors.card by omega]
  exact Nat.gcd_mul_left_left_of_gcd_eq_one cop

/-- Every positive odd offset has an increasing path to a prime larger than B. -/
theorem odd_reaches_prime {n : ℕ} (odd : Odd n) (B : ℕ) :
    ∃ p > B, p.Prime ∧ Walk n p := by
  generalize h : core n = g
  induction g using Nat.strong_induction_on generalizing n with
  | h g ih =>
    obtain ⟨p,hp,prime,edge,shrink⟩ := prime_step n (B+2) odd.pos
    rw [h] at edge shrink
    have go : Odd g := h ▸ odd.of_dvd_nat (Nat.gcd_dvd_left n _)
    by_cases one : g = 1
    · rw [one,one_mul] at edge
      exact ⟨p,by omega,prime,Relation.ReflTransGen.single edge⟩
    have big : 2 < g := by have := Nat.odd_iff.mp go; omega
    have gp := go.pos
    have taupos : 0 < g.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr gp.ne'⟩
    have strict : g.gcd (4*g.divisors.card) < g := by
      apply lt_of_le_of_ne (Nat.gcd_le_left _ gp)
      intro eq
      have d := Nat.gcd_dvd_right g (4*g.divisors.card)
      rw [eq] at d
      have c : g.Coprime 4 := go.coprime_two_right.pow_right 2
      have le := Nat.le_of_dvd taupos (c.dvd_of_dvd_mul_left d)
      exact (Nat.not_lt_of_ge le) (divisor_count_lt big)
    have po := prime.odd_of_ne_two (by omega)
    obtain ⟨z,hz,pz,path⟩ := ih _ strict (go.mul po) shrink
    exact ⟨z,hz,pz,path.head edge⟩

/-- The final prime may always be chosen in the same class modulo four. -/
theorem odd_reaches_three {n : ℕ} (odd : Odd n) :
    ∃ p, p.Prime ∧ p % 4 = 3 ∧ Walk n p := by
  obtain ⟨p,hp,pp,path⟩ := odd_reaches_prime odd 3
  have op := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  by_cases h3 : p % 4 = 3
  · exact ⟨p,pp,h3,path⟩
  obtain ⟨u,hu,pu,ur⟩ := primes_in_class 1 12 p (by decide) (by decide)
  obtain ⟨v,hv,pv,vr⟩ := primes_in_class 7 12 (u^2) (by decide) (by decide)
  have ur4 := ur.of_dvd (by decide : 4 ∣ 12)
  have ur6 := ur.of_dvd (by decide : 6 ∣ 12)
  have sq4 := ur4.pow 2
  have sq6 := ur6.pow 2
  have v4 := vr.of_dvd (by decide : 4 ∣ 12)
  have v6 := vr.of_dvd (by decide : 6 ∣ 12)
  simp only [Nat.ModEq,one_pow] at sq4 sq6 v4 v6
  have e1 : Edge p (u^2) := by
    refine ⟨hu.trans_le (Nat.le_self_pow (by decide) u),?_⟩
    rw [tau_prime pp]
    change p%4 = u^2%4
    omega
  have e2 : Edge (u^2) v := by
    refine ⟨hv,?_⟩
    rw [Nat.divisors_prime_pow pu]
    simpa [Nat.ModEq] using sq6.trans v6.symm
  exact ⟨v,pv,by omega,(path.tail e1).tail e2⟩

theorem odd_offsets_synchronize (F : Finset ℕ) (odds : ∀ n ∈ F, Odd n) :
    ∃ z : ℕ, ∀ n ∈ F, Walk n z := by
  classical
  choose p pr rem path using fun (n : F) => odd_reaches_three (odds n n.property)
  let z := 4*(∑ n : F, p n)+3
  refine ⟨z,fun n hn => ?_⟩
  let i : F := ⟨n,hn⟩
  have bound : p i ≤ ∑ k : F, p k := Finset.single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  apply (path i).tail
  refine ⟨by change p i < 4*(∑ k : F, p k)+3; omega,?_⟩
  rw [tau_prime (pr i)]
  change p i % 4 = z % 4
  rw [rem i]
  dsimp [z]
  omega

end Spiro.LocalRouting
