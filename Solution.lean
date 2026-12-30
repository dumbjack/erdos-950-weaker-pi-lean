/-
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open Filter
open scoped Asymptotics Nat.Prime ArithmeticFunction.Moebius

namespace Erdos950

/--
Let $f(n) = \sum_{p<n}\frac{1}{n-p}$.
-/
noncomputable def f (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Prime, (1 : ℝ) / (n - p : ℝ)

section Proof

/-! ### Part 1: Elementary Harmonic & Squarefree Totient Lower Bound -/

/-- Lower bound on the harmonic sum: `log (z + 1) ≤ ∑_{n=1}^z 1/n`. -/
private lemma log_succ_le_harmonic (z : ℕ) :
    Real.log ((z + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 / n : ℝ) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hIcc : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : z + 1 ∉ Finset.Icc 1 z := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hpos1 : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((z + 2 : ℕ) : ℝ) := by positivity
    have hdiff : Real.log ((z + 2 : ℕ) : ℝ) - Real.log ((z + 1 : ℕ) : ℝ) ≤
        1 / ((z + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hpos2.ne' hpos1.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have h2 : ((z + 2 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ) - 1 = 1 / ((z + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hpos1.ne']; ring
      linarith
    linarith

/-- Upper bound on the harmonic sum: `∑_{n=1}^N 1/n ≤ 1 + log N` for `N ≥ 1`. -/
private lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 / n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiff : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      linarith
    linarith

/-- Set of squarefree integers in `[1, z]`. -/
private noncomputable def sqfSet (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter Squarefree

private lemma mem_sqfSet {z d : ℕ} : d ∈ sqfSet z ↔ 1 ≤ d ∧ d ≤ z ∧ Squarefree d := by
  simp [sqfSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma one_mem_sqfSet {z : ℕ} (hz : 1 ≤ z) : 1 ∈ sqfSet z :=
  mem_sqfSet.mpr ⟨le_rfl, hz, squarefree_one⟩

/-- For squarefree `r`, `∏_{p ∈ r.primeFactors} p = r`. -/
private lemma prod_primeFactors_of_squarefree {r : ℕ} (hr : Squarefree r) :
    ∏ p ∈ r.primeFactors, p = r := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have h1 : ∀ p ∈ r.primeFactors, r.factorization p = 1 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 1 ≤ r.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hle : r.factorization p ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hdvd : p ^ 2 ∣ r := by
        have h2 : p ^ 2 ∣ p ^ r.factorization p := Nat.pow_dvd_pow p hgt
        exact h2.trans (Nat.ordProj_dvd r p)
      have : p * p ∣ r := by simpa [sq] using hdvd
      exact hprime.ne_one (Nat.isUnit_iff.mp (hr p this))
    omega
  calc ∏ p ∈ r.primeFactors, p
      = ∏ p ∈ r.factorization.support, p ^ (r.factorization p) := by
        rw [Nat.support_factorization]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [h1 p hp, pow_one]
    _ = r.factorization.prod (· ^ ·) := rfl
    _ = r := Nat.prod_factorization_pow_eq_self hr0

/-- For squarefree `r`, `r.totient = ∏_{p ∈ r.primeFactors} (p - 1)`. -/
private lemma totient_of_squarefree {r : ℕ} (hr : Squarefree r) :
    r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hformula := Nat.totient_eq_prod_factorization hr0
  have h1 : ∀ p ∈ r.primeFactors, r.factorization p = 1 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 1 ≤ r.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hle : r.factorization p ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hdvd : p * p ∣ r := by
        have h2 : p ^ 2 ∣ p ^ r.factorization p := Nat.pow_dvd_pow p hgt
        simpa [sq] using h2.trans (Nat.ordProj_dvd r p)
      exact hprime.ne_one (Nat.isUnit_iff.mp (hr p hdvd))
    omega
  rw [hformula, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [h1 p hp]
  simp

/-- Finite geometric series bound for `e ≥ 1`: `∑_{e=1}^z (1/p)^e ≤ 1/(p - 1)` for `p ≥ 2`. -/
private lemma geom_sum_ge_one_le {p : ℕ} (hp : 2 ≤ p) (z : ℕ) :
    ∑ e ∈ Finset.Icc 1 z, (1 / (p : ℝ)) ^ e ≤ 1 / ((p - 1 : ℕ) : ℝ) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hp1_cast]
  have hsum_eq : ∑ e ∈ Finset.Icc 1 z, (1 / (p : ℝ)) ^ e =
      (1 / (p : ℝ)) * ∑ e ∈ Finset.range z, (1 / (p : ℝ)) ^ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
    · intro e he; rw [Finset.mem_Icc] at he; rw [Finset.mem_range]; omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro e he
      rw [Finset.mem_Icc] at he
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      simp [pow_succ']
  rw [hsum_eq]
  have hr_pos : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hr_lt : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hgeom : ∑ e ∈ Finset.range z, (1 / (p : ℝ)) ^ e =
      ((1 / (p : ℝ)) ^ z - 1) / (1 / (p : ℝ) - 1) := geom_sum_eq hr_lt.ne z
  rw [hgeom]
  have hrew : ((1 / (p : ℝ)) ^ z - 1) / (1 / (p : ℝ) - 1) =
      (1 - (1 / (p : ℝ)) ^ z) / (1 - 1 / (p : ℝ)) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [hrew]
  have h1r_pos : 0 < 1 - 1 / (p : ℝ) := by linarith
  have hle1 : (1 - (1 / (p : ℝ)) ^ z) / (1 - 1 / (p : ℝ)) ≤ 1 / (1 - 1 / (p : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos z]) h1r_pos.le
  calc (1 / (p : ℝ)) * ((1 - (1 / (p : ℝ)) ^ z) / (1 - 1 / (p : ℝ)))
      ≤ (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hle1 hr_pos
    _ = 1 / ((p : ℝ) - 1) := by
        field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]

/-- Radical of a positive integer: product of its distinct prime factors. -/
private def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma radical_dvd {n : ℕ} (hn : n ≠ 0) : radical n ∣ n := by
  unfold radical
  have h1 : ∀ p ∈ n.primeFactors, p ^ 1 ∣ p ^ n.factorization p := by
    intro p hp
    apply Nat.pow_dvd_pow
    exact Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  calc ∏ p ∈ n.primeFactors, p
      = ∏ p ∈ n.primeFactors, p ^ 1 := by simp
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p := Finset.prod_dvd_prod_of_dvd _ _ h1
    _ = n.factorization.prod (· ^ ·) := by rw [Finsupp.prod, Nat.support_factorization]
    _ = n := Nat.prod_factorization_pow_eq_self hn

private lemma radical_squarefree (n : ℕ) : Squarefree (radical n) := by
  unfold radical
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp_mem : p ∈ n.primeFactors := by
    have hdvd : p ∣ ∏ q ∈ n.primeFactors, q := dvd_trans (dvd_mul_left p p) hpp
    obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.exists_mem_finset_dvd hdvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    rwa [(Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hq_dvd]
  have hsplit : ∏ q ∈ n.primeFactors, q = p * ∏ q ∈ n.primeFactors.erase p, q :=
    (Finset.mul_prod_erase n.primeFactors id hp_mem).symm
  rw [hsplit] at hpp
  have hp_dvd_rest : p ∣ ∏ q ∈ n.primeFactors.erase p, q :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
  obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.exists_mem_finset_dvd hp_dvd_rest
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_mem)
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hq_dvd
  exact (Finset.ne_of_mem_erase hq_mem) heq.symm

private lemma primeFactors_radical {n : ℕ} (hn : n ≠ 0) : (radical n).primeFactors = n.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, ne_eq]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨hp, hdvd.trans (radical_dvd hn), hn⟩
  · rintro ⟨hp, hdvd, _⟩
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩
    refine ⟨hp, Finset.dvd_prod_of_mem id hp_mem, (radical_squarefree n).ne_zero⟩

/-- Selberg's `G(z) = ∑_{r ∈ sqfSet z} 1 / φ(r)`. -/
private noncomputable def selbergG (z : ℕ) : ℝ :=
  ∑ r ∈ sqfSet z, (1 / (r.totient : ℝ))

private lemma selbergG_pos {z : ℕ} (hz : 1 ≤ z) : 0 < selbergG z := by
  have h1 : (1 : ℝ) ≤ selbergG z := by
    have hmem : 1 ∈ sqfSet z := one_mem_sqfSet hz
    have := Finset.single_le_sum (f := fun r : ℕ => (1 / (r.totient : ℝ)))
      (fun r _ => by positivity) hmem
    unfold selbergG
    simpa [one_div] using this
  linarith

/-- Key lower bound: `log (z + 1) ≤ G(z) = ∑_{r ≤ z, μ²(r)=1} 1/φ(r)`. -/
private lemma log_succ_le_selbergG {z : ℕ} (hz : 1 ≤ z) :
    Real.log ((z + 1 : ℕ) : ℝ) ≤ selbergG z := by
  -- Group `n ∈ [1, z]` by `radical n ∈ sqfSet z`
  have hrad_mem : ∀ n ∈ Finset.Icc 1 z, radical n ∈ sqfSet z := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hsqf := radical_squarefree n
    have hle : radical n ≤ n := Nat.le_of_dvd (by omega) (radical_dvd hn0)
    exact mem_sqfSet.mpr ⟨Nat.pos_of_ne_zero hsqf.ne_zero, hle.trans hn.2, hsqf⟩
  have hfiber : ∀ r ∈ sqfSet z,
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), (1 / (n : ℝ)) ≤
        1 / (r.totient : ℝ) := by
    intro r hr
    rcases mem_sqfSet.mp hr with ⟨hr1, hrz, hr_sqf⟩
    let P := r.primeFactors
    have hexpand :
        ∏ p : P, ∑ e : Fin z, (1 / (p.1 : ℝ)) ^ (e.1 + 1) =
          ∑ g : P → Fin z, ∏ p : P, (1 / (p.1 : ℝ)) ^ ((g p).1 + 1) :=
      Fintype.prod_sum (fun (p : P) (e : Fin z) => (1 / (p.1 : ℝ)) ^ (e.1 + 1))
    let φ : ℕ → (P → Fin z) := fun n p =>
      ⟨min (n.factorization p.1 - 1) (z - 1), by omega⟩
    have hφ_val : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), ∀ p : P,
        (φ n p).1 + 1 = n.factorization p.1 := by
      intro n hn p
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hp_mem : p.1 ∈ n.primeFactors := by
        have := primeFactors_radical hn0
        rw [hn.2] at this
        exact this.symm ▸ p.2
      have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpos : 1 ≤ n.factorization p.1 :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      have hpow_le : p.1 ^ n.factorization p.1 ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p.1)
      have h2pow : 2 ^ n.factorization p.1 ≤ p.1 ^ n.factorization p.1 :=
        Nat.pow_le_pow_left hp_prime.two_le _
      have hlt : n.factorization p.1 < 2 ^ n.factorization p.1 := Nat.lt_two_pow_self
      have hle_z : n.factorization p.1 ≤ z := by omega
      dsimp only [φ]
      have hmin : min (n.factorization p.1 - 1) (z - 1) = n.factorization p.1 - 1 :=
        min_eq_left (by omega)
      omega
    have hprod_nat : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r),
        ∏ p : P, p.1 ^ ((φ n p).1 + 1) = n := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnIcc := Finset.mem_Icc.mp hn'.1
      have hn0 : n ≠ 0 := by omega
      have hpf : n.primeFactors = P := by
        have := primeFactors_radical hn0
        rw [hn'.2] at this
        exact this.symm
      calc ∏ p : P, p.1 ^ ((φ n p).1 + 1)
          = ∏ p : P, p.1 ^ (n.factorization p.1) :=
            Finset.prod_congr rfl fun p _ => by rw [hφ_val n hn p]
        _ = ∏ p ∈ P, p ^ (n.factorization p) := Finset.prod_coe_sort P (fun p => p ^ n.factorization p)
        _ = ∏ p ∈ n.factorization.support, p ^ (n.factorization p) := by
            rw [Nat.support_factorization, hpf]
        _ = n.factorization.prod (· ^ ·) := rfl
        _ = n := Nat.prod_factorization_pow_eq_self hn0
    have hφ_inj : Set.InjOn φ (((Finset.Icc 1 z).filter (fun n => radical n = r)) : Set ℕ) := by
      intro a ha b hb hab
      rw [← hprod_nat a ha, ← hprod_nat b hb]
      exact Finset.prod_congr rfl fun p _ => by rw [congrFun hab p]
    have hterm_eq : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r),
        (1 / (n : ℝ)) = ∏ p : P, (1 / (p.1 : ℝ)) ^ ((φ n p).1 + 1) := by
      intro n hn
      have hnat := hprod_nat n hn
      have h1 : ∏ p : P, (1 / (p.1 : ℝ)) ^ ((φ n p).1 + 1) =
          1 / ∏ p : P, ((p.1 ^ ((φ n p).1 + 1) : ℕ) : ℝ) := by
        simp_rw [one_div, inv_pow, Finset.prod_inv_distrib, Nat.cast_pow]
      rw [h1, ← Nat.cast_prod, hnat]
    have hstep1 :
        ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), (1 / (n : ℝ)) ≤
          ∑ g : P → Fin z, ∏ p : P, (1 / (p.1 : ℝ)) ^ ((g p).1 + 1) := by
      calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), (1 / (n : ℝ))
          = ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r),
              ∏ p : P, (1 / (p.1 : ℝ)) ^ ((φ n p).1 + 1) := Finset.sum_congr rfl hterm_eq
        _ = ∑ g ∈ ((Finset.Icc 1 z).filter (fun n => radical n = r)).image φ,
              ∏ p : P, (1 / (p.1 : ℝ)) ^ ((g p).1 + 1) :=
            (Finset.sum_image
              (f := fun g : P → Fin z => ∏ p : P, (1 / (p.1 : ℝ)) ^ ((g p).1 + 1))
              (fun a ha b hb hab => hφ_inj ha hb hab)).symm
        _ ≤ ∑ g : P → Fin z, ∏ p : P, (1 / (p.1 : ℝ)) ^ ((g p).1 + 1) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
    have hstep2 :
        ∏ p : P, ∑ e : Fin z, (1 / (p.1 : ℝ)) ^ (e.1 + 1) ≤
          ∏ p : P, (1 / ((p.1 - 1 : ℕ) : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
      have hsum_eq : ∑ e : Fin z, (1 / (p.1 : ℝ)) ^ (e.1 + 1) =
          ∑ e ∈ Finset.Icc 1 z, (1 / (p.1 : ℝ)) ^ e := by
        refine Finset.sum_bij (fun e _ => e.1 + 1) ?_ ?_ ?_ ?_
        · intro e _; rw [Finset.mem_Icc]; omega
        · intro a _ b _ hab; exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro e _; rfl
      rw [hsum_eq]
      exact geom_sum_ge_one_le (Nat.prime_of_mem_primeFactors p.2).two_le z
    have hstep3 : ∏ p : P, (1 / ((p.1 - 1 : ℕ) : ℝ)) = 1 / (r.totient : ℝ) := by
      rw [Finset.prod_coe_sort P (fun p => (1 / ((p - 1 : ℕ) : ℝ)))]
      rw [totient_of_squarefree hr_sqf, Nat.cast_prod]
      simp_rw [one_div, Finset.prod_inv_distrib]
      rfl
    linarith [hstep1, hexpand, hstep2, hstep3]
  have hpart :
      ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) =
        ∑ r ∈ sqfSet z, ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), (1 / (n : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  calc Real.log ((z + 1 : ℕ) : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) := log_succ_le_harmonic z
    _ = ∑ r ∈ sqfSet z, ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), (1 / (n : ℝ)) :=
        hpart
    _ ≤ ∑ r ∈ sqfSet z, (1 / (r.totient : ℝ)) := Finset.sum_le_sum hfiber

/-! ### Part 2: Elementary Selberg `Λ²`-Sieve for Primes in Short Intervals -/

/-- Selberg sieve weights `λ_d` for `d ∈ sqfSet z`. -/
private noncomputable def selbergLam (z d : ℕ) : ℝ :=
  ((μ d : ℤ) : ℝ) * (d : ℝ) / selbergG z *
    ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (1 / (r.totient : ℝ))

private lemma selbergLam_one {z : ℕ} (hz : 1 ≤ z) : selbergLam z 1 = 1 := by
  unfold selbergLam
  have hfilt : (sqfSet z).filter (fun r => 1 ∣ r) = sqfSet z := by
    ext r; simp
  rw [hfilt, ArithmeticFunction.moebius_apply_one]
  have hG : selbergG z ≠ 0 := (selbergG_pos hz).ne'
  unfold selbergG at hG ⊢
  push_cast
  field_simp [hG]

/-- Diagonalization identity: for every `r ∈ sqfSet z`,
`∑_{d ∈ sqfSet z, r ∣ d} λ_d / d = μ(r) / (φ(r) * G(z))`. -/
private lemma selbergLam_diag {z r : ℕ} (hr : r ∈ sqfSet z) :
    ∑ d ∈ (sqfSet z).filter (fun d => r ∣ d), selbergLam z d / (d : ℝ) =
      ((μ r : ℤ) : ℝ) / ((r.totient : ℝ) * selbergG z) := by
  rcases mem_sqfSet.mp hr with ⟨hr1, hrz, hr_sqf⟩
  have hterm : ∀ d ∈ (sqfSet z).filter (fun d => r ∣ d),
      selbergLam z d / (d : ℝ) =
        (1 / selbergG z) * ∑ s ∈ (sqfSet z).filter (fun s => d ∣ s),
          ((μ d : ℤ) : ℝ) * (1 / (s.totient : ℝ)) := by
    intro d hd
    have hd_mem := (Finset.mem_filter.mp hd).1
    have hd_pos : (d : ℝ) ≠ 0 := by
      have := (mem_sqfSet.mp hd_mem).1; positivity
    unfold selbergLam
    rw [mul_div_right_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp [hd_pos]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  -- Swap sums over `d` and `s`
  have hswap :
      ∑ d ∈ (sqfSet z).filter (fun d => r ∣ d),
        ∑ s ∈ (sqfSet z).filter (fun s => d ∣ s), ((μ d : ℤ) : ℝ) * (1 / (s.totient : ℝ)) =
      ∑ s ∈ (sqfSet z).filter (fun s => r ∣ s),
        (∑ d ∈ (sqfSet z).filter (fun d => r ∣ d ∧ d ∣ s), ((μ d : ℤ) : ℝ)) *
          (1 / (s.totient : ℝ)) := by
    have h1 : ∀ d ∈ (sqfSet z).filter (fun d => r ∣ d),
        ∑ s ∈ (sqfSet z).filter (fun s => d ∣ s), ((μ d : ℤ) : ℝ) * (1 / (s.totient : ℝ)) =
        ∑ s ∈ (sqfSet z).filter (fun s => r ∣ s),
          if d ∣ s then ((μ d : ℤ) : ℝ) * (1 / (s.totient : ℝ)) else 0 := by
      intro d hd
      have hrd : r ∣ d := (Finset.mem_filter.mp hd).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hs, hds⟩; exact ⟨⟨hs, hrd.trans hds⟩, hds⟩
      · intro ⟨⟨hs, _⟩, hds⟩; exact ⟨hs, hds⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    rw [← Finset.sum_filter (s := (sqfSet z).filter (fun d => r ∣ d))
      (p := fun d => d ∣ s) (f := fun d => ((μ d : ℤ) : ℝ) * (1 / (s.totient : ℝ)))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp only [Finset.mem_filter]; tauto
  rw [hswap]
  -- Evaluate inner Möbius sum for each `s ∈ sqfSet z` with `r ∣ s`
  have hinner : ∀ s ∈ (sqfSet z).filter (fun s => r ∣ s),
      (∑ d ∈ (sqfSet z).filter (fun d => r ∣ d ∧ d ∣ s), ((μ d : ℤ) : ℝ)) =
        if s = r then ((μ r : ℤ) : ℝ) else 0 := by
    intro s hs
    have hs_mem := (Finset.mem_filter.mp hs).1
    have hrs : r ∣ s := (Finset.mem_filter.mp hs).2
    rcases mem_sqfSet.mp hs_mem with ⟨hs1, hsz, hs_sqf⟩
    obtain ⟨m, hm_eq⟩ := hrs
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm_eq; omega
      · exact hpos
    have hcop : r.Coprime m := by
      rw [hm_eq] at hs_sqf
      exact (Nat.squarefree_mul_iff.mp hs_sqf).1
    -- Bijection `t ∈ m.divisors ↔ d = r * t ∈ (sqfSet z).filter (r ∣ d ∧ d ∣ s)`
    have hbij :
        ∑ d ∈ (sqfSet z).filter (fun d => r ∣ d ∧ d ∣ s), ((μ d : ℤ) : ℝ) =
          ∑ t ∈ m.divisors, ((μ (r * t) : ℤ) : ℝ) := by
      symm
      refine Finset.sum_bij (fun t _ => r * t) ?_ ?_ ?_ ?_
      · intro t ht
        have ht_dvd : t ∣ m := Nat.dvd_of_mem_divisors ht
        have ht_pos : 1 ≤ t := Nat.pos_of_dvd_of_pos ht_dvd hm_pos
        have hd_dvd_s : r * t ∣ s := by rw [hm_eq]; exact mul_dvd_mul_left r ht_dvd
        have hd_le : r * t ≤ z := (Nat.le_of_dvd (by omega) hd_dvd_s).trans hsz
        have hd_sqf : Squarefree (r * t) := hs_sqf.squarefree_of_dvd hd_dvd_s
        exact Finset.mem_filter.mpr
          ⟨mem_sqfSet.mpr ⟨by nlinarith, hd_le, hd_sqf⟩, dvd_mul_right r t, hd_dvd_s⟩
      · intro a _ b _ hab
        exact mul_left_cancel₀ (by omega : r ≠ 0) hab
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨_, hrd, hds⟩
        obtain ⟨t, rfl⟩ := hrd
        have htm : t ∣ m := by
          rw [hm_eq] at hds
          exact (mul_dvd_mul_iff_left (by omega : r ≠ 0)).mp hds
        exact ⟨t, Nat.mem_divisors.mpr ⟨htm, by omega⟩, rfl⟩
      · intro t _; rfl
    rw [hbij]
    have hmul : ∀ t ∈ m.divisors, ((μ (r * t) : ℤ) : ℝ) = ((μ r : ℤ) : ℝ) * ((μ t : ℤ) : ℝ) := by
      intro t ht
      have ht_cop : r.Coprime t := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ht_cop]
      push_cast; rfl
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    have hmoeb : (∑ t ∈ m.divisors, ((μ t : ℤ) : ℝ)) = if m = 1 then 1 else 0 := by
      have hz_eq := ArithmeticFunction.moebius_mul_coe_zeta
      have hval : ((μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m) =
          (1 : ArithmeticFunction ℤ) m := by rw [hz_eq]
      rw [ArithmeticFunction.mul_apply] at hval
      have hsum_z : ∑ t ∈ m.divisors, μ t = if m = 1 then 1 else 0 := by
        have hdiv : ∑ x ∈ m.divisorsAntidiagonal, μ x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
            ∑ t ∈ m.divisors, μ t := by
          rw [Nat.sum_divisorsAntidiagonal (f := fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hdiv_ne : m / t ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by
            have := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ht) hm_pos; omega,
            Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors ht)⟩
          simp [ArithmeticFunction.zeta_apply, hdiv_ne]
        rw [← hdiv, hval, ArithmeticFunction.one_apply]
      have hcast : (∑ t ∈ m.divisors, ((μ t : ℤ) : ℝ)) = ((∑ t ∈ m.divisors, μ t : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hcast, hsum_z]
      split_ifs <;> simp
    rw [hmoeb]
    have hsr : s = r ↔ m = 1 := by
      constructor
      · intro h
        rw [h] at hm_eq
        exact mul_left_cancel₀ (by omega : r ≠ 0) (by linarith : r * m = r * 1)
      · intro h; rw [h, mul_one] at hm_eq; exact hm_eq
    by_cases hm1 : m = 1
    · have hsr' : s = r := hsr.mpr hm1
      simp [hm1, hsr']
    · have hsr' : s ≠ r := fun h => hm1 (hsr.mp h)
      simp [hm1, hsr']
  have hsum_eq :
      ∑ s ∈ (sqfSet z).filter (fun s => r ∣ s),
        (∑ d ∈ (sqfSet z).filter (fun d => r ∣ d ∧ d ∣ s), ((μ d : ℤ) : ℝ)) *
          (1 / (s.totient : ℝ)) =
      ((μ r : ℤ) : ℝ) * (1 / (r.totient : ℝ)) := by
    have hcongr : ∀ s ∈ (sqfSet z).filter (fun s => r ∣ s),
        (∑ d ∈ (sqfSet z).filter (fun d => r ∣ d ∧ d ∣ s), ((μ d : ℤ) : ℝ)) *
          (1 / (s.totient : ℝ)) =
        if s = r then ((μ r : ℤ) : ℝ) * (1 / (r.totient : ℝ)) else 0 := by
      intro s hs
      rw [hinner s hs]
      split_ifs with h
      · subst h; rfl
      · ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    have hr_in : r ∈ (sqfSet z).filter (fun s => r ∣ s) :=
      Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩
    simp [hr_in]
  rw [hsum_eq]
  ring

/-- Selberg main-term quadratic form equals `1 / G(z)`. -/
private lemma selberg_main_term {z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
      selbergLam z d₁ * selbergLam z d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
      1 / selbergG z := by
  -- Express `1 / lcm(d₁, d₂) = (1/(d₁ d₂)) * ∑_{r ∈ sqfSet z, r ∣ d₁ ∧ r ∣ d₂} φ(r)`
  have hlcm_eq : ∀ d₁ ∈ sqfSet z, ∀ d₂ ∈ sqfSet z,
      selbergLam z d₁ * selbergLam z d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
        ∑ r ∈ sqfSet z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (r.totient : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
          else 0 := by
    intro d₁ hd₁ d₂ hd₂
    rcases mem_sqfSet.mp hd₁ with ⟨hd₁1, hd₁z, hd₁_sqf⟩
    rcases mem_sqfSet.mp hd₂ with ⟨hd₂1, hd₂z, hd₂_sqf⟩
    have hd₁_pos : (d₁ : ℝ) ≠ 0 := by positivity
    have hd₂_pos : (d₂ : ℝ) ≠ 0 := by positivity
    have hlcm_pos : ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ≠ 0 := by
      have : 0 < Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      positivity
    have hmul_eq : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    have hdiv_eq : (Nat.gcd d₁ d₂).divisors = (sqfSet z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
      ext r
      simp only [Nat.mem_divisors, Finset.mem_filter, mem_sqfSet, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hr1, hr2⟩, hgcd0⟩
        have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr1 (by omega)
        have hr_le : r ≤ z := (Nat.le_of_dvd (by omega) hr1).trans hd₁z
        have hr_sqf : Squarefree r := hd₁_sqf.squarefree_of_dvd hr1
        exact ⟨⟨hr_pos, hr_le, hr_sqf⟩, hr1, hr2⟩
      · rintro ⟨_, hr1, hr2⟩
        exact ⟨⟨hr1, hr2⟩, Nat.gcd_ne_zero_left (by omega)⟩
    have hgcd_sum : (Nat.gcd d₁ d₂ : ℝ) =
        ∑ r ∈ (sqfSet z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂), (r.totient : ℝ) := by
      rw [← hdiv_eq]
      exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul, ← hgcd_sum]
    have h1 : (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) = 1 / (Nat.lcm d₁ d₂ : ℝ) := by
      field_simp [hd₁_pos, hd₂_pos, hlcm_pos]
      linarith
    calc selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = (selbergLam z d₁ * selbergLam z d₂) * (1 / (Nat.lcm d₁ d₂ : ℝ)) := by ring
      _ = (selbergLam z d₁ * selbergLam z d₂) * ((Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
          rw [h1]
      _ = (Nat.gcd d₁ d₂ : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ)) := by
          ring
  calc ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
        selbergLam z d₁ * selbergLam z d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)
      = ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, ∑ r ∈ sqfSet z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (r.totient : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
          else 0 := by
        refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hlcm_eq d₁ hd₁ d₂ hd₂
    _ = ∑ r ∈ sqfSet z, (r.totient : ℝ) *
          (∑ d ∈ (sqfSet z).filter (fun d => r ∣ d), selbergLam z d / (d : ℝ)) ^ 2 := by
        -- Swap `r` to the outside
        have hswap1 :
            ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, ∑ r ∈ sqfSet z,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (r.totient : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
              else 0) =
            ∑ r ∈ sqfSet z, ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (r.totient : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
              else 0) := by
          calc ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, ∑ r ∈ sqfSet z, _
              = ∑ d₁ ∈ sqfSet z, ∑ r ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r ∈ sqfSet z, ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, _ := Finset.sum_comm
        rw [hswap1]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        have hinner : ∀ d₁ ∈ sqfSet z,
            ∑ d₂ ∈ sqfSet z,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (r.totient : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
              else 0) =
            if r ∣ d₁ then
              (r.totient : ℝ) * ((selbergLam z d₁ / (d₁ : ℝ)) *
                ∑ d₂ ∈ (sqfSet z).filter (fun d => r ∣ d), selbergLam z d₂ / (d₂ : ℝ))
            else 0 := by
          intro d₁ _
          by_cases h1 : r ∣ d₁
          · simp only [h1, true_and, ↓reduceIte]
            rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => by ring
          · simp [h1]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    _ = ∑ r ∈ sqfSet z, (r.totient : ℝ) *
          (((μ r : ℤ) : ℝ) / ((r.totient : ℝ) * selbergG z)) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => by rw [selbergLam_diag hr]
    _ = (1 / (selbergG z) ^ 2) * ∑ r ∈ sqfSet z, (1 / (r.totient : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rcases mem_sqfSet.mp hr with ⟨hr1, _, hr_sqf⟩
        have hphi_pos : (r.totient : ℝ) ≠ 0 := by
          have := Nat.totient_pos.mpr (by omega : 0 < r); positivity
        have hG_ne : selbergG z ≠ 0 := (selbergG_pos hz).ne'
        have hmu_sq : (((μ r : ℤ) : ℝ)) ^ 2 = 1 := by
          have hmu := ArithmeticFunction.moebius_apply_of_squarefree hr_sqf
          rw [hmu]
          have : (((-1 : ℤ) ^ ArithmeticFunction.cardFactors r : ℤ) : ℝ) ^ 2 = 1 := by
            push_cast
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          exact this
        rw [div_pow, mul_pow, hmu_sq]
        field_simp [hphi_pos, hG_ne]
    _ = 1 / selbergG z := by
        change (1 / (selbergG z) ^ 2) * selbergG z = 1 / selbergG z
        have hG_ne : selbergG z ≠ 0 := (selbergG_pos hz).ne'
        field_simp [hG_ne]

/-- For squarefree `d`, `d / φ(d) = ∑_{t ∈ d.divisors} 1 / φ(t)`. -/
private lemma div_totient_eq_sum_divisors {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (d.totient : ℝ) = ∑ t ∈ d.divisors, (1 / (t.totient : ℝ)) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hphi_pos : (d.totient : ℝ) ≠ 0 := by
    have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0); positivity
  rw [div_eq_iff hphi_pos, Finset.sum_mul]
  have hterm : ∀ t ∈ d.divisors, (1 / (t.totient : ℝ)) * (d.totient : ℝ) = ((d / t).totient : ℝ) := by
    intro t ht
    have htd : t ∣ d := Nat.dvd_of_mem_divisors ht
    have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htd (Nat.pos_of_ne_zero hd0)
    have ht_phi : (t.totient : ℝ) ≠ 0 := by
      have := Nat.totient_pos.mpr ht_pos; positivity
    have hcop : t.Coprime (d / t) := by
      have hd_eq : t * (d / t) = d := Nat.mul_div_cancel' htd
      rw [← hd_eq] at hd
      exact (Nat.squarefree_mul_iff.mp hd).1
    have hmul : d.totient = t.totient * (d / t).totient := by
      have hd_eq : t * (d / t) = d := Nat.mul_div_cancel' htd
      nth_rw 1 [← hd_eq]
      exact Nat.totient_mul hcop
    rw [hmul, Nat.cast_mul]
    field_simp [ht_phi]
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ t ∈ d.divisors, ((d / t).totient : ℝ) = ∑ s ∈ d.divisors, (s.totient : ℝ) := by
    refine Finset.sum_bij (fun t _ => d / t) ?_ ?_ ?_ ?_
    · intro t ht
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ht), hd0⟩
    · intro a ha b hb hab
      have ha_d := Nat.dvd_of_mem_divisors ha
      have hb_d := Nat.dvd_of_mem_divisors hb
      have ha0 : d / a ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨(Nat.pos_of_dvd_of_pos ha_d (Nat.pos_of_ne_zero hd0)).ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) ha_d⟩
      have h1 : a * (d / a) = b * (d / b) := by rw [Nat.mul_div_cancel' ha_d, Nat.mul_div_cancel' hb_d]
      rw [hab] at h1
      exact mul_right_cancel₀ (by rwa [← hab]) h1
    · intro s hs
      have hs_d := Nat.dvd_of_mem_divisors hs
      refine ⟨d / s, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hs_d, hd0⟩, ?_⟩
      exact Nat.div_div_self hs_d hd0
    · intro _ _; rfl
  rw [hbij]
  exact_mod_cast (Nat.sum_totient d).symm

/-- Universal bound on Selberg weights: `|λ_d| ≤ 1` for every `d ∈ sqfSet z`. -/
private lemma abs_selbergLam_le_one {z d : ℕ} (hd : d ∈ sqfSet z) :
    |selbergLam z d| ≤ 1 := by
  rcases mem_sqfSet.mp hd with ⟨hd1, hdz, hd_sqf⟩
  have hz : 1 ≤ z := hd1.trans hdz
  have hG_pos : 0 < selbergG z := selbergG_pos hz
  have hmu_abs : |((μ d : ℤ) : ℝ)| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sqf]
    have : |(((-1 : ℤ) ^ ArithmeticFunction.cardFactors d : ℤ) : ℝ)| = 1 := by
      push_cast; simp
    exact this
  have hsum_nonneg : 0 ≤ ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (1 / (r.totient : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have habs : |selbergLam z d| =
      (d : ℝ) / selbergG z * ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (1 / (r.totient : ℝ)) := by
    unfold selbergLam
    rw [abs_mul, abs_div, abs_mul, hmu_abs, one_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d),
      abs_of_pos hG_pos, abs_of_nonneg hsum_nonneg]
  rw [habs]
  -- Rewrite the sum over `r = d * m`
  let Mset := (sqfSet z).filter (fun m => d * m ≤ z ∧ m.Coprime d)
  have hsum_M :
      ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (1 / (r.totient : ℝ)) =
        (1 / (d.totient : ℝ)) * ∑ m ∈ Mset, (1 / (m.totient : ℝ)) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm_sqf, hdm_le, hcop⟩
      rcases mem_sqfSet.mp hm_sqf with ⟨hm1, _, hms⟩
      have hdm_sqf : Squarefree (d * m) := Nat.squarefree_mul_iff.mpr ⟨hcop.symm, hd_sqf, hms⟩
      exact Finset.mem_filter.mpr
        ⟨mem_sqfSet.mpr ⟨by nlinarith, hdm_le, hdm_sqf⟩, dvd_mul_right d m⟩
    · intro a _ b _ hab
      exact mul_left_cancel₀ (by omega : d ≠ 0) hab
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_mem, hdr⟩
      rcases mem_sqfSet.mp hr_mem with ⟨hr1, hrz, hr_sqf⟩
      obtain ⟨m, rfl⟩ := hdr
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hr1
        · exact hpos
      have hm_le : m ≤ z := (Nat.le_mul_of_pos_left m (by omega : 0 < d)).trans hrz
      have ⟨hcop, _, hms⟩ := Nat.squarefree_mul_iff.mp hr_sqf
      exact ⟨m, Finset.mem_filter.mpr ⟨mem_sqfSet.mpr ⟨hm1, hm_le, hms⟩, hrz, hcop.symm⟩, rfl⟩
    · intro m hm
      have hcop : d.Coprime m := (Finset.mem_filter.mp hm).2.2.symm
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring
  rw [hsum_M]
  have hprod_le_G :
      ((d : ℝ) / (d.totient : ℝ)) * ∑ m ∈ Mset, (1 / (m.totient : ℝ)) ≤ selbergG z := by
    rw [div_totient_eq_sum_divisors hd_sqf, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    -- Injection `(t, m) ↦ t * m` into `sqfSet z`
    let ψ : ℕ × ℕ → ℕ := fun x => x.1 * x.2
    have hψ_mem : ∀ x ∈ d.divisors ×ˢ Mset, ψ x ∈ sqfSet z := by
      intro x hx
      rcases Finset.mem_product.mp hx with ⟨ht, hm⟩
      have htd : x.1 ∣ d := Nat.dvd_of_mem_divisors ht
      have ht1 : 1 ≤ x.1 := Nat.pos_of_dvd_of_pos htd (by omega)
      have ht_le_d : x.1 ≤ d := Nat.le_of_dvd (by omega) htd
      have ht_sqf : Squarefree x.1 := hd_sqf.squarefree_of_dvd htd
      rcases Finset.mem_filter.mp hm with ⟨hm_mem, hdm_le, hm_cop⟩
      rcases mem_sqfSet.mp hm_mem with ⟨hm1, _, hm_sqf⟩
      have hcop_tm : x.1.Coprime x.2 := (hm_cop.coprime_dvd_right htd).symm
      have htm_sqf : Squarefree (x.1 * x.2) := Nat.squarefree_mul_iff.mpr ⟨hcop_tm, ht_sqf, hm_sqf⟩
      dsimp only [ψ]
      exact mem_sqfSet.mpr ⟨by nlinarith, (Nat.mul_le_mul_right x.2 ht_le_d).trans hdm_le, htm_sqf⟩
    have hψ_inj : ∀ x ∈ d.divisors ×ˢ Mset, ∀ y ∈ d.divisors ×ˢ Mset, ψ x = ψ y → x = y := by
      intro x hx y hy hxy
      rcases Finset.mem_product.mp hx with ⟨hxt, hxm⟩
      rcases Finset.mem_product.mp hy with ⟨hyt, hym⟩
      have hxt_d : x.1 ∣ d := Nat.dvd_of_mem_divisors hxt
      have hyt_d : y.1 ∣ d := Nat.dvd_of_mem_divisors hyt
      have hxm_cop : x.2.Coprime d := (Finset.mem_filter.mp hxm).2.2
      have hym_cop : y.2.Coprime d := (Finset.mem_filter.mp hym).2.2
      -- `gcd (t * m) d = t`
      have hgcd_x : Nat.gcd (x.1 * x.2) d = x.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel x.1 hxm_cop]
        exact Nat.gcd_eq_left hxt_d
      have hgcd_y : Nat.gcd (y.1 * y.2) d = y.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel y.1 hym_cop]
        exact Nat.gcd_eq_left hyt_d
      have h1 : x.1 = y.1 := by rw [← hgcd_x, ← hgcd_y]; exact congrArg (fun k => Nat.gcd k d) hxy
      have hx1_pos : x.1 ≠ 0 := (Nat.pos_of_dvd_of_pos hxt_d (by omega)).ne'
      have h2 : x.2 = y.2 := by
        dsimp only [ψ] at hxy
        rw [h1] at hxy
        exact mul_left_cancel₀ (by rwa [← h1]) hxy
      exact Prod.ext h1 h2
    have hterm_eq : ∀ x ∈ d.divisors ×ˢ Mset,
        (1 / (x.1.totient : ℝ)) * (1 / (x.2.totient : ℝ)) = 1 / ((ψ x).totient : ℝ) := by
      intro x hx
      rcases Finset.mem_product.mp hx with ⟨ht, hm⟩
      have htd : x.1 ∣ d := Nat.dvd_of_mem_divisors ht
      have hcop : x.1.Coprime x.2 := ((Finset.mem_filter.mp hm).2.2.coprime_dvd_right htd).symm
      dsimp only [ψ]
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring
    calc ∑ x ∈ d.divisors ×ˢ Mset, (1 / (x.1.totient : ℝ)) * (1 / (x.2.totient : ℝ))
        = ∑ x ∈ d.divisors ×ˢ Mset, 1 / ((ψ x).totient : ℝ) := Finset.sum_congr rfl hterm_eq
      _ = ∑ k ∈ (d.divisors ×ˢ Mset).image ψ, 1 / (k.totient : ℝ) :=
          (Finset.sum_image (f := fun k : ℕ => (1 / (k.totient : ℝ)))
            (fun a ha b hb hab => hψ_inj a ha b hb hab)).symm
      _ ≤ ∑ k ∈ sqfSet z, 1 / (k.totient : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          exact hψ_mem x hx
  have hrew : (d : ℝ) / selbergG z * ((1 / (d.totient : ℝ)) * ∑ m ∈ Mset, (1 / (m.totient : ℝ))) =
      ((d : ℝ) / (d.totient : ℝ) * ∑ m ∈ Mset, (1 / (m.totient : ℝ))) / selbergG z := by ring
  rw [hrew, div_le_one hG_pos]
  exact hprod_le_G

/-- Count of multiples of `L ≥ 1` in `(M, M + N]` is within `1` of `N / L`. -/
private lemma card_multiples_Ioc_sub_le (M N L : ℕ) (hL : 1 ≤ L) :
    |((((Finset.Ioc M (M + N)).filter (fun n => L ∣ n)).card : ℝ)) - (N : ℝ) / (L : ℝ)| ≤ 1 := by
  have hbij : ((Finset.Ioc M (M + N)).filter (fun n => L ∣ n)).card =
      (M + N) / L - M / L := by
    have hset : (Finset.Ioc M (M + N)).filter (fun n => L ∣ n) =
        (Finset.Ioc (M / L) ((M + N) / L)).image (fun k => L * k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hMn, hnMN⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · exact Nat.div_lt_of_lt_mul (by linarith)
        · exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_right L k⟩
        · have h1 := Nat.div_add_mod M L
          have h2 : M % L < L := Nat.mod_lt M (by omega)
          nlinarith
        · exact (Nat.le_div_iff_mul_le (by omega)).mp hk2 |> fun h => by linarith
    rw [hset, Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ (by omega : L ≠ 0) hab),
      Nat.card_Ioc]
  rw [hbij]
  have hmono : M / L ≤ (M + N) / L := Nat.div_le_div_right (Nat.le_add_right M N)
  rw [Nat.cast_sub hmono]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hM_lo : (M : ℝ) / (L : ℝ) - 1 < (M / L : ℕ) := by
    have h1 := Nat.div_add_mod M L
    have h2 : M % L < L := Nat.mod_lt M (by omega)
    have h1r : (L : ℝ) * (M / L : ℕ) + (M % L : ℕ) = (M : ℝ) := by exact_mod_cast h1
    have h2r : ((M % L : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast h2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hL_pos]
    nlinarith
  have hM_hi : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    exact_mod_cast Nat.div_mul_le_self M L
  have hMN_lo : ((M + N : ℕ) : ℝ) / (L : ℝ) - 1 < ((M + N) / L : ℕ) := by
    have h1 := Nat.div_add_mod (M + N) L
    have h2 : (M + N) % L < L := Nat.mod_lt (M + N) (by omega)
    have h1r : (L : ℝ) * ((M + N) / L : ℕ) + ((M + N) % L : ℕ) = ((M + N : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2r : (((M + N) % L : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast h2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hL_pos]
    nlinarith
  have hMN_hi : (((M + N) / L : ℕ) : ℝ) ≤ ((M + N : ℕ) : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    exact_mod_cast Nat.div_mul_le_self (M + N) L
  have hsplit : ((M + N : ℕ) : ℝ) / (L : ℝ) = (M : ℝ) / (L : ℝ) + (N : ℝ) / (L : ℝ) := by
    push_cast; ring
  rw [abs_le]
  constructor <;> linarith

/-- Elementary Selberg sieve upper bound on primes in `(M, M + N]`:
for any `z ≥ 1`, `|{p ∈ (M, M + N] : p.Prime}| ≤ N / log(z + 1) + z^2 + z`. -/
private lemma primes_in_Ioc_le_selberg (M N z : ℕ) (hz : 1 ≤ z) :
    (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤
      (N : ℝ) / Real.log ((z + 1 : ℕ) : ℝ) + (z : ℝ) ^ 2 + (z : ℝ) := by
  -- Split primes in `(M, M + N]` into `p ≤ z` (at most `z`) and `p > z`
  let P_all := (Finset.Ioc M (M + N)).filter Nat.Prime
  let P_small := P_all.filter (fun p => p ≤ z)
  let P_large := P_all.filter (fun p => z < p)
  have hcard_split : P_all.card = P_small.card + P_large.card := by
    have hunion : P_small ∪ P_large = P_all := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, P_small, P_large]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : p ≤ z
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    have hdisj : Disjoint P_small P_large := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsmall_le : (P_small.card : ℝ) ≤ (z : ℝ) := by
    have hsub : P_small ⊆ Finset.Icc 1 z := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_all, hp_le⟩
      have hp_prime := (Finset.mem_filter.mp hp_all).2
      exact Finset.mem_Icc.mpr ⟨hp_prime.pos, hp_le⟩
    have hle := (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 z).card ≤ z)
    exact_mod_cast hle
  -- For `p ∈ P_large`, the only `d ∈ sqfSet z` dividing `p` is `d = 1`, so `∑_{d|p} λ_d = 1`
  have hlarge_le :
      (P_large.card : ℝ) ≤
        ∑ n ∈ Finset.Ioc M (M + N), (∑ d ∈ (sqfSet z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 := by
    have h1 : (P_large.card : ℝ) =
        ∑ p ∈ P_large, (∑ d ∈ (sqfSet z).filter (fun d => d ∣ p), selbergLam z d) ^ 2 := by
      have heq : ∀ p ∈ P_large,
          (∑ d ∈ (sqfSet z).filter (fun d => d ∣ p), selbergLam z d) ^ 2 = 1 := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_all, hp_gt⟩
        have hp_prime := (Finset.mem_filter.mp hp_all).2
        have hfilt : (sqfSet z).filter (fun d => d ∣ p) = {1} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton, mem_sqfSet]
          constructor
          · rintro ⟨⟨_, hdz, _⟩, hdp⟩
            rcases hp_prime.eq_one_or_self_of_dvd d hdp with rfl | rfl
            · rfl
            · omega
          · rintro rfl
            exact ⟨⟨le_rfl, hz, squarefree_one⟩, one_dvd p⟩
        rw [hfilt, Finset.sum_singleton, selbergLam_one hz, one_pow]
      rw [Finset.sum_congr rfl heq]
      simp
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  -- Expand the squared sum
  have hexpand :
      ∑ n ∈ Finset.Ioc M (M + N), (∑ d ∈ (sqfSet z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 =
        ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
          selbergLam z d₁ * selbergLam z d₂ *
            (((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    have hinner : ∀ n ∈ Finset.Ioc M (M + N),
        (∑ d ∈ (sqfSet z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 =
          ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
            if Nat.lcm d₁ d₂ ∣ n then selbergLam z d₁ * selbergLam z d₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have h1 : ∀ d₁ ∈ (sqfSet z).filter (fun d => d ∣ n),
          ∑ d₂ ∈ (sqfSet z).filter (fun d => d ∣ n), selbergLam z d₁ * selbergLam z d₂ =
          ∑ d₂ ∈ sqfSet z, if d₂ ∣ n then selbergLam z d₁ * selbergLam z d₂ else 0 := by
        intro d₁ _
        rw [← Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases hd₁ : d₁ ∣ n
      · simp only [hd₁, ↓reduceIte]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        simp [Nat.lcm_dvd_iff, hd₁]
      · simp only [hd₁, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        simp [Nat.lcm_dvd_iff, hd₁]
    rw [Finset.sum_congr rfl hinner]
    -- Swap `n` inside `d₁, d₂`
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bound main term + error term
  have hmain_err :
      ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
        selbergLam z d₁ * selbergLam z d₂ *
          (((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) ≤
        (N : ℝ) / selbergG z + (z : ℝ) ^ 2 := by
    have hsplit :
        ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
          selbergLam z d₁ * selbergLam z d₂ *
            (((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) =
        (N : ℝ) * (∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
            selbergLam z d₁ * selbergLam z d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) +
        ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
          selbergLam z d₁ * selbergLam z d₂ *
            ((((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hsplit, selberg_main_term hz]
    have herr :
        ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
          selbergLam z d₁ * selbergLam z d₂ *
            ((((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) ≤ (z : ℝ) ^ 2 := by
      have hterm_le : ∀ d₁ ∈ sqfSet z, ∀ d₂ ∈ sqfSet z,
          selbergLam z d₁ * selbergLam z d₂ *
            ((((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) ≤ 1 := by
        intro d₁ hd₁ d₂ hd₂
        have hd₁_pos := (mem_sqfSet.mp hd₁).1
        have hd₂_pos := (mem_sqfSet.mp hd₂).1
        have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ :=
          Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        have h1 := abs_selbergLam_le_one hd₁
        have h2 := abs_selbergLam_le_one hd₂
        have h3 := card_multiples_Ioc_sub_le M N (Nat.lcm d₁ d₂) hlcm_pos
        have habs_le : |selbergLam z d₁ * selbergLam z d₂ *
            ((((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))| ≤ 1 := by
          rw [abs_mul, abs_mul]
          have h12 : |selbergLam z d₁| * |selbergLam z d₂| ≤ 1 := by
            nlinarith [abs_nonneg (selbergLam z d₁), abs_nonneg (selbergLam z d₂)]
          have h12_nn : 0 ≤ |selbergLam z d₁| * |selbergLam z d₂| := by positivity
          nlinarith [abs_nonneg ((((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
            (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))]
        exact le_trans (le_abs_self _) habs_le
      calc ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, _
          ≤ ∑ _d₁ ∈ sqfSet z, ∑ _d₂ ∈ sqfSet z, (1 : ℝ) :=
            Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hterm_le d₁ hd₁ d₂ hd₂
        _ = ((sqfSet z).card : ℝ) ^ 2 := by simp [sq]
        _ ≤ (z : ℝ) ^ 2 := by
            have hcard : (sqfSet z).card ≤ z := by
              have hsub : sqfSet z ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
              exact (Finset.card_le_card hsub).trans (by simp)
            have hcard_r : ((sqfSet z).card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hcard
            nlinarith
    have hmain_rew : (N : ℝ) * (1 / selbergG z) = (N : ℝ) / selbergG z := by ring
    linarith
  have hlog_pos : 0 < Real.log ((z + 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hz
    linarith
  have hG_div : (N : ℝ) / selbergG z ≤ (N : ℝ) / Real.log ((z + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hlog_pos (log_succ_le_selbergG hz)
  have hcard_cast : (P_all.card : ℝ) = (P_small.card : ℝ) + (P_large.card : ℝ) := by
    exact_mod_cast hcard_split
  linarith

/-- Dyadic prime-count bound for `j ≥ 12`:
`|{p ∈ (M, M + 2^j] : p.Prime}| ≤ 10 * 2^j / j`. -/
private lemma primes_in_dyadic_Ioc_le (M j : ℕ) (hj : 12 ≤ j) :
    (((Finset.Ioc M (M + 2 ^ j)).filter Nat.Prime).card : ℝ) ≤
      10 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
  let z : ℕ := 2 ^ (j / 3)
  have hz1 : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  have hsel := primes_in_Ioc_le_selberg M (2 ^ j) z hz1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hj_div3 : 4 ≤ j / 3 := by omega
  have hlogz : (j : ℝ) / 8 ≤ Real.log ((z + 1 : ℕ) : ℝ) := by
    have hz_lt : (z : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ z
    have hlog_mono : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hz1) hz_lt
    have hlog_pow : Real.log (z : ℝ) = ((j / 3 : ℕ) : ℝ) * Real.log 2 := by
      simp [z, Nat.cast_pow, Real.log_pow]
    have hdiv3 : (j : ℝ) / 4 ≤ ((j / 3 : ℕ) : ℝ) := by
      have : j ≤ 4 * (j / 3) := by omega
      have h' : (j : ℝ) ≤ 4 * ((j / 3 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hterm1 : ((2 ^ j : ℕ) : ℝ) / Real.log ((z + 1 : ℕ) : ℝ) ≤
      8 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
    calc ((2 ^ j : ℕ) : ℝ) / Real.log ((z + 1 : ℕ) : ℝ)
        ≤ ((2 ^ j : ℕ) : ℝ) / ((j : ℝ) / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogz
      _ = 8 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by ring
  -- Bound `z^2 + z ≤ 2 * 2^j / j` for `j ≥ 12`
  have hpow_ge : j ≤ 2 ^ (j - 2 * (j / 3)) := by
    have hexp : j / 3 ≤ j - 2 * (j / 3) := by omega
    have h1 : 2 ^ (j / 3) ≤ 2 ^ (j - 2 * (j / 3)) := Nat.pow_le_pow_right (by omega) hexp
    -- Prove `3 * m + 2 ≤ 2 ^ m` for `m ≥ 4`
    have hlin : ∀ m : ℕ, 4 ≤ m → 3 * m + 2 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
    have h2 := hlin (j / 3) hj_div3
    omega
  have hterm2 : (z : ℝ) ^ 2 + (z : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
    have hz_le : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      nlinarith
    have hz2_mul : (z : ℝ) ^ 2 * (j : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
      have hnat : z ^ 2 * j ≤ 2 ^ j := by
        have hz2 : z ^ 2 = 2 ^ (2 * (j / 3)) := by
          dsimp only [z]; rw [← pow_mul, mul_comm]
        rw [hz2]
        calc 2 ^ (2 * (j / 3)) * j
            ≤ 2 ^ (2 * (j / 3)) * 2 ^ (j - 2 * (j / 3)) := Nat.mul_le_mul_left _ hpow_ge
          _ = 2 ^ (2 * (j / 3) + (j - 2 * (j / 3))) := (pow_add 2 _ _).symm
          _ = 2 ^ j := by congr 1; omega
      exact_mod_cast hnat
    have hz2_le : (z : ℝ) ^ 2 ≤ ((2 ^ j : ℕ) : ℝ) / (j : ℝ) :=
      (le_div_iff₀ hj_pos).mpr hz2_mul
    have h2eq : 2 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) =
        ((2 ^ j : ℕ) : ℝ) / (j : ℝ) + ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by ring
    linarith
  have h10eq : 10 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) =
      8 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) + 2 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by ring
  linarith

/-! ### Part 3: Main Theorem `erdos_950.variants.weaker_pi_implies_f` -/

/-- Prime counting difference dominates primes in `(y, n)` when `y ≤ n`. -/
private lemma card_primes_Ioo_le_pi_sub {n y : ℕ} (hyn : y ≤ n) :
    (((Finset.range n).filter (fun p => Nat.Prime p ∧ y < p)).card : ℝ) ≤
      (π n : ℝ) - (π y : ℝ) := by
  have hsub : (Finset.range n).filter (fun p => Nat.Prime p ∧ y < p) ⊆
      (Finset.range (n + 1)).filter Nat.Prime \ (Finset.range (y + 1)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_rng, hp_pr, hp_gt⟩
    rw [Finset.mem_range] at hp_rng
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨by omega, hp_pr⟩, fun h => by omega⟩
  have hpi_eq : ∀ m : ℕ, π m = ((Finset.range (m + 1)).filter Nat.Prime).card := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub_y : (Finset.range (y + 1)).filter Nat.Prime ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_r, hp_p⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hp_r; omega), hp_p⟩
  have hle : ((Finset.range n).filter (fun p => Nat.Prime p ∧ y < p)).card ≤ π n - π y := by
    rw [hpi_eq n, hpi_eq y, ← Finset.card_sdiff_of_subset hsub_y]
    exact Finset.card_le_card hsub
  have hpi_mono : π y ≤ π n := Nat.monotone_primeCounting hyn
  have hcast : ((π n - π y : ℕ) : ℝ) = (π n : ℝ) - (π y : ℝ) := Nat.cast_sub hpi_mono
  rw [← hcast]
  exact_mod_cast hle

end Proof

/--
He notes that if $\pi(x)< \pi(y)+O\left(\frac{x-y}{\log x}\right)$ for all $y<x-(\log x)^C$ for
some constant $C>0$ then $f(n)\ll \log\log\log n$.
-/
theorem erdos_950.variants.weaker_pi_implies_f
    (h : ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (y : ℝ) < x - (Real.log x) ^ C →
      (π x : ℝ) < (π y : ℝ) + K * ((x - y : ℝ) / Real.log x)) :
    f =O[atTop] fun n : ℕ ↦ Real.log (Real.log (Real.log n)) := by
  rcases h with ⟨C, hC, K, hK, hpi_ev⟩
  rw [Filter.eventually_atTop] at hpi_ev
  rcases hpi_ev with ⟨X₀, hpi⟩
  -- Choose threshold `N₀` large enough for all log/power inequalities
  let N₁ : ℕ := Nat.ceil ((2 * C) ^ (2 * C)) + 1
  let N₂ : ℕ := Nat.ceil (Real.exp (Real.exp (Real.exp 2))) + 1
  let N₃ : ℕ := Nat.ceil (Real.exp ((2 : ℝ) ^ (1 / C))) + 1
  let N₀ : ℕ := max (max X₀ 100) (max N₁ (max N₂ N₃))
  -- Explicit big-O constant
  let Bconst : ℝ := 4106 + 10 * Real.log (16 + 2 * (C + 1)) + 6 * K + 10
  rw [Asymptotics.isBigO_iff]
  refine ⟨Bconst, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_X₀ : X₀ ≤ n := ((le_max_left X₀ 100).trans (le_max_left _ _)).trans hn
  have hn_100 : 100 ≤ n := ((le_max_right X₀ 100).trans (le_max_left _ _)).trans hn
  have hn_N₁ : N₁ ≤ n := ((le_max_left N₁ _).trans (le_max_right _ _)).trans hn
  have hn_N₂ : N₂ ≤ n := (((le_max_left N₂ N₃).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn_N₃ : N₃ ≤ n := (((le_max_right N₂ N₃).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Iterated log lower bounds: `log (log (log n)) ≥ 2`
  have hn_ge_exp3 : Real.exp (Real.exp (Real.exp 2)) ≤ (n : ℝ) := by
    have hceil : Real.exp (Real.exp (Real.exp 2)) ≤ (Nat.ceil (Real.exp (Real.exp (Real.exp 2))) : ℝ) :=
      Nat.le_ceil _
    have hle : (Nat.ceil (Real.exp (Real.exp (Real.exp 2))) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hn_N₂
    linarith
  have hlogn_ge_exp2 : Real.exp (Real.exp 2) ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hn_ge_exp3
    rwa [Real.log_exp] at this
  have hlog2n_ge_exp2 : Real.exp 2 ≤ Real.log (Real.log (n : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlogn_ge_exp2
    rwa [Real.log_exp] at this
  have hlog3n_ge_2 : (2 : ℝ) ≤ Real.log (Real.log (Real.log (n : ℝ))) := by
    have := Real.log_le_log (Real.exp_pos 2) hlog2n_ge_exp2
    rwa [Real.log_exp] at this
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogn_ge_exp2
  have hlog2n_ge_2 : (2 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith
  -- `(log n)^C ≥ 2`
  have hlogC_ge_2 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ C := by
    have h1 : Real.exp ((2 : ℝ) ^ (1 / C)) ≤ (n : ℝ) := by
      have hceil : Real.exp ((2 : ℝ) ^ (1 / C)) ≤ (Nat.ceil (Real.exp ((2 : ℝ) ^ (1 / C))) : ℝ) :=
        Nat.le_ceil _
      have hle : (Nat.ceil (Real.exp ((2 : ℝ) ^ (1 / C))) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hn_N₃
      linarith
    have h2 : (2 : ℝ) ^ (1 / C) ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have h3 : ((2 : ℝ) ^ (1 / C)) ^ C ≤ (Real.log (n : ℝ)) ^ C :=
      Real.rpow_le_rpow (by positivity) h2 hC.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hC.ne', Real.rpow_one] at h3
    exact h3
  -- `(log n)^C < n` via `log n = 2C * log(n^(1/(2C))) ≤ 2C * n^(1/(2C))`
  have hlogC_lt_n : (Real.log (n : ℝ)) ^ C < (n : ℝ) := by
    have h2C_pos : 0 < 2 * C := by linarith
    have hlog_le : Real.log (n : ℝ) ≤ (2 * C) * (n : ℝ) ^ (1 / (2 * C)) := by
      have hu_pos : 0 < (n : ℝ) ^ (1 / (2 * C)) := Real.rpow_pos_of_pos hn_pos _
      have h1 : Real.log ((n : ℝ) ^ (1 / (2 * C))) ≤ (n : ℝ) ^ (1 / (2 * C)) := by
        linarith [Real.log_le_sub_one_of_pos hu_pos]
      rw [Real.log_rpow hn_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h2C_pos.le
      have h3 : 2 * C * (1 / (2 * C) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
        field_simp [h2C_pos.ne']
      linarith
    have hrpow_le : (Real.log (n : ℝ)) ^ C ≤ ((2 * C) * (n : ℝ) ^ (1 / (2 * C))) ^ C :=
      Real.rpow_le_rpow hlogn_pos.le hlog_le hC.le
    rw [Real.mul_rpow h2C_pos.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le] at hrpow_le
    have hexp_eq : 1 / (2 * C) * C = (1 / 2 : ℝ) := by field_simp [hC.ne']
    rw [hexp_eq] at hrpow_le
    have hN1_lt : (2 * C) ^ (2 * C) < (n : ℝ) := by
      have hceil : (2 * C) ^ (2 * C) ≤ (Nat.ceil ((2 * C) ^ (2 * C)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil ((2 * C) ^ (2 * C)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_N₁
      linarith
    have hsqrt_lt : (2 * C) ^ C < (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : ((2 * C) ^ (2 * C)) ^ (1 / 2 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hN1_lt (by norm_num)
      rw [← Real.rpow_mul h2C_pos.le] at h1
      have : 2 * C * (1 / 2 : ℝ) = C := by ring
      rwa [this] at h1
    have hmul_lt : (2 * C) ^ C * (n : ℝ) ^ (1 / 2 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_right hsqrt_lt (Real.rpow_pos_of_pos hn_pos _)
    have hsq_eq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    linarith
  -- Define cutoff `L` and dyadic index `J₀`
  let L : ℕ := Nat.ceil ((Real.log (n : ℝ)) ^ C) + 1
  have hL_gt : (Real.log (n : ℝ)) ^ C < (L : ℝ) := by
    have hceil : (Real.log (n : ℝ)) ^ C ≤ (Nat.ceil ((Real.log (n : ℝ)) ^ C) : ℝ) := Nat.le_ceil _
    have hcast : (L : ℝ) = (Nat.ceil ((Real.log (n : ℝ)) ^ C) : ℝ) + 1 := by simp [L]
    linarith
  have hL_le : (L : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ C := by
    have hceil : (Nat.ceil ((Real.log (n : ℝ)) ^ C) : ℝ) < (Real.log (n : ℝ)) ^ C + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hcast : (L : ℝ) = (Nat.ceil ((Real.log (n : ℝ)) ^ C) : ℝ) + 1 := by simp [L]
    linarith
  let J₀ : ℕ := max 12 (Nat.log 2 L + 1)
  have hJ₀_ge12 : 12 ≤ J₀ := le_max_left _ _
  have hL_lt_2J₀ : L < 2 ^ J₀ := by
    have h1 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
    exact h1.trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  -- Split `S = (Finset.range n).filter Prime` into 3 parts:
  -- `S1`: `n - p < 2^12`
  -- `S2`: `2^12 ≤ n - p < 2^J₀`
  -- `S3`: `2^J₀ ≤ n - p`
  let S := (Finset.range n).filter Prime
  let S1 := S.filter (fun p => n - p < 2 ^ 12)
  let S2 := S.filter (fun p => 2 ^ 12 ≤ n - p ∧ n - p < 2 ^ J₀)
  let S3 := S.filter (fun p => 2 ^ J₀ ≤ n - p)
  have hS_split :
      f n = (∑ p ∈ S1, (1 : ℝ) / (n - p : ℝ)) +
            (∑ p ∈ S2, (1 : ℝ) / (n - p : ℝ)) +
            (∑ p ∈ S3, (1 : ℝ) / (n - p : ℝ)) := by
    unfold f
    have h12_disj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have := (Finset.mem_filter.mp hp1).2; have := (Finset.mem_filter.mp hp2).2; omega
    have h123_disj : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; intro p hp12 hp3
      have h3 := (Finset.mem_filter.mp hp3).2
      rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · have h1 := (Finset.mem_filter.mp hp1).2
        have hpow : 2 ^ 12 ≤ 2 ^ J₀ := Nat.pow_le_pow_right (by omega) hJ₀_ge12
        omega
      · have h2 := (Finset.mem_filter.mp hp2).2; omega
    have hunion : (S1 ∪ S2) ∪ S3 = S := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, S1, S2, S3]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : n - p < 2 ^ 12
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · by_cases h2 : n - p < 2 ^ J₀
          · exact Or.inl (Or.inr ⟨h, by omega, h2⟩)
          · exact Or.inr ⟨h, by omega⟩
    change ∑ p ∈ S, (1 : ℝ) / (n - p : ℝ) = _
    rw [← hunion, Finset.sum_union h123_disj, Finset.sum_union h12_disj]
  -- Bound Part (A): `S1` has at most `4096` elements, each term `≤ 1`
  have hS1_le : ∑ p ∈ S1, (1 : ℝ) / (n - p : ℝ) ≤ 4096 := by
    have hterm : ∀ p ∈ S1, (1 : ℝ) / (n - p : ℝ) ≤ 1 := by
      intro p hp
      have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hdiff : (1 : ℝ) ≤ (n : ℝ) - (p : ℝ) := by
        have : (p : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hp_lt
        linarith
      exact div_le_one_of_le₀ hdiff (by linarith)
    have hcard : S1.card ≤ 4096 := by
      have hsub : S1 ⊆ Finset.Ico (n - 4096) n := by
        intro p hp
        have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hgap : n - p < 4096 := by simpa using (Finset.mem_filter.mp hp).2
        exact Finset.mem_Ico.mpr ⟨by omega, hp_lt⟩
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    calc ∑ p ∈ S1, (1 : ℝ) / (n - p : ℝ)
        ≤ ∑ _p ∈ S1, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (S1.card : ℝ) := by simp
      _ ≤ 4096 := by exact_mod_cast hcard
  -- Bound Part (B): `S2` via Selberg dyadic blocks `j ∈ Ico 12 J₀`
  have hS2_le : ∑ p ∈ S2, (1 : ℝ) / (n - p : ℝ) ≤
      10 * (1 + Real.log (16 + 2 * (C + 1)) + Real.log (Real.log (Real.log (n : ℝ)))) := by
    have hmap : ∀ p ∈ S2, Nat.log 2 (n - p) ∈ Finset.Ico 12 J₀ := by
      intro p hp
      have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_Ico]
      constructor
      · exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hlo
      · exact (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hhi
    have hfib :
        ∑ p ∈ S2, (1 : ℝ) / (n - p : ℝ) =
          ∑ j ∈ Finset.Ico 12 J₀,
            ∑ p ∈ S2.filter (fun p => Nat.log 2 (n - p) = j), (1 : ℝ) / (n - p : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    have hblock : ∀ j ∈ Finset.Ico 12 J₀,
        ∑ p ∈ S2.filter (fun p => Nat.log 2 (n - p) = j), (1 : ℝ) / (n - p : ℝ) ≤
          10 / (j : ℝ) := by
      intro j hj
      have hj12 : 12 ≤ j := (Finset.mem_Ico.mp hj).1
      have hterm : ∀ p ∈ S2.filter (fun p => Nat.log 2 (n - p) = j),
          (1 : ℝ) / (n - p : ℝ) ≤ 1 / ((2 ^ j : ℕ) : ℝ) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS2, hlog_eq⟩
        have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpS2).1).1
        have hgap_ge : 2 ^ j ≤ n - p := by
          rw [← hlog_eq]
          exact Nat.pow_log_le_self 2 (by omega)
        have hgap_r : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) - (p : ℝ) := by
          have : (p : ℝ) + ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : p + 2 ^ j ≤ n)
          linarith
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hgap_r
      have hsub : S2.filter (fun p => Nat.log 2 (n - p) = j) ⊆
          (Finset.Ioc (n - 2 ^ (j + 1)) (n - 2 ^ (j + 1) + 2 ^ j)).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS2, hlog_eq⟩
        have hpS := (Finset.mem_filter.mp hpS2).1
        have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hpS).1
        have hp_pr : Nat.Prime p := Nat.prime_iff.mpr (Finset.mem_filter.mp hpS).2
        have hgap_ge : 2 ^ j ≤ n - p := by
          rw [← hlog_eq]; exact Nat.pow_log_le_self 2 (by omega)
        have hgap_lt : n - p < 2 ^ (j + 1) := by
          rw [← hlog_eq]; exact Nat.lt_pow_succ_log_self (by omega) (n - p)
        have hpow_eq : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
        rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by have := hp_pr.pos; omega, by omega⟩, hp_pr⟩
      have hcard_le := (Finset.card_le_card hsub)
      have hsel := primes_in_dyadic_Ioc_le (n - 2 ^ (j + 1)) j hj12
      calc ∑ p ∈ S2.filter (fun p => Nat.log 2 (n - p) = j), (1 : ℝ) / (n - p : ℝ)
          ≤ ∑ _p ∈ S2.filter (fun p => Nat.log 2 (n - p) = j), (1 / ((2 ^ j : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((S2.filter (fun p => Nat.log 2 (n - p) = j)).card : ℝ) * (1 / ((2 ^ j : ℕ) : ℝ)) := by
            simp [mul_comm]
        _ ≤ (((Finset.Ioc (n - 2 ^ (j + 1)) (n - 2 ^ (j + 1) + 2 ^ j)).filter Nat.Prime).card : ℝ) *
              (1 / ((2 ^ j : ℕ) : ℝ)) := by
            gcongr
        _ ≤ (10 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ)) * (1 / ((2 ^ j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hsel (by positivity)
        _ = 10 / (j : ℝ) := by
            have h2pos : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [h2pos]
    have hsum_harm : ∑ j ∈ Finset.Ico 12 J₀, (10 / (j : ℝ)) ≤ 10 * (1 + Real.log (J₀ : ℝ)) := by
      have h1 : ∑ j ∈ Finset.Ico 12 J₀, (10 / (j : ℝ)) = 10 * ∑ j ∈ Finset.Ico 12 J₀, (1 / (j : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      have hsub : Finset.Ico 12 J₀ ⊆ Finset.Icc 1 J₀ := by
        intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (1 / (j : ℝ)))
        hsub (fun _ _ _ => by positivity)
      have h3 := harmonic_le_one_add_log (by omega : 1 ≤ J₀)
      linarith
    -- Upper bound `J₀ ≤ (16 + 2 * (C + 1)) * log (log n)`
    have hJ₀_le : (J₀ : ℝ) ≤ (16 + 2 * (C + 1)) * Real.log (Real.log (n : ℝ)) := by
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hnatlog_le : (Nat.log 2 L : ℝ) ≤ 2 * Real.log (L : ℝ) := by
        have hpow : (2 : ℝ) ^ Nat.log 2 L ≤ (L : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by positivity : L ≠ 0)
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hlog
        nlinarith
      have hlogL_le : Real.log (L : ℝ) ≤ (C + 1) * Real.log (Real.log (n : ℝ)) := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (L : ℝ)) hL_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hlogn_pos] at h1
        have hlog2_le : Real.log 2 ≤ 1 := by
          have := Real.exp_one_gt_d9
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith
          have := Real.log_le_log (by norm_num) h2e
          rwa [Real.log_exp] at this
        nlinarith
      have hJ₀_bound : (J₀ : ℝ) ≤ 12 + (Nat.log 2 L : ℝ) + 1 := by
        have hnat : J₀ ≤ 12 + (Nat.log 2 L + 1) := by
          dsimp only [J₀]; omega
        have hcast : (J₀ : ℝ) ≤ ((12 + (Nat.log 2 L + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      nlinarith
    have hlogJ₀_le : Real.log (J₀ : ℝ) ≤
        Real.log (16 + 2 * (C + 1)) + Real.log (Real.log (Real.log (n : ℝ))) := by
      have hJ₀_pos : (0 : ℝ) < (J₀ : ℝ) := by exact_mod_cast (by omega : 0 < J₀)
      have h1 := Real.log_le_log hJ₀_pos hJ₀_le
      rw [Real.log_mul (by linarith) (by linarith)] at h1
      exact h1
    have hsum_le : ∑ p ∈ S2, (1 : ℝ) / (n - p : ℝ) ≤ ∑ j ∈ Finset.Ico 12 J₀, (10 / (j : ℝ)) := by
      rw [hfib]
      exact Finset.sum_le_sum hblock
    linarith
  -- Bound Part (C): `S3` via hypothesis `hpi` on dyadic blocks `k ∈ range (Nat.log 2 n + 1)`
  have hS3_le : ∑ p ∈ S3, (1 : ℝ) / (n - p : ℝ) ≤ 6 * K := by
    let Kmax : ℕ := Nat.log 2 n + 1
    have hmap : ∀ p ∈ S3, Nat.log 2 ((n - p) / 2 ^ J₀) ∈ Finset.range Kmax := by
      intro p hp
      have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      rw [Finset.mem_range]
      have hdiv_le : (n - p) / 2 ^ J₀ ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le n p)
      exact (Nat.log_mono_right hdiv_le).trans_lt (Nat.lt_succ_self _)
    have hfib :
        ∑ p ∈ S3, (1 : ℝ) / (n - p : ℝ) =
          ∑ k ∈ Finset.range Kmax,
            ∑ p ∈ S3.filter (fun p => Nat.log 2 ((n - p) / 2 ^ J₀) = k), (1 : ℝ) / (n - p : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    have hblock : ∀ k ∈ Finset.range Kmax,
        ∑ p ∈ S3.filter (fun p => Nat.log 2 ((n - p) / 2 ^ J₀) = k), (1 : ℝ) / (n - p : ℝ) ≤
          2 * K / Real.log (n : ℝ) := by
      intro k _
      let blk := S3.filter (fun p => Nat.log 2 ((n - p) / 2 ^ J₀) = k)
      let y : ℕ := n - 2 ^ (k + 1) * 2 ^ J₀
      have hterm : ∀ p ∈ blk, (1 : ℝ) / (n - p : ℝ) ≤ 1 / ((2 ^ k * 2 ^ J₀ : ℕ) : ℝ) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS3, hlog_eq⟩
        have hgap_ge_J₀ : 2 ^ J₀ ≤ n - p := (Finset.mem_filter.mp hpS3).2
        have hdiv_pos : 1 ≤ (n - p) / 2 ^ J₀ :=
          Nat.div_pos hgap_ge_J₀ (Nat.pow_pos (by omega))
        have h2k_le : 2 ^ k ≤ (n - p) / 2 ^ J₀ := by
          rw [← hlog_eq]; exact Nat.pow_log_le_self 2 (by omega)
        have hmul_le : 2 ^ k * 2 ^ J₀ ≤ n - p :=
          (Nat.mul_le_mul_right (2 ^ J₀) h2k_le).trans (Nat.div_mul_le_self (n - p) (2 ^ J₀))
        have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpS3).1).1
        have hgap_r : ((2 ^ k * 2 ^ J₀ : ℕ) : ℝ) ≤ (n : ℝ) - (p : ℝ) := by
          have : (p : ℝ) + ((2 ^ k * 2 ^ J₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : p + 2 ^ k * 2 ^ J₀ ≤ n)
          linarith
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hgap_r
      have hsub : blk ⊆ (Finset.range n).filter (fun p => Nat.Prime p ∧ y < p) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS3, hlog_eq⟩
        have hpS := (Finset.mem_filter.mp hpS3).1
        have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hpS).1
        have hp_pr : Nat.Prime p := Nat.prime_iff.mpr (Finset.mem_filter.mp hpS).2
        have hdiv_lt : (n - p) / 2 ^ J₀ < 2 ^ (k + 1) := by
          rw [← hlog_eq]; exact Nat.lt_pow_succ_log_self (by omega) _
        have hgap_lt : n - p < 2 ^ (k + 1) * 2 ^ J₀ := by
          have h1 := Nat.div_add_mod (n - p) (2 ^ J₀)
          have h2 : (n - p) % 2 ^ J₀ < 2 ^ J₀ := Nat.mod_lt _ (Nat.pow_pos (by omega))
          have h3 : (n - p) / 2 ^ J₀ + 1 ≤ 2 ^ (k + 1) := hdiv_lt
          nlinarith
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hp_lt, hp_pr, by have := hp_pr.pos; omega⟩
      have hy_le_n : y ≤ n := Nat.sub_le _ _
      have hy_lt : (y : ℝ) < (n : ℝ) - (Real.log (n : ℝ)) ^ C := by
        by_cases hle : 2 ^ (k + 1) * 2 ^ J₀ ≤ n
        · have hy_cast : (y : ℝ) = (n : ℝ) - ((2 ^ (k + 1) * 2 ^ J₀ : ℕ) : ℝ) :=
            Nat.cast_sub hle
          have hL_le_step : (L : ℝ) ≤ ((2 ^ (k + 1) * 2 ^ J₀ : ℕ) : ℝ) := by
            have hnat : L ≤ 2 ^ (k + 1) * 2 ^ J₀ :=
              hL_lt_2J₀.le.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
            exact_mod_cast hnat
          linarith
        · have hy0 : y = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [hy0, Nat.cast_zero]
          linarith
      have hpi_bound := hpi n hn_X₀ y hy_lt
      have hny_le : (n : ℝ) - (y : ℝ) ≤ ((2 ^ (k + 1) * 2 ^ J₀ : ℕ) : ℝ) := by
        have hnat : n - y ≤ 2 ^ (k + 1) * 2 ^ J₀ := by dsimp only [y]; omega
        have hcast : ((n - y : ℕ) : ℝ) = (n : ℝ) - (y : ℝ) := Nat.cast_sub hy_le_n
        rw [← hcast]
        exact_mod_cast hnat
      have hcard_le : (blk.card : ℝ) ≤ K * (((2 ^ (k + 1) * 2 ^ J₀ : ℕ) : ℝ) / Real.log (n : ℝ)) := by
        have h1 : (blk.card : ℝ) ≤ (((Finset.range n).filter (fun p => Nat.Prime p ∧ y < p)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have h2 := card_primes_Ioo_le_pi_sub hy_le_n
        have h3 : K * (((n : ℝ) - (y : ℝ)) / Real.log (n : ℝ)) ≤
            K * (((2 ^ (k + 1) * 2 ^ J₀ : ℕ) : ℝ) / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hny_le hlogn_pos.le) hK.le
        linarith
      calc ∑ p ∈ blk, (1 : ℝ) / (n - p : ℝ)
          ≤ ∑ _p ∈ blk, (1 / ((2 ^ k * 2 ^ J₀ : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = (blk.card : ℝ) * (1 / ((2 ^ k * 2 ^ J₀ : ℕ) : ℝ)) := by simp [mul_comm]
        _ ≤ (K * (((2 ^ (k + 1) * 2 ^ J₀ : ℕ) : ℝ) / Real.log (n : ℝ))) *
              (1 / ((2 ^ k * 2 ^ J₀ : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 2 * K / Real.log (n : ℝ) := by
            have hpow_cast : ((2 ^ (k + 1) * 2 ^ J₀ : ℕ) : ℝ) = 2 * ((2 ^ k * 2 ^ J₀ : ℕ) : ℝ) := by
              push_cast; ring
            have hden : ((2 ^ k * 2 ^ J₀ : ℕ) : ℝ) ≠ 0 := by positivity
            rw [hpow_cast]
            field_simp [hden, hlogn_pos.ne']
    have hKmax_le : (Kmax : ℝ) ≤ 3 * Real.log (n : ℝ) := by
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hnatlog : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hlog
        nlinarith
      have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have : (1 : ℝ) ≤ Real.exp (Real.exp 2) := by
          linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos (2 : ℝ)]
        linarith
      have hcast : (Kmax : ℝ) = (Nat.log 2 n : ℝ) + 1 := by simp [Kmax]
      linarith
    calc ∑ p ∈ S3, (1 : ℝ) / (n - p : ℝ)
        = ∑ k ∈ Finset.range Kmax,
            ∑ p ∈ S3.filter (fun p => Nat.log 2 ((n - p) / 2 ^ J₀) = k), (1 : ℝ) / (n - p : ℝ) := hfib
      _ ≤ ∑ _k ∈ Finset.range Kmax, (2 * K / Real.log (n : ℝ)) := Finset.sum_le_sum hblock
      _ = (Kmax : ℝ) * (2 * K / Real.log (n : ℝ)) := by simp
      _ ≤ (3 * Real.log (n : ℝ)) * (2 * K / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hKmax_le (by positivity)
      _ = 6 * K := by field_simp [hlogn_pos.ne']; ring
  -- Combine all three parts and conclude norm bound
  have hf_nonneg : 0 ≤ f n := by
    unfold f
    refine Finset.sum_nonneg fun p hp => ?_
    have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hdiff : (0 : ℝ) < (n : ℝ) - (p : ℝ) := by
      have : (p : ℝ) < (n : ℝ) := by exact_mod_cast hp_lt
      linarith
    positivity
  have hf_le : f n ≤ Bconst * Real.log (Real.log (Real.log (n : ℝ))) := by
    have hsum_all : f n ≤ 4096 + 10 * (1 + Real.log (16 + 2 * (C + 1)) +
        Real.log (Real.log (Real.log (n : ℝ)))) + 6 * K := by
      linarith only [hS_split, hS1_le, hS2_le, hS3_le]
    have hconst_nn : 0 ≤ 4106 + 10 * Real.log (16 + 2 * (C + 1)) + 6 * K := by
      have hlog_nn : 0 ≤ Real.log (16 + 2 * (C + 1)) := Real.log_nonneg (by linarith only [hC])
      linarith only [hlog_nn, hK]
    have h1 : 4106 + 10 * Real.log (16 + 2 * (C + 1)) + 6 * K ≤
        (4106 + 10 * Real.log (16 + 2 * (C + 1)) + 6 * K) * Real.log (Real.log (Real.log (n : ℝ))) := by
      nlinarith only [hconst_nn, hlog3n_ge_2]
    dsimp only [Bconst]
    linarith only [hsum_all, h1]
  rw [Real.norm_of_nonneg hf_nonneg,
    Real.norm_of_nonneg (by linarith only [hlog3n_ge_2] : 0 ≤ Real.log (Real.log (Real.log (n : ℝ))))]
  exact hf_le

end Erdos950
