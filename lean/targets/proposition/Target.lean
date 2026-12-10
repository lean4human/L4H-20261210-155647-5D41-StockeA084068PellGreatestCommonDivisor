import Mathlib

def a084068Pell : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * a084068Pell (n + 1) + a084068Pell n

def a084068CompanionPell : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * a084068CompanionPell (n + 1) + a084068CompanionPell n

def wishpool_target_prop : Prop :=
  ∀ n : Nat, 1 ≤ n →
    Nat.gcd
      (if 2 ∣ n then 2 * a084068Pell n ^ 2 else a084068CompanionPell n ^ 2)
      (a084068Pell n * a084068CompanionPell n) =
    (if 2 ∣ n then a084068Pell n else a084068CompanionPell n)
