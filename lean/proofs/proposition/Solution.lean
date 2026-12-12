import Target

private theorem Stocke.step (n : Nat) :
    a084068Pell (n + 1) = a084068Pell n + a084068CompanionPell n ∧ a084068CompanionPell (n + 1) = 2 * a084068Pell n + a084068CompanionPell n := by
  induction n with
  | zero => simp [a084068Pell, a084068CompanionPell]
  | succ n ih =>
      change a084068Pell (n + 2) = a084068Pell (n + 1) + a084068CompanionPell (n + 1) ∧
        a084068CompanionPell (n + 2) = 2 * a084068Pell (n + 1) + a084068CompanionPell (n + 1)
      rw [a084068Pell, a084068CompanionPell]
      omega

/-- Pell and companion Pell numbers at the same index are coprime. -/
private theorem Stocke.coprime (n : Nat) : Nat.Coprime (a084068Pell n) (a084068CompanionPell n) := by
  induction n with
  | zero => simp [a084068Pell, a084068CompanionPell]
  | succ n ih =>
      rw [(Stocke.step n).1, (Stocke.step n).2]
      rw [show 2 * a084068Pell n + a084068CompanionPell n = a084068Pell n + (a084068Pell n + a084068CompanionPell n) by omega]
      rw [Nat.coprime_add_self_right, Nat.coprime_self_add_left]
      exact ih.symm

/-- Every companion Pell number is odd, including the initial value. -/
private theorem Stocke.odd (n : Nat) : Odd (a084068CompanionPell n) := by
  induction n with
  | zero => simp [a084068CompanionPell]
  | succ n ih =>
      rw [(Stocke.step n).2]
      obtain ⟨k, hk⟩ := ih
      exact ⟨a084068Pell n + k, by omega⟩

/-- The normalized gcd conjecture from OEIS A084068, also valid at index zero. -/
private theorem Stocke.gcd (n : Nat) :
    Nat.gcd (if 2 ∣ n then 2 * a084068Pell n ^ 2 else a084068CompanionPell n ^ 2) (a084068Pell n * a084068CompanionPell n) =
      (if 2 ∣ n then a084068Pell n else a084068CompanionPell n) := by
  have hc := Stocke.coprime n
  split_ifs with hn
  · have hc2 : Nat.Coprime (2 * a084068Pell n) (a084068CompanionPell n) :=
      (Stocke.odd n).coprime_two_left.mul_left hc
    calc
      Nat.gcd (2 * a084068Pell n ^ 2) (a084068Pell n * a084068CompanionPell n) =
          Nat.gcd (a084068Pell n * (2 * a084068Pell n)) (a084068Pell n * a084068CompanionPell n) := by congr 1; ring
      _ = a084068Pell n * Nat.gcd (2 * a084068Pell n) (a084068CompanionPell n) := Nat.gcd_mul_left ..
      _ = a084068Pell n := by rw [hc2.gcd_eq_one, Nat.mul_one]
  · calc
      Nat.gcd (a084068CompanionPell n ^ 2) (a084068Pell n * a084068CompanionPell n) =
          Nat.gcd (a084068CompanionPell n * a084068CompanionPell n) (a084068CompanionPell n * a084068Pell n) := by rw [pow_two, Nat.mul_comm (a084068Pell n)]
      _ = a084068CompanionPell n * Nat.gcd (a084068CompanionPell n) (a084068Pell n) := Nat.gcd_mul_left ..
      _ = a084068CompanionPell n := by rw [hc.symm.gcd_eq_one, Nat.mul_one]

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  exact Stocke.gcd n
