-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S1.Recurrence.PellCompanionGcd

open D5.S1.Recurrence.PellCompanionGcd (P Q pell_companion_gcd)

private theorem pell_sequences_agree (n : Nat) :
    a084068Pell n = P n ∧ a084068CompanionPell n = Q n := by
  suffices h :
      (a084068Pell n = P n ∧ a084068CompanionPell n = Q n) ∧
      (a084068Pell (n + 1) = P (n + 1) ∧
        a084068CompanionPell (n + 1) = Q (n + 1)) by
    exact h.1
  induction n with
  | zero => simp [a084068Pell, a084068CompanionPell, P, Q]
  | succ n ih =>
      refine ⟨ih.2, ?_, ?_⟩
      · change a084068Pell (n + 2) = P (n + 2)
        simp only [a084068Pell, P, ih.1.1, ih.2.1]
      · change a084068CompanionPell (n + 2) = Q (n + 2)
        simp only [a084068CompanionPell, Q, ih.1.2, ih.2.2]

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  obtain ⟨hP, hQ⟩ := pell_sequences_agree n
  simpa only [hP, hQ] using pell_companion_gcd n
