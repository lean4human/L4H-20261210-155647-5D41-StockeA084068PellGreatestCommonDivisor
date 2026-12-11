-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S1.Recurrence.PellCompanionGcd

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  exact D5.S1.Recurrence.PellCompanionGcd.pell_companion_gcd n
