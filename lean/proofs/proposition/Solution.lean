-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.GroupWords.IdentityProductBracelets

theorem wishpool_solution : wishpool_target_prop := by
  intro G group finite n neZero
  exact D5.S3.Combinatorics.GroupWords.IdentityProductBracelets.card_orbits (G := G) (n := n)
