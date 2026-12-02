inductive Person where
| Lu
| Tom
| Mary
| Joe

namespace PersonId

open Person

inductive Id : Person → Nat → Prop where
| J1 : Id Joe 1  -- J1 is a proof that Joe has ID 1
| J4 : Id Joe 4
| M2 : Id Mary 2
| T3 : Id Tom 3

example : ¬ Id Joe 3 := by
  intro p
  cases p

example : ¬ Id Joe 3 :=
  fun p => nomatch p

end PersonId
