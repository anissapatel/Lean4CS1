inductive Dog where
| A
| B
| C
| D
| E

--allows us to refer to the constructors of Dog without the prefix "Dog."
open Dog

def Friendly : Dog → Prop :=
  fun (d : Dog) => d = A ∨ d = E
--these two are equivalent ways of defining the predicate "friendly" on Dog
-- the Type of friendly is a predicate on Dog
def friendly(d : Dog) : Prop :=
  d = A ∨ d = E
  -- this defines the predicate "friendly" as true for dogs A and E, and false for all other dogs

-- theorem D1 : friendly Dog.B :=
-- no proof of this exists ^

def White : Dog → Prop :=
  fun (d : Dog) => d = A ∨ d = C

--can prove the left and the right disjuncts of the friendly predicate
theorem AIsFriendly : Friendly A :=
  Or.inl (Eq.refl A)  --this gives a proof that A = A and is therefore

-- Or.inl rfl ^

-- have to know that ¬ is = implies False
-- we need to define a function that Friendly B goes to False
theorem BIsNotFriendly : ¬(Friendly B) :=
  fun (h : Friendly B) => --we've assumed that weve been given a proof of Friendly and now we need to derive False from it
    match h with
    | Or.inl bEqA => nomatch bEqA
    | Or.inr bEqE => nomatch bEqE

theorem AIsWhite : White A :=
  -- A = A ∨ A = C
  Or.inl rfl


def friendlyAndWhite (d : Dog) := Friendly d ∧ White d

example : Friendly A ∧ White A :=
  And.intro AIsFriendly AIsWhite
