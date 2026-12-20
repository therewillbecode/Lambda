import Mathlib.Tactic

-- A toy language called that consists of adding natural numbers to serve
-- as a vehicle for learning about the formalisation of small-step
-- operational semantics.
--
-- The BNF representation of the language is:
-- Expr ::= Nat | Expr + Expr
--
--
-- Lets formalise the BNF representation with our type
-- for parsed expressions in our language.
inductive Expr where
  | nat : Nat -> Expr -- constants
  | plus : Expr -> Expr -> Expr

-- Operational semantics is a means to specify how programs should behave.
--
-- The idea behind operational semantics is to abstractly define the possible
-- transitions that programs perform when they execute on an abstract machine.
-- Basically we think of this machine as a tuple `(expr, store)` called a "configuration".
-- The `store` is the environment or state where we keep our variables. The `expr` is
-- the expression to evaluate.

-- Each time we run through a "step" of evaluation in our program we move
-- to another state of the machine so we can think of a "step" as a
-- function `φ : (expr, store) → (expr, store)`. so `φ` is a mapping from one
-- "configuration" of the machine to another, that represents a single step in our
-- program execution.
--
-- Lets forget the store for now and just work with a language with only constants
-- no variables for simplicity to get started.
--
-- Below is an example of one such transition for an example expression in our language:
--
-- (1 + 2) + 1 ⟶ 3 + 1 ⟶ 4
--
-- `⟶` represents a single step in the execution of our program.
--
-- An operational semantics for a given set of expressions tells us how such
-- expressions are evaluated step by step.


-- Few real programming languages have a formal semantics, since modeling
-- all the details of a real-world language is hard.

-- But for our little language, the "Small-step" operational semantics are written
-- informally by the following inference rules:
--
--
-- The first inference rule tells us how to step from an expression
-- where we have the following expression:
--
-- `Expr.plus (Expr.nat n1) (Expr.nat n1) ⟶ ?`
--
--
-- ----------------------------------------  (plus)
-- plus (nat n₁) (nat n₂) ⟶ nat (n₁ + n₂)
--
-- The rule says to step that expression we just get a new nat consisting
-- of the previous two nats added up.
--
-- The next two rules are about how to get `Plus expr1 expr2` into the above
-- form where each expression wrapped by `plus` is a nat value.
--
-- Each rule below just steps the left most `Plus exp`.
-- The first rule says given t1 steps to t1' then it follows that
-- we can step the t1 to t1' inside the plus expression.
--
--                 t₁ ⟶ t₁'
--         --------------------------  (plusLeft)
--         plus t₁ t₂ ⟶ plus t₁' t₂
--
-- And we can do the analogous thing on the right hand side once
-- we have a value of nat on the left hand side.
--
--                    t₂ ⟶ t₂'
--     -------------------------------------- (plusRight)
--      plus (nat n₁) t₂ ⟶ plus (nat n₁) t₂'
--
-- So this operational semantics tells us we evaluate plus expressions from left to right.
-- As soon as we get a plus containing two nats we can step it to a single nat and no further
-- step is possible on a single nat. And then work to the right to find the next plus expression to evaluate
-- until we are done and there are no further steps to take in our program.
--
-- Lets formalise the small-step operational semantics from our rules using a new
-- type called `Step` which represents a single step of computation from one
-- expression to another.
--
-- A value of `Step e1 e2` serves as a proof that the given expression `e1`
-- will take a single step to `e2` when we evaluate it.
inductive Step : Expr → Expr → Prop where
   -- First inference rule: plus
  | sPlus (n1 n2 : Nat) :
    Step (.plus (.nat n1) (.nat n2))  (.nat (n1 + n2))
   -- Second inference rule: plusLeft
  | sPlusL (e1 e1' e2 : Expr) :
     Step (e1) (e1') → -- give a proof that e1 steps to e1' denoted e1 ⟶ e1'
     Step (.plus e1 e2)  (.plus e1' e2) -- and you will get back a proof that
     -- plus e1 e2 steps to  plus e1' e2.
  -- Third inference rule: plusRight
  | sPlusR (n1 : Nat) (e2 e2' : Expr) :
     Step (e2) (e2') →
     Step (.plus (.nat n1) (e2))  (.plus (.nat n1) e2')


-- Some examples of us proving that one expression in our language
-- steps to another given expression.

example : Step (.plus (.nat 1) (.nat 1)) (.nat 2) := by
  apply Step.sPlus

-- Define the notion of a binary relation
-- examples of relation are Step ⟶ which associates an expression with
-- another expression.
-- The multi-step variant ⟶* of Step is also a binary relation.
def Relation (α : Type) := α → α → Prop

-- expressions that cannot make progress (nothing to step to next)
-- are are called expressions in "normal form".
-- In the example of Step, ¬ ∃ t', R t t' says that for an expression t
-- there does not another expression t' where Step t t'. In other words
-- there is no possible next step from the expression t.
def IsNormalForm {α : Type} (R : Relation α) (t : α) : Prop :=
  ¬ ∃ t', R t t'

-- Values are nats. Values are precisely the expressions which
-- we cannot reduce any further by taking any further steps.
-- This constructor serves as a proof that our expression is a value.
inductive IsValue : Expr → Prop where
  | nat (n : Nat) : IsValue (.nat n)

-- Values in our language which are nats are in normal form.
theorem value_is_nf (v : Expr)
    (h : IsValue v) : IsNormalForm Step v := by
    dsimp [IsNormalForm]
    intro a
    obtain ⟨ k, z ⟩ := a
    obtain ⟨ s ⟩ := h
    contradiction


-- Theorem (Strong Progress):
-- If t is a term, then either t is a value or else there exists a term t' such that t ⟶ t'.
--
-- This theorem says that according to our small step semantics an expression is either
-- a value (nat) or expression can be stepped to another expression.
--
-- Proof: By induction on t.
--
-- Suppose t = c n. Then t is a value.
-- Suppose t = p t₁ t₂, where (by the IH) t₁ either is a value or can step to some t₁', and where t₂ is either a value or can step to some t₂'. We must show p t₁ t₂ is either a value or steps to some t'.
--
-- If t₁ and t₂ are both values, then t can take a step, by plus.
-- If t₁ is a value and t₂ can take a step, then so can t, by plusRight.
-- If t₁ can take a step, then so can t, by plusLeft.
--
-- Lets formalise this proof as an exercise:
theorem strong_progress (e : Expr) : IsValue e ∨ ∃ e', Step e e' := by
  induction e with
  | nat n =>
      left ; apply IsValue.nat
  | plus a b c d =>




example : Step (.plus (.plus (.nat 0) (.nat 3)) (.nat 1)) (.nat 2) := by

  --have a : Step (.plus (.nat 0) (.nat 3)) (.nat 3) := by
  -- apply Step.sPlus
--
  --have f := Step.sPlusL
  --specialize f (.plus (.nat 0) (.nat 3)) (.nat 3)
--
  --apply Step.sPlusL a
--
  --apply Step.sPlus
