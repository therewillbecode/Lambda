import Mathlib.Tactic
-- Note that this file mostly follows along the chapter from the Software Foundations
-- book here https://www.engineering.upenn.edu/~cis5000/current/sf-lean/ts/html/Smallstep/#Type-Systems--Smallstep___-Small-step-Operational-Semantics--Multi-Step-Reduction
-- I have copied only the definitions here and then carried out the proofs myself
-- as exercises.
--
-- This file defines a toy language called that consists of adding natural numbers to serve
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

-- -- Operational semantics
--
-- Operational semantics is a means to specify how programs should behave.
-- An operational semantics for a given set of expressions in a language
-- tells us how such expressions are evaluated. The idea behind operational
--  semantics is to abstractly define the possible
-- transitions that programs perform when they execute on an abstract machine.
-- Few real programming languages have a formal semantics, since modeling
-- all the details of a real-world language is hard.
--
-- We have big-step and small-step semantics. We can think of big-step operational
-- semantics as telling us what `(1 + 2) + 1` evaluates to `4` all in one "big-step".
-- There are some shortcomings to this approach, for example it is difficult to
-- would we reason about concurrency of execution, where intermediate computational
-- steps matter.
--
-- In big-step semantics we use the notation `e ⇓ n` to say that the term `e`
-- fully evaluates to the expression `n`.

-- For big step semantics the relation denoted `e ⇓ e'` to denote what a fulle . W
--
-- For our language the big-step semantics are:
--
--     -------                (const)
--     c n ⇓ n
--
--      t₁ ⇓ n₁
--      t₂ ⇓ n₂
-- -----------------          (plus)
-- p t₁ t₂ ⇓ n₁ + n₂
--
--
-- Lets formally encode the `const` and `plus` rules for our big-step semantics
-- in Lean.
inductive Eval : Expr → Nat → Prop where
  | const (n : Nat) : Eval (.nat n) n
  | plus (e₁ e₂ : Expr) (n₁ n₂ : Nat)
      (h₁ : Eval e₁ n₁) (h₂ : Eval e₂ n₂) :
      Eval (.plus t₁ t₂) (n₁ + n₂)

-- -- Big step versus small step operational semantics.
--
-- Whereas big-step semantics looks at how expressions get fully evaluated in one big step.
-- In small-step semantics where we look at a single step of computation.
-- If the expression `e` reduces to `e'` then we say that `e` is related to `e'` by our
-- small step relation since it can be reached in a single step of computation.
-- We denote this relation by the notation `e ⟶ e'. Read this as two
-- expressions are related by the small-step relation since one reduction step gets
-- you from `e` to `e'.

-- According to our small-step operational semantics, the expression
-- `(1 + 2) + 1` would be broken down into the following steps:
--
--  `(1 + 2) + 1 ⟶ 3 + 1 ⟶ 4`
--
--
-- Basically we think of this machine as a tuple `(expr, store)` called a "configuration".
-- The `store` is the environment or state where we keep our variables. The `expr` is
-- the expression to evaluate.
--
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
--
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
--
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

-- Proof that the expression `1 + 1` is small-step related to `2`.
-- Denoted `1 + 1 ⟶ 2`.
example : Step (.plus (.nat 1) (.nat 1)) (.nat 2) := by
  apply Step.sPlus

-- An example proof that `(1 + 1) + 0` is not small step related to `2`.
-- We would need to apply two rules in order to reduce, an expr is only
-- small step related to another if it can get there in one move
-- according to our formalised small-step semantics `Step`.
example : ¬Step (.plus (.plus (.nat 1) (.nat 1))  (.nat 0)) (.nat 2) := by
  intro a
  contradiction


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
-- Lets formalise this proof as an exercise:
theorem value_is_nf (v : Expr)
    (h : IsValue v) : IsNormalForm Step v := by
    dsimp [IsNormalForm]
    intro a
    obtain ⟨ k, z ⟩ := a
    obtain ⟨ s ⟩ := h
    contradiction


def Deterministic {α : Type} (R : Relation α) : Prop :=
  ∀ x y₁ y₂ : α, R x y₁ → R x y₂ → y₁ = y₂

-- Prove as an exercise that if two expressions take a step
-- to the same expression then those expressions must be equal.
theorem step_deterministic : Deterministic Step := by
  intro x y₁ y₂ h₁
  induction h₁ generalizing y₂ with
  | sPlus  =>
    rename_i n1 n2
    intro a
    cases y₂
    rename_i n3
    obtain ⟨ k, z ⟩ := a
    rfl
    rename_i e1 e2
    obtain ⟨ k, z ⟩ := a
    rename_i natN1StepsToE1
    obtain ⟨ s, x ⟩ := natN1StepsToE1
    rename_i natN1StepsToE1
    cases e2
    rename_i n3
    contradiction
    rename_i n3 n4
    contradiction
  | sPlusL =>
      rename_i e2 e1' e1 h f
      intro k
      cases k
      rename_i n1 n2
      contradiction
      rename_i e s
      specialize f $ e
      rw [f s]
      rename_i n k s
      contradiction
  | sPlusR =>
      rename_i n e1 e2 h f
      intro a
      cases a
      rename_i n1
      contradiction
      contradiction
      rename_i ns e
      specialize f ns
      rw [f e]




-- Theorem (Strong Progress):
-- If t is a term, then either t is a value or else there exists a term t' such that t ⟶ t'.
-- This proves that our term cannot get stuck when we are reducing it according to the
-- operational semantics we formalised with the `Step` type.
--
-- This theorem says that according to our small step semantics an expression is either
-- a value (nat) or the expression can be stepped to another expression.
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
-- Basically the work of this theorem is showing that for every case of
-- our expressions defined inductively we can find a step forward or we have
-- a value since the expression is a nat and we are done.
--
-- Lets formalise this proof as an exercise:
theorem strong_progress (e : Expr) : IsValue e ∨ ∃ e', Step e e' := by
  induction e with
  | nat n => left ; apply IsValue.nat
  | plus e₁ e₂ d o =>
     cases d
     cases o
     rename_i h1 h2
     -- Given e1 and e2 are both nats ∃ e', Step (e₁.plus e₂) e'
     -- then we can take a step which is why we choose `right` as the tactic
     -- because our goal is `IsValue e ∨ ∃ e', Step e e'` and to prove
     -- we can take a step we choose the RHS of tha `a ∨ b`.
     right
     obtain ⟨ n1 ⟩ :=  h1
     obtain ⟨ n2 ⟩ :=  h2
     -- Now we have an ∃ e' in our goal. This means we need to show
     -- there exists an expression in our language that we can take a next step
     -- to. We have to construct this e' that statisifies the criteria
     -- Step (plus (nat n1) (nat n2))  e'
     -- So with our notation we would say  `plus a b ⟶ x` and we have to find x
     -- in order to prove we can take step forward.
     --
      -- To prove that we can take a step we get the nats out of the values
     -- and then think about what the next step of plus (nat n₁) (nat n₂)
     -- would evaluate to
     use Expr.nat $ n1 + n2
     apply Step.sPlus
     rename_i h1 h2
     -- okay second case - PlusRight
     -- e₁ e₂ : Expr
     -- h1 : IsValue e₁
     -- h2 : ∃ e', Step e₂ e'
     -- ⊢ IsValue (plus e₁ e₂) ∨ ∃ e', Step (plus e₁ e₂) e'
     -- So there exists an expression e', which e₂ steps to denoted e₂ ⟶ e₂'.
     -- And e₁ is a value so its a nat.
     -- Think back to our rules for the operational semantics
     -- plusRight said if we had `plus nat e` and e ⟶ e'
     -- then it was true that plus nat e ⟶ plus (nat n) e'
     -- This rule just steps the right hand side expression in the
     -- plus because the left hand side is a nat there is no further
     -- step to make on a nat.
     right
     obtain ⟨n⟩ := h1
     obtain ⟨e', e2Stepe'⟩ := h2
     use ((Expr.nat n).plus e')
     -- we know values are nats so get the nat out
     -- Now we need to decide what expression x is in
     -- `plus (nat n) e₂) ⟶ x`
     -- Well the only move here is to step e₂ here. Fortunately
     -- by assumption we have a proof that `h2: : ∃ e', Step e₂ e'`
     -- so we know that `e₂ ⟶ e'`.
     -- Recall the constructor for the PlusRight operational rule:
     -- I modified the variables slightly to make it more relevant
     -- to the current goal.
     --  | sPlusR (n1 : Nat) (e2 e' : Expr) :
     -- Step (e2) (e') →
     -- Step (.plus (.nat n1) (e2))  (.plus (.nat n1) e')
      -- It said prove `e₂ ⟶ e'` and youll get back a proof that
     -- plus (nat n) e₂) ⟶ e'.
     -- So now lets use that constructor
     apply Step.sPlusR
     -- Now its asking for the proof that e2 steps to e' which we have.
     exact e2Stepe'
     rename_i e1Stepse'
    -- Okay final main goal now.
    -- This will be the plus left case.
     obtain ⟨val⟩ := o
     -- case:
     obtain ⟨n⟩ := val
     obtain ⟨e₁', e₁StepsToe₁'⟩ := e1Stepse'
     right
     use (.plus e₁' (.nat n))
     apply Step.sPlusL
     exact e₁StepsToe₁'
     rename_i e2Stepse'
     -- case: e₁ and e₂ both step to the same expression e'
     right
     obtain ⟨e₁', b⟩ := e1Stepse'
     obtain ⟨e₂', d⟩ := e2Stepse'
     use .plus e₁' e₂
     have s := Step.sPlusL e₁ e₁' e₂
     have ll := s b
     exact ll


-- Multi-step reduction
-- Time to define a multi-step reduction relation denoted ⟶*
-- The expression e is related to e' if e can step in any number of steps to e'.
-- Note that expressions are multi step related to themselves, since `(.nat 2) ⟶* (.nat 2)`.
-- Since ant expression can reach itself in zero steps, we have a special name for the relation
-- we call it reflexive.
--
-- Then we define a "result" of a term t as a normal form that t can reach by multi-step reduction.
--
-- This is a general definition of the concept of a multi step relation.
-- Multi R, called the multi-step closure of R, as follows.

-- So a multi step reduction relation is just a new relation
-- where we say that two expressions e1 and e2 are related (e1 ⟶* e2) if there exists
-- a sequence of single step reductions that get us from e1 to e2.
--
-- Multi-Step reduction relation is usually denoted ⟶*
--inductive MultiStep {α : Type } : α → α → Prop where
--  -- "refl" means `reflexive`. Every expression is a multi step reduction
--  --of itself since it can be reached by 0 single steps.
--  | refl (x : α) : MultiStep x x
--  | step (x y z : Expr) (h₁ : Step x)
--     (h₂ : MultiStep y z) : MultiStep x z

inductive Multi {α : Type} (R : Relation α) : α → α → Prop where
  | refl (x : α) : Multi R x x -- refl means reflexive, e ⟶* e.
  | step (x y z : α) (h₁ : R x y) (h₂ : Multi R y z) : Multi R x z


-- In each example we need to construct a sequence of single step
-- reduction that will prove that the two expressions are MultiStep
-- related.

-- Show 3 ⟶* 3
example : Multi Step (.nat 3 : Expr) (.nat 3) := by
  apply Multi.refl

-- Show 0 + 3  ⟶* 0 + 3
-- This is an example of reflexivity again.
example : Multi Step (Expr.plus (.nat 0) (.nat 3))  (Expr.plus (.nat 0) (.nat 3)) := by
  apply Multi.refl

example : Multi Step
    (Expr.plus (.nat 0) (.plus (.nat 2) (.plus (.nat 0) (.nat 3))))
    (.plus (.nat 0) (.nat (2 + (0 + 3)))) := by
  -- (y := expr)` means instantiate the y as the following expression.
  -- We set y := to e' where e ⟶ e' in `Multi Step e k`
 -- So its the LHS expression in `Multi Step e k` stepped forward once.
  apply Multi.step (y := (Expr.plus (.nat 0) (.plus (.nat 2) (.nat $ 0 + 3))))
  apply Step.sPlusR
  apply Step.sPlusR
  apply Step.sPlus
   -- Now take the previous e' and step e' ⟶ e'' and then set y := e''
  apply Multi.step (y := .plus (.nat 0) (.nat (2 + (0 + 3))))
  apply Step.sPlusR
  apply Step.sPlus
  apply Multi.refl


example : Multi Step
   ((Expr.plus (.plus (.nat 1) (.nat 2)) (.nat 4)))  (.nat ((1 + 2) + 4)) := by
  -- Again (y := expr)` means instantiate the y as the following expression.
  -- We set y := to e' where e ⟶ e' in `Multi Step e k`
 -- So its the LHS expression in `Multi Step e k` stepped forward once.
  apply Multi.step (y := (.plus (.nat (1 + 2)) (.nat 4)))
  apply Step.sPlusL
  apply Step.sPlus
  -- same again take the previous e' and step e' ⟶ e'' and then set y := e''
  apply Multi.step (y := (Expr.nat $ 1 + 2 + 4))
  apply Step.sPlus
  apply Multi.refl


-- Now we need the following three theorems in order to prove `multistep_of_eval`.
-- These theorems tell us that normal forms and values (nats) are the same thing in the
-- language we had defined. This didn't have to be the case.
--
-- What makes this interesting is that values are a syntactic concept we look at the
-- syntax for `.const n` to figure out if we have a value. Whereas `normal forms` are
-- expressions that cannot step further. Normal form is a concept which captures
-- how an expression steps on an abstract state machine.

theorem nf_is_value (e : Expr)
    (h : IsNormalForm Step e) : IsValue e := by
  cases strong_progress e
  rename_i i
  exact i
  rename_i o
  contradiction


theorem nf_same_as_value (e : Expr) :
    IsNormalForm Step e ↔ IsValue e := by
  constructor
  intro a
  cases strong_progress e
  rename_i v
  exact v
  rename_i k
  apply nf_is_value
  exact a
  intro v

  obtain  ⟨ l, r⟩  := v
  intro a

  obtain  ⟨ l, r⟩  := a
  contradiction

  rename_i n
  intro a
  obtain ⟨ l, r⟩  := a
  contradiction


--
-- Now lets prove that big-step and small-step semantics are equivalent.
-- Eval is our big-step relation encoded in Lean.
-- So given the expression `e` evaluates to that natural number `n` in
--  our big-step semantic we want to prove `e` reduces to the same result
-- `n` when we appliy the rules defined in our Multistep relation.
theorem multistep_of_eval (e : Expr) (n : Nat) (h : Eval e m) :
    Multi Step e (.nat n) := by
  sorry
