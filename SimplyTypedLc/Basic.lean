-- The lambda calculus plus a type system is called
-- the simply-typed lambda calculus. Lets make a tiny programmming language
-- based on the simply-typed lambda calculus STLC. This language is at the
-- core of every modern functional programming language, even Lean itself.
--
-- For simplicity of evaluation of expressions in our language we will restrict
-- expressions to closed terms which means we forbid free variables
-- (variables not bound to a lambda). So `(λ x: Int. 2) a` is not an
-- allowed expression in our language because `a` is a free variable
-- and we forbid such variables that aren't introduced by a λ.
import Std.Data.HashMap.Basic
import Lean.Exception
open Lean.Exception
open Std

inductive Typ where
  | unit -- ()
  | int
  | arrow : Typ → Typ → Typ -- type of a function α → β

deriving instance BEq for Typ

def typToString (typ: Typ) :=
 match typ with
  | Typ.int => "Int"
  | Typ.arrow t1 t2 =>  s!"({typToString t1} → {typToString t2})"
  | Typ.unit => "()"

instance : ToString Typ where
  toString typ := typToString typ


-- Here is the grammar for STLC expressions `e`
-- e ::= x | λx : τ. e | e1 e2 | n | ()
inductive Expr : Type
  | unit : Expr
  | int : Int → Expr
  | var : String → Expr
  | lambda : Typ → String → Expr → Expr  -- λx : τ. e
  | app : Expr → Expr → Expr -- lambda application
deriving instance BEq for Expr

def exprToString (expr: Expr) :=
 match expr with
  | .int i => toString i
  | .unit => "()"
  | .var varName => varName
  | .lambda argType argName body =>  s!"(λ{argName} : {argType}. {exprToString body})"
  | .app e1 e2 => String.join [exprToString e1, " ", exprToString e2]

instance : ToString Expr where
  toString := exprToString

declare_syntax_cat expr

syntax num : expr
syntax str : expr

syntax "(" expr ")" : expr  -- parenthesized expressions

-- auxiliary notation for translating `expr` into `term`
syntax "`[Expr| " expr "]" : term

declare_syntax_cat typ
syntax "Int" : typ
syntax str : typ  -- strings denoting a type.
syntax "`[Typ| " typ "]" : term
syntax "(" typ ")" : typ  -- parenthesized expressions
syntax:60  "λ" str ":" typ:61 "." expr : expr  -- lambda definition - Expr.lambda
syntax:61  typ "->" typ : typ
syntax:71  expr expr : expr -- function application

macro_rules
  | `(`[Typ| $argTyp:typ -> $retTyp:typ]) => `(Typ.arrow `[Typ| $argTyp]  `[Typ| $retTyp])
  | `(`[Typ| Int]) => `(Typ.int)
  | `(`[Typ| ($x)]) => `(`[Typ| $x])

macro_rules
  | `(`[Expr| $num:num]) => `(Expr.int $num)
  | `(`[Expr| $str:str]) => `(Expr.var $str)
  | `(`[Expr| λ $x:str : $typ:typ . $val:expr]) => `(Expr.lambda `[Typ| $typ]  $x `[Expr| $val])
  | `(`[Expr| $a:expr $b:expr]) => `(Expr.app `[Expr| $a] `[Expr| $b]) -- function application
  | `(`[Expr| ($x)]) => `(`[Expr| $x])


-- Checking our macro works for parsing.

#check `[Expr| 1] -- Expr.int 1 : Expr
#check `[Expr| λ "x" : Int . 1] -- Expr.lambda Typ.int "x" (Expr.int 1) : Expr
#check `[Expr| λ "x" : Int . "x"] -- Expr.lambda Typ.int "x" (Expr.var "x") : Expr
#check `[Expr| (λ "x" : Int . "x") 1] -- (Expr.lambda Typ.int "x" (Expr.var "x")).app (Expr.int 1) : Expr
#check `[Expr| λ "x" : (Int -> Int) . 1] -- Expr.lambda (Typ.int.arrow Typ.int) "x" (Expr.int 1) : Expr
#check `[Expr| λ "x" : (Int -> Int -> Int) . 1] -- Expr.lambda (Typ.int.arrow (Typ.int.arrow Typ.int)) "x" (Expr.int 1) : Expr
#check `[Expr| λ "x" : (Int -> Int -> Int) . ( λ "y" : Int . 2 )]
#check `[Expr| (λ "x" : Int . 1) 2] -- (Expr.lambda Typ.int "x" (Expr.int 1)).app (Expr.int 2) : Expr



-- Takes an expression and swaps out any vars of the given name for the target
-- expression in the body of any lambdas in the expression.
-- So for example:
-- substituteVar (λa. λb. a) "a" 1 = (λa. λb. 1)
def substituteVar (expr: Expr) (varName: String) (newExpr: Expr) : Expr := match expr with
  | Expr.unit => .unit
  | .int n => .int n
  | .var varName' => if varName' == varName then newExpr else .var varName'
  | .lambda argType argName body =>
      .lambda argType argName $ substituteVar body varName newExpr
  | .app e1 e2 => .app (substituteVar e1 varName newExpr) (substituteVar e2 varName newExpr)

-- rename (λa. λb. a) "a" "c" = (λc. λb. c)
def renameVar (oldVarName: String) (newVarName: String) (expr: Expr) : Expr := sorry


def betaReduce (e: Expr) : Expr := match e with
  | .unit => Expr.unit
  | .int n => .int n
  | .var argName => .var argName
  | .lambda argType argName body =>
  -- Note that a lambda is in "normal form when the body can no longer be reduced.
    .lambda argType argName $ betaReduce body
  | .app (Expr.lambda _argType argName body) e2 =>
     substituteVar body argName e2
  | .app e1 e2 => .app (betaReduce e1) (betaReduce e2)

-- Simple optimisation for our interpeter
-- Replace applications of the identity lambda with the
-- expression we are applying it to.
--
-- For example `λ "x" : Int . "x" 1` becomes `1`.
def optimiseId (e: Expr) : Expr := match e with
  | .unit => Expr.unit
  | i@(.int _) => i
  | v@(.var _) => v
  | l@(.lambda _ _ _) => l
  | originalExp@(.app (Expr.lambda _argType argName body) e2) =>
     if body == Expr.var argName -- is this the identity lambda?
     then e2 -- replace with body
     else originalExp -- otherwise don't change anything
  | a@(.app _ _) => a

#eval! optimiseId (`[Expr| (λ "x" : Int . "x") 1])
#eval! optimiseId (`[Expr| (λ "x" : Int . "x") (λ "y" : Int . "y") ])
#eval! optimiseId (`[Expr| (λ "x" : Int -> Int . "x") (λ "y" : Int . "y") ])

-- Now lets prove that the optimisation doesn't change the
-- result of beta-reduction.
theorem reduceEqReduceWithOptimiseId (e: Expr) :
   optimiseId e = betaReduce (optimiseId e) → Prop := by
  sorry

-- Assumption is that the original program is well-typed.
theorem optimiseIdDoesntChangeTypeOfProgram (e: Expr) (ExprHasType e ) := by


-- Todo optimise for performance - dont call twice like that.
def fullyReduce (e: Expr) : Expr :=
  if e == betaReduce e then e else fullyReduce $ betaReduce e


#eval! substituteVar (`[Expr| λ "x" : Int . "x"]) "x" (Expr.int 1)
#eval! substituteVar (`[Expr| λ "x" : Int . "x"]) "x" (Expr.lambda .int "y" $ .int 1)
#eval! substituteVar (`[Expr| λ "x" : Int. λ "y" : Int. "y"]) "y" (Expr.int 1)
#eval! substituteVar (`[Expr| λ "b" : Int. λ "y" : Int. "y"]) "y" (Expr.var "a")
#eval! substituteVar (`[Expr| (λ "b" : Int.  λ "y" : Int.  "b") 2]) "b" (Expr.int 3)


#eval! betaReduce (`[Expr| (λ "x" : Int . "x") 1])
#eval! betaReduce (`[Expr| (λ "x" : Int . "x")])
-- Gets the lambda into normal form by beta reducing the body
#eval! betaReduce (`[Expr| (λ "x" : Int . (λ "y" : Int. "y") 1)])
#eval! betaReduce (`[Expr| (λ "x" : Int . (λ "z" : Int. (λ "y" : Int. "y") 1))])
#eval! betaReduce (`[Expr| (λ "x" : Int . (λ "z" : Int. (λ "y" : Int. "y") 1) 2)])


-- Operational semantics.
--
-- The operational semantics of our language formally describe the steps
-- that take place when we evaluate an expression from our STLC language.
--
-- β-equivalence is function application,
-- its the main way we step through computations of lambda calculus expressions.
--
-- For the lambda calculus there is only one step and its just function
-- application. The rule for carrying it out is called `β-reduction`
-- ("pronounced beta-reduction") is the name for a single step of
-- computation in the lambda calculus. A "reduction" is just Here
-- it is formally:
--
-- β-reduction _____________________
--            (λx : τ. e) v → e{v/x}
--
-- Its just function application. When you β-reduce,
--  you remove the λ from the lambda and substitute
-- the applied argument in the lambda's body, denoted e{v/x}.
--
-- e{v/x} means the expression `e` but with all occurrences
-- of x replaced by v.
--
-- The → means "reduces" to. So → represents a "step".
--
-- So read the rule as saying drop the λx and then swap the lambda's
-- body expression `e` with `e` but with all of the values of `x`
-- in `e` are updated to `v`.
--
--
-- Here is an example of β-reduction.
--
-- (λx. λs. x) (λk. 1) → (λs. λk. 1)
--
-- That just took one step of reduction to be fully evaluated.
-- What about an example where there are two steps.
--
--    (λx. λs. x) (λk. 1) 2
--  → (λs. λk. 1) 2
--  → λk. 1
--
-- handy way of remembering how the reduction works is
-- "swap and drop". First we swap bound variable in the lambda body with
-- the expression the lambda is being applied to and then drop the
-- bound variable in the lambda binder such as λx.
--
-- A good online playground to experiment with β-reductions is
-- https://capra.cs.cornell.edu/lambdalab/
--
-- -- --  β-equivalence.
-- Little aside here. β-reduction gives rise to another notion called β-equivalence.
-- we say that the  terms  `(λx : τ. e) v` and `e{v/x}` are β-equivalent.
-- The notion captures the idea that the terms are the same under our
-- β-reduction step.
--



-- Lets discuss how we figure out the correct type a value ought to have.
-- The rules we use to assign a type to a value are called "typing judgements".
-- These rules when chained allow us to determine the types for all the values in our program.
--
-- The typing judgment:  Γ ⊢ e : τ  is read as "e has type τ in context Γ".
--
-- What is this typing context we call "Γ" (read out loud as "gamma")? It is just a
-- mapping of variables to their types. Think of it as a hashmap of values and their
-- associated types.
--
-- For example: Γ =
--  age: Int
--  odd : Int -> Bool
--
-- This context/environment allows us to keep track of the bookeeping
-- of what values we have in the current scope of a point in the program and their types.
--
-- So the typing judgement Γ ⊢ e : τ  says that as a result of a given context Γ the value e has type τ.
-- So depending on what our typing context Γ is we actually might not be able to assign a type τ
-- to the value e.
--
-- For example: Γ =
--  age: Int
--  odd : Int → Bool
--

-- Right, thats our context. Think of it as a set of assumptions.
-- Now lets use these assumptions and the typing rules to prove that `odd 3` is a "well-typed' expression.
--
-- First look at the typing rule for function application called `T-App` which is the typing rule for function
-- application in the simply typed lambda calculus.
--
--         Γ ⊢ e1 : τ → τ'       Γ ⊢ e2 : τ
-- T-APP ____________________________________
--                   Γ ⊢ e1 e2 : τ'
--
-- τ and τ' are examples of "metavariables". They are placeholders for actual types in our language.
-- So in practice they will be types in our langauge such as `Int` or `Int -> Int` for example.
--
-- The ⊢ symbol is called a "turnstile." and it means "entails".
--
-- These typing rules with the fancy bar ____ are basically an alternative notation for logical implications.
--
-- The logical statements or "premises" above the bar need to all be true in order from the conclusion
-- below the bar to be true. See the bar as being equivalent to implication usually denoted  ⇒ .
-- So this typing rule is saying:
--
--        proposition_1   proposition_2 .... proposition_N
--       ___________________________________________________
--               final-proposition (conclusion)
--
-- If  proposition_1   proposition_2 .... proposition_N are all true then  final-proposition (conclusion) is true.
--
-- Or alternatively:
--
--  proposition_1 ∧ proposition_2 ∧ ....  ∧ proposition_N ⇒ final-proposition (conclusion).
--
-- To spell it out again:
--
--          Γ ⊢ e1 : τ → τ'  <-- if this is true         Γ ⊢ e2 : τ <-- and this is true
-- T-APP ___________________________________________________________________________________
--                              Γ ⊢ e1 e2 : τ' <-- Then this is true
--
-- Look below the bar at the conclusion:   Γ ⊢ e1 e2 : τ'
-- e1 e2 denote an "application" of a value called e1 to a value of e2. So for `odd 3`
-- e1 = `odd` and e2 = `3`. Great lets fill in the values into the T-APP rule.
--
--          Γ ⊢ odd : τ → τ'  <-- First lets show this is true     Γ ⊢ 3 : τ
-- T-APP ___________________________________________________________________________________
--                              Γ ⊢ odd 3 : τ'
--
-- Right now lets show that the left premise above the bar is true.
--   Γ ⊢ odd : τ → τ'
-- So this premise says that for our typing context Γ it follows that `odd` has type `τ → τ'`.
-- Γ can be thought of as our hashmap of variables to types. So we can just use the T-VAR rule which
-- which gets the type of our variable called `odd` from the context Γ.
--
--         x : τ ∈ Γ
-- T-VAR ______________
--         Γ ⊢ x : τ

--         odd : Int → Bool ∈ Γ
-- T-VAR _________________________
--         Γ ⊢ odd : Int → Bool
--
-- Lets look again at the context
-- Γ =
--  age: Int
--  odd : Int → Bool
--
-- So this means that the following is true:  odd : Int → Bool ∈ Γ
-- And because this is the premise above the bar in our T-VAR typing rule then it means that
-- the conclusion from below the bar is true:
--
-- --           Γ ⊢ odd : Int → Bool
--
-- Great now we can use this to show that the first premise in T-APP is true.
--         Γ ⊢ odd : Int → Bool  <-- We have shown this is true     Γ ⊢ 3 : τ
-- T-App _____________________________________________________________________________________________________
--                              Γ ⊢ odd 3 : τ'
-- Notice that as soon as we do this we have actually instantiated the τ and τ' metavariables.
-- The metavariable τ has been instatitated to the type Int and τ' is now Bool
-- so we need to instantiate both metavariables everywhere in our typing rule.
--
--         Γ ⊢ odd : Int → Bool  <-- We have shown this is true     Γ ⊢ 3 : Int
-- T-App _____________________________________________________________________________________________________
--                              Γ ⊢ odd 3 : Bool
--
-- The reasoning we did using T-VAR to show the first premise is true can be visualised as a typing tree.
-- Typing trees are just chains of the typing rules:
--
--                 odd : Int → Bool ∈ Γ   <----- because this was true from out typing context Γ
--         T-Var  ________________________.
--                 Γ ⊢ odd : Int → Bool   <- the above chain of reasoning means its true that odd has type Int → Bool     Γ ⊢ 3 : Int
-- T-App ____________________________________________________________________________________________________________________________
--                                   Γ ⊢ odd 3 : Bool
--
-- Okay lets go back to ommitting the early steps from our proof tree as it takes up a lot of space to draw.
--
--            Γ ⊢ odd : Int → Bool  <--- so we have shown this is true     Γ ⊢ 3 : Int <-- next we need to show this is true
-- T-App _____________________________________________________________________________________________________
--                              Γ ⊢ odd 3 : Bool
--
-- To show the right hand premise is true we just want to show that 3 has type integer.
-- This is simply down with the T-Int typing rule.

--            odd : Int → Bool ∈ Γ
--    T-Var  ______________________   T-Int ___________
--            Γ ⊢ odd : Int → Bool         Γ ⊢ 3 : Int  <--- so now this premise is true
-- T-App ____________________________________________________
--                              Γ ⊢ odd 3 : Bool
--
-- Lets show the whole proof of the expression `odd 3` being well typed.
--
--            odd : Int → Bool ∈ Γ
--    T-Var  ______________________     T-Int ______________
--            Γ ⊢ odd : Int → Bool             Γ ⊢ 3 : Int
-- T-App ____________________________________________________
--                              Γ ⊢ odd 3 : Bool
--
-- Think of our typechecker as actually building a proof tree bottom up according to the typing rules.
-- So this proof tree represents exactly the steps our typechecker performs.
--
--
-- Here are all the typing rules for our type system.
--
--         x : τ ∈ Γ
-- T-Var ______________ The type of a variable is given by looking up the context Γ.
--         Γ ⊢ x : τ
--
--
-- T-Int ___________ The type of an integer is int.
--       Γ ⊢ n : int
--
--
--        Γ ⊢ e1 : int   Γ ⊢ e2 : int
-- T-Add  ____________________________ The type of adding two integers is an integer.
--             Γ ⊢ e1 + e2 : int
--
--
-- T-Unit ----------------  The type of () is unit.
--          Γ ⊢ () : unit
--
--
--          Γ, x : τ ⊢ e : τ'
-- T-Abs ------------------------  The type of a lambda abstraction is an arrow from arg type to
--        Γ ⊢ λx : τ. e : τ → τ'.  return type - function definition.
--
--
--         Γ ⊢ e1 : τ → τ'     Γ ⊢ e2 : τ
-- T-APP ___________________________________  The type for an application of a lambda abstraction
--                 Γ ⊢ e1 e2 : τ'             is the return type of the lambda.
--


-- This function is our typechecker. Note that the variable called `ctx` represents our
-- typing context which was denoted as the symbol capital gamma in the typing rules Γ.
-- ctx is just a stack that stores the name and type of a bound variable. We use a stack to sidestep
-- the need to worry about variable name shadowing.
def Expr.typeCheck (ctx: Array (String × Typ)) (e : Expr) : Except String Typ :=
  match ctx, e with
  -- Int such as `1` is a literal value so we are done
  --
  -- T-Int ___________ The type of an integer is int.
  --       Γ ⊢ n : int
  | _ctx, Expr.int _ => Except.ok Typ.int
  -- Unit, the value `()` is a literal value so we are done.
  --
  -- T-Unit ----------------  The type of () is unit.
  --          Γ ⊢ () : unit
  | _ctx, Expr.unit => Except.ok Typ.unit
  -- To get the type of variables such as "x" just look them up in the typing context Γ.
  --         x : τ ∈ Γ
  -- T-Var ______________ The type of a variable is given by looking up the context Γ.
  --         Γ ⊢ x : τ
  | ctx, Expr.var varName => match ctx.find? (·.fst == varName) with
    | none => Except.error $ String.join ["Unbound variable: ", varName]
    | some varType => Except.ok varType.snd
  --          Γ, x : τ ⊢ e : τ'
  -- T-Abs ------------------------  The type of a lambda abstraction is an arrow from arg type to
  --        Γ ⊢ λx : τ. e : τ → τ'.  return type - function definition.
  | ctx, Expr.lambda argType argName body => do
     let newCtx := ctx.push $ Prod.mk argName argType
     -- Recursively call the typechecker on the return value to get its type
     let returnType ← Expr.typeCheck newCtx body
     Except.ok $ Typ.arrow argType returnType
  --        Γ ⊢ e1 : τ → τ'     Γ ⊢ e2 : τ
  -- T-APP _________________________________  The type for an application of a lambda abstraction
  --               Γ ⊢ e1 e2 : τ'            is the return type of the lambda.
  | ctx, Expr.app e1 e2 => do
    let e1Type ← Expr.typeCheck ctx e1
    match e1Type with
      | Typ.arrow argType returnType => do
          let e2Type: Typ  ←  Expr.typeCheck ctx e2
          match argType == e2Type with
           | false => Except.error $ String.join ["lambda takes ", toString argType, " as an arg, but received ", toString e2Type]
           | true => Except.ok returnType
      | notALambda => Except.error $ String.join ["Can only apply lambdas but was given a ", toString notALambda]



#eval! do
  match Expr.typeCheck (Array.empty) (`[Expr| λ "x" : Int . 1]) with
  | .ok a      => IO.println a
  | .error _   => IO.println "error"

#eval! do
  match Expr.typeCheck (Array.empty) (`[Expr| λ "x" : Int . λ "y" : Int. 2 ]) with
  | .ok a      => IO.println a
  | .error _   => IO.println "error"

#eval! do
  match Expr.typeCheck (Array.empty) (`[Expr| (λ "x" : Int . "x") 1]) with
  | .ok a      => IO.println a
  | .error _   => IO.println "error"

#eval! do
  match Expr.typeCheck (Array.empty) (`[Expr| (λ "x" : Int -> Int . "x") 1]) with
  | .ok a      => IO.println a
  | .error b   => IO.println b

#eval! do
  match Expr.typeCheck (Array.empty) (`[Expr| (λ "x" : Int -> Int . "x")  (λ "y" : Int . 3)]) with
  | .ok a      => IO.println a
  | .error b   => IO.println b
