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
--
import Std.Data.HashMap.Basic
import Lean.Exception
import ProofWidgets.Component.HtmlDisplay
open Lean.Exception
open Std

inductive Typ where
  | unit -- ()
  | int
  | arrow : Typ → Typ → Typ -- type of a function τ1 → τ2

deriving instance BEq for Typ

def typToString (typ: Typ) :=
 match typ with
  | Typ.int => "Int"
  | Typ.arrow t1 t2 =>  s!"({typToString t1} → {typToString t2})"
  | Typ.unit => "()"

instance : ToString Typ where
  toString := typToString


-- STLC expressions are of the form:
-- e ::= x | λx : τ. e | e1 e2 | n | () -- for later ... | e1 + e2
inductive Expr : Type
  | unit : Expr -- ()
  | int : Int → Expr -- n
  | var : String → Expr -- a variable
  -- λx : τ. e -- called a "lambda abstraction". Its just a unary function.
  | lambda : Typ → String → Expr → Expr
  | app : Expr → Expr → Expr -- application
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


-- The constructor litInt and Lam are proofs that the associated
-- parameter is a value.
inductive Value : Expr → Prop where
  | litInt  (n : Int) : Value (.int n)
  | lam     (τ : Typ) (arg: String) (body : Expr) : Value (.lambda τ arg body)

abbrev Ctx := Array (String × Typ)

def Ctx.empty : Ctx := Array.empty

def Ctx.extend (ctx : Ctx) (argName : String) (typ : Typ) : Ctx :=
  ctx.push $ Prod.mk argName typ

-- We have our `Expr` type represents the type of expressions in the STLC.
-- We have our typechecker called `Expr.typeCheck` which gives us back a
-- value of type `Typ` represnts the type of the expression for example
--`Expr.typecheck 1 = Typ.int`. This isn't a proof though.
--
-- In order to prove that this expression is of type `Typ.int` we need to
-- associates both `Expr` and `Typ` using the typing rules of the
-- STLC.
--
-- So lets define a new type called `ExprHasType` which gives us a proof
-- that an expression has a given type according to the typing rules
-- of the STLC.
--
-- Read the typesignature as this... give me a context we call `ctx`,
-- an expression and the type you think it has and `ExprHasType` will
-- give you back a proof that this expression does in fact have that type.
inductive ExprHasType : Ctx → Expr → Typ → Prop where
  -- Each constructor for this type represents one of the typing rules.
  -- This means that we can give ExprHasType a context and an expression
  -- and the type we think it has and then we will get back a proof
  -- using the typing rules that the expression has that type.
  --
  -- For example:
  -- `ExprHasType Ctx.empty `[Expr| λ "x" : Int . 1] (Typ.arrow .int .int)`
  --
  -- And we will get back a value of type `Prop` which gives us a proof
  --  that the expression `[Expr| λ "x" : Int . 1] is of type
  --  (Typ.arrow .int .int).
  --
  -- Okay, first up is the typing rule for Int:
  --
  -- T-Int ___________ The type of an integer is int.
  --       Γ ⊢ n : int
  | tInt  (ctx : Ctx) (i : Int)
    : ExprHasType ctx (.int i) Typ.int
  -- Next up is the type for the unit expression: `()`.
  --
  -- T-Unit ----------------  The type of () is unit.
  --          Γ ⊢ () : unit
  | tUnit  (ctx : Ctx) (u : Unit)
    : ExprHasType ctx (.unit) Typ.unit
  -- Now we have the typing rule for variables that are accessed from
  -- the typing context: Γ.
  --         x : τ ∈ Γ
  -- T-Var ______________
  --         Γ ⊢ x : τ
  | tVar  (ctx : Ctx) (varName : String) (τ : Typ)
    (h : ctx.find? (·.fst == varName) = some (Prod.mk varName τ))
    : ExprHasType ctx (.var i) τ
  --          Γ, x : τ ⊢ e : τ'
  -- T-Abs ------------------------  The type of a lambda abstraction is an arrow from arg type to
  --        Γ ⊢ λx : τ. e : τ → τ'.
  | tLam  (ctx : Ctx) (argType : Typ) (argName: String) (body: Expr)
    : ExprHasType (ctx.extend argName argType) body τ
     --- ^ if you provide a proof that the body of the lambda is type
     -- τ then the `→` two lines below is an implication which means
     -- you'll get back a proof that your lambda has type `argType → τ`.
      → ExprHasType ctx (.lambda argType argName body) (Typ.arrow argType τ)
  | tApp  (ctx : Ctx) (e₁ e₂ : Expr)
    : ExprHasType ctx e₁ (Typ.arrow e1 e2)
       -- Again ^ give me a proof that e1 is a lambda of type τ2 → τ2
       → ExprHasType ctx e₂ τ₁
       -- and also give me a proof that e2 has type τ2
       → ExprHasType ctx (.app e₁ e₂) τ₂
       -- Finally I'll give you back a proof that the expression
       -- you gave me originally has a type of

-- Says an integer can only have an Int type.
-- If we have an expression `e` of type `Int` then
-- `∃n such that e = Expr.int n`
theorem canonical_int {Γ : Ctx} {e : Expr} (ht : ExprHasType Γ e .int) (hv : Value e) :
    ∃ n : Int, e = Expr.int n := by
    cases hv
    exact ⟨_, rfl⟩
    obtain ⟨a,v⟩ := ht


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
--
-- α-equivalence
--
-- The intuitive idea behind α-equivalence is that changing
-- the names of variables in a consistent way doesn't actually
-- change the expression. We can use this to give unique names to variables
-- in order to avoid complications with name shadowing when doing β-reduction.
-- For example (λx. λy. y) is the lambda that takes two arguments and returns
-- the second. But so does (λa. λb. b). And also (λy. λx. x).
-- These terms are then said to all be α-equivalent.
--


--
--inductive Expr : Type
--  | unit : Expr -- ()
--  | int : Int → Expr -- n
--  | var : String → Expr -- a variable
--  -- λx : τ. e -- called a "lambda abstraction". Its just a unary function.
--  | lambda : Typ → String → Expr → Expr
--  | app : Expr → Expr → Expr -- application

-- When we get something like (λx.xx)(λx.x) we need to use
-- α-equivalence in order to rename the variables to avoid issues.
-- So (λx.xx)(λx.x) becomes something like
--  (λx.xx)(λy.y) or (λx.xx)(λx'.x')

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

-- Returns None if the expression is already in normalised form
-- "normalised form" means cannot be reduced further.
-- TODO - Rename variables when needed for example
-- For example (λx.xx)(λx.x) becomes something like (λx.xx)(λy.y) or (λx.xx)(λx'.x')
def betaReduce (e: Expr) : Expr := match e with
  | .unit => Expr.unit
  | .int n => .int n
  | .var argName => .var argName
  | .lambda argType argName body =>
    --A lambda is in "normal form when the body can no longer be reduced.
    .lambda argType argName $ betaReduce body
  | .app (Expr.lambda _argType argName body) e2 =>
     substituteVar body argName e2
  | .app e1 e2 => .app (betaReduce e1) (betaReduce e2)



--inductive Step : Expr → Expr → Prop where
--  | appL (e₁ e₁' e₂ : Expr)
--  -- give a proof that e₁ reduces ("step") to e₁'
--  -- and you get back a proof that  (.app e₁ e₂) steps to (.app e₁' e₂)
--    : Step e₁ e₁' → Step (.app e₁ e₂) (.app e₁' e₂)
--  | appR (v₁ e₂ e₂' : Expr)
--    : Value v₁ → Step e₂ e₂' → Step (.app v₁ e₂) (.app v₁ e₂')
--  | appAbs  (τ : Ty)  (body v₂ : Expr)
--    : Value v₂ → Step (.app (.lambda  τ argName body) v₂) (substituteVar arg v₂ body)

-- this formalises the operational semantics of STLC
--The inductive type step below describes a single step of computation in
-- what is known as a “small-step operational semantics”.
--  The type step e e' is a relation between an initial program e
--   and a program e' that results after taking one step of computation
--    on some sub-term of e.
--type step : exp -> exp -> Type =
--  | Beta :
--     t:typ ->
--     e1:exp ->
--     e2:exp ->
--     step (EApp (ELam t e1) e2) (subst (sub_beta e2) e1)
--
--  | AppLeft :
--      #e1:exp ->
--      e2:exp ->
--      #e1':exp ->
--      hst:step e1 e1' ->
--      step (EApp e1 e2) (EApp e1' e2)
--
--  | AppRight :
--      e1:exp ->
--      #e2:exp ->
--      #e2':exp ->
--      hst:step e2 e2' ->
--      step (EApp e1 e2) (EApp e1 e2')

declare_syntax_cat expr
--syntax:61"λ" expr  ":" expr:62 "->" : expr -- Expr.lambda

syntax num : expr  -- int for Arith.int
syntax str : expr  -- strings for Arith.symbol


--syntax:70 expr:70 "*" expr:71 : expr  -- Arith.mul
syntax "(" expr ")" : expr  -- parenthesized expressions


-- auxiliary notation for translating `expr` into `term`
syntax "`[Expr| " expr "]" : term

declare_syntax_cat typ
syntax "Int" : typ
syntax str : typ  -- strings for Typ
syntax "`[Typ| " typ "]" : term
syntax "(" typ ")" : typ  -- parenthesized expressions
syntax:60  "λ" str ":" typ:61 "." expr : expr  -- Expr.lambda
syntax:61  typ "->" typ : typ
syntax:71  expr expr : expr -- Expr.app

--syntax "`[Lamb| " lamb "*" lamb "]" : term

macro_rules
  | `(`[Typ| $argTyp:typ -> $retTyp:typ]) => `(Typ.arrow `[Typ| $argTyp]  `[Typ| $retTyp])
  | `(`[Typ| Int]) => `(Typ.int)
  | `(`[Typ| ($x)]) => `(`[Typ| $x])

macro_rules
  | `(`[Expr| $num:num]) => `(Expr.int $num)
  | `(`[Expr| $str:str]) => `(Expr.var $str)
  -- `(`[Expr| $expr:expr]) => `(Expr.lamb $num)
 -- macro n:num "**" m:num : term
--  | `(`[Expr| $arg:expr * $typ:expr  & $ret:expr ]) => `(Expr.lambda $arg $typ $ret  )
  | `(`[Expr| λ $x:str : $typ:typ . $val:expr]) => `(Expr.lambda `[Typ| $typ]  $x `[Expr| $val])
  | `(`[Expr| $a:expr $b:expr]) => `(Expr.app `[Expr| $a] `[Expr| $b]) -- application
  | `(`[Expr| ($x)]) => `(`[Expr| $x])




  --| `(`[Expr| $s:str]) => `(Expr.symbol $s)
  --| `(`[Expr| $num:num]) => `(Expr.int $num)
  --| `(`[Expr| $x + $y]) => `(Expr.add `[Expr| $x] `[Expr| $y])
  --| `(`[Expr| $x * $y]) => `(Expr.lambda `[Expr| $x] `[Expr| $y])
  --| `(`[Expr| ($x)]) => `(`[Expr| $x])
--
-- do
 -- match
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


  --| .ok a      => IO.println a
  --| .error _   => IO.println "error"

#check `[Expr| 1] -- Expr.int 1 : Expr
#check `[Expr| λ "x" : Int . 1] -- Expr.lambda Typ.int "x" (Expr.int 1) : Expr
#check `[Expr| λ "x" : Int . "x"] -- Expr.lambda Typ.int "x" (Expr.var "x") : Expr
#check `[Expr| (λ "x" : Int . "x") 1] -- (Expr.lambda Typ.int "x" (Expr.var "x")).app (Expr.int 1) : Expr
#check `[Expr| λ "x" : (Int -> Int) . 1] -- Expr.lambda (Typ.int.arrow Typ.int) "x" (Expr.int 1) : Expr
#check `[Expr| λ "x" : (Int -> Int -> Int) . 1] -- Expr.lambda (Typ.int.arrow (Typ.int.arrow Typ.int)) "x" (Expr.int 1) : Expr
#check `[Expr| λ "x" : (Int -> Int -> Int) . ( λ "y" : Int . 2 )]
-- Expr.lambda (Typ.int.arrow (Typ.int.arrow Typ.int)) "x" (Expr.lambda Typ.int "y" (Expr.int 2)) : Expr

#check `[Expr| (λ "x" : Int . 1) 2] -- (Expr.lambda Typ.int "x" (Expr.int 1)).app (Expr.int 2) : Expr


--instance {TypeCheckResult} : ToString TypeCheckResult where
--  toString p := s!"({p.currentStepType})"



-- This function is our typechecker. Note that the variable called `ctx` represents our
-- typing context which was denoted as the symbol capital gamma in the typing rules Γ.
-- ctx is just a stack that stores the name and type of a bound variable. We use a stack to sidestep
-- the need to worry about variable name shadowing.
def Expr.typeCheck (ctx: Ctx) (e : Expr) : Except String Typ :=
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
     let newCtx := ctx.extend argName argType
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
          let e2Type: Typ ← Expr.typeCheck ctx e2
          match argType == e2Type with
           | false => Except.error $ String.join ["lambda takes ", toString argType, " as an arg, but received ", toString e2Type]
           | true => Except.ok returnType
      | notALambda => Except.error $ String.join ["Can only apply lambdas but was given a ", toString notALambda]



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


-- I didn't write this I copy pasted and modified this from lecture notes of a course
-- from here: https://github.com/kmicinski/cis352-s27/blob/main/lecture-projects/stlc-lean/STLC/Semantics.lean
-- This formalises our small-step operational semantics of our language.
-- It says give me an expression1 and an `expression2 = betaReduce expression1function`
-- and Lean wil give you back a proof that expression2 really is the next step
-- after expression 1.
--inductive Step : Expr → Expr → Prop where
--  | appL    (e₁ e₁' e₂ : Expr)
--  -- TODO figure out how this works?
--    : Step e₁ e₁' → Step (.app e₁ e₂) (.app e₁' e₂)
--  | appR    (v₁ e₂ e₂' : Expr)
--  -- TODO figure out how this works?
--    : Value v₁ → Step e₂ e₂' → Step (.app v₁ e₂) (.app v₁ e₂')
--  | appAbs  (τ : Typ) (body v₂ : Expr)
--    : Value v₂ → Step (.app (.lambda τ argName body) v₂) (substituteVar varName newExpr body)
  --| varVal  (v₁ e₂ : Expr)
  --  : Value v₁ → Step (.letE v₁ e₂) (subst 0 v₁ e₂)


-- Lets do some examples of applying the typing rules we formalised with ExprHasType
-- to prove that given expressions have a given type.

-- Expression 1 has type Int.
example : ExprHasType ctx (Expr.int 1) (Typ.int) := by
  apply ExprHasType.tInt

-- Expression (λx : Int. 1) has type Int → Int
example : ExprHasType ctx (Expr.lambda Typ.int argName (Expr.int 1)) (Typ.arrow .int .int) := by
  apply ExprHasType.tLam
  apply ExprHasType.tInt

-- Expression (λx : τ. 1) has type τ → Int
example : ExprHasType ctx (Expr.lambda τ argName (Expr.int 1)) (Typ.arrow τ .int) := by
  apply ExprHasType.tLam
  apply ExprHasType.tInt



-- Now lets prove that the optimisation doesn't change the
-- type of a resulting beta-reduction.
-- τ is the symbol standing for any type that our expression has.
theorem optimiseIdDoesntChangeType {expr ctx τ} (exprType: ExprHasType ctx expr τ) :
   ExprHasType ctx expr τ = ExprHasType ctx (optimiseId expr) τ  := by
   simp [optimiseId]
   split
   repeat constructor <;> intro a <;> exact a
   constructor
   intro a
   split
   rename_i b c d e f g



   exact exprType



-- small-step operational semantics for our language
--      v.IsValue
------------------------ (appAbs)
--(λx:T. t) v ⟶ [x:=v]t
--
--         t₁ ⟶ t₁'
-----------------------  (app1)
--      t₁ t₂ ⟶ t₁' t₂
--
--     v.IsValue
--         t₂ ⟶ t₂'
-----------------------  (app2)
--      v₁ t₂ ⟶ v₁ t₂'
--
-- Now lets formalise these rules like we did for the typing rules before with ExprHasType.
local notation:40 t:41 " ⟶ " t':41 => Step t t'

inductive Step : Tm → Tm → Prop where
  | appAbs (x : String) (τ : Ty) (t v : Tm) (hv : v.IsValue) :
      <{ (λ x : τ . t) v }> ⟶ <{ [x := v] t }>
  | app1 (t₁ t₁' t₂ : Tm) (h : t₁ ⟶ t₁') :
      <{ t₁ t₂ }> ⟶ <{ t₁' t₂ }>
  | app2 (v₁ t₂ t₂' : Tm) (hv : v₁.IsValue) (h : t₂ ⟶ t₂') :
      <{ v₁ t₂ }> ⟶ <{ v₁ t₂' }>
  | ifTrue (t₁ t₂ : Tm) :
      <{ if true then t₁ else t₂ }> ⟶ t₁
  | ifFalse (t₁ t₂ : Tm) :
      <{ if false then t₁ else t₂ }> ⟶ t₂
  | ifStep (t₁ t₁' t₂ t₃ : Tm) (h : t₁ ⟶ t₁') :
      <{ if t₁ then t₂ else t₃ }> ⟶ <{ if t₁' then t₂ else t₃ }>
end


-- Now lets prove that the optimisation doesn't change the
-- type of a resulting beta-reduction.
-- τ is the symbol standing for any type that our expression has.
theorem reduceTypeEqReduceWithOptimiseIdType {expr ctx τ} (exprType: ExprHasType ctx expr τ) :
   ExprHasType ctx (betaReduce expr) τ = ExprHasType ctx (optimiseId (betaReduce expr)) τ  := by
  cases exprType with -- look at every possible type the original expression can have.
    -- Start with Int. `tInt` is a constructor from the type `ExprHasType`.
    -- so having this value is a proof that the given expression is actually of type Int.
    -- thats why we aren't pattern matching on Int which is a contstructor of `Expr`.
    -- Because right now we are in proof land not value land. So we are pattern matching on
    -- the proofs of the expression having different types. We are not pattern matching on the
    -- actual value of the type which would be the constructor Expr.Int
    | tInt =>
    -- So in this case and because of our assumption
    -- here (exprType: ExprHasType ctx expr τ) whose value is the proof that
    -- expr has type τ which now we are in the case τ has become Typ.int.
    -- So now by assumption and because of the case were are in we have a
    -- `tInt` constructor that wraps the original beta reduced value `(betaReduce expr)`.
    -- To complete the goal in this case we need to prove that
    -- `(optimiseId (betaReduce expr))` will also have type `Typ.Int`.
    -- How do we do this?
    -- We need to call `ExprHasType ctx expr Typ.Int`
    -- on the expression `(optimiseId (betaReduce expr))` and if this is true then
    --`ExprHasType ctx expr Typ.Int` will give us back a constructor `iInt` which will
    -- prove our goal by showing that indeed `(optimiseId (betaReduce expr))` does have type int.
      simp [betaReduce]
      simp [optimiseId]
    | tUnit =>
      simp [betaReduce]
      simp [optimiseId]
    | tVar  =>
      simp [betaReduce]
      simp [optimiseId]
    | tLam =>
      simp [betaReduce]
      simp [optimiseId]
    | tApp => sorry
    --  simp [optimiseId]
    --  constructor
    --  intro a
    --  split
--
    --  repeat (rename_i a b c d e f g <;> rw [←g] <;> exact a)
--
    --  split
    --  rename_i a b c d e f g h i k v x z
    --  sorry








      --exact ExprHasType ctx expr Typ.Int


-- Assumption is that the original program is well-typed.
theorem optimiseIdDoesntChangeTypeOfProgram (e: Expr) (ExprHasType e ) := by


-- Now we want to prove that our typechecker is sound. Type soundness is also known as "type safety".
-- You may have heard the words, "that language is type safe" before.
--
-- To understand Type Soundness, think about a typesystem as making an prediction about
-- runtime behaviour. A typechecker being "sound" means that this prediction about a program is right.
-- A proof of soundness for a typechecker is a guarantee the prediction is right. Why is a typechecker making
-- a prediction? Well remember typecheckers don't actually run the program. Unlike interpreters that actually run
-- programs, typecheckers don't loop many times over expressions instead just stepping over expressions in the program AST once.
-- So there is plenty of scope in practice for a typechecker to get the prediction wrong and to wrongly infer
-- say that an expression will be of type Int when at runtime something happens that means the value
-- ends up having type Bool.
--
-- So proving type soundness is about proving that our typechecker always gets it right when making
-- predictions about the type of a value at runtime.
--
-- There are two main approaches to defining type soundness, syntactic and semantic.
-- Syntactic type soundness only tells us about the predictions for well-typed programs. `true +1` for example
-- is a program that is not well typed and hence would be considered completely out of scope when considering
-- syntactic type soundness.

-- What if we wanted to reason about the typechecker predictions on programs that arent well typed like `true + 1`, don't we get any
-- Then you would want to look at the idea of semantic type soundness. This approach is more fruitful in languages like
-- Rust where you have a mixture of safe and unsafe code where the unsafe code could be not well-typed. Some
-- researchers even argue that now is the time to start favouring semantic type soundness, even though its idea
-- that goes back to Milner in 1978.
--
-- Let's prove that the typechecker for our language has syntactic type soundness since its conceptually simple for now.
-- To prove syntatic type soundness we need to show that our typechecker
-- satisfies two properties called progress and preservation.
--
-- Here are the lemmas for both properies.
--
-- --- First main Lemma - Progress: · ⊢ e : τ, then val(e) ∨ ∃e'.e ↦ e'
--
-- Progress says that our typechecker doesn't get stuck. Progress, means We will never on a well typed program hit `42 + true`. The progress lemma says
-- that if `e` is a well-typed expression then either `e` is
-- a literal value and we are done, or e is not a literal value and our typechecker can
-- take another well-defined step to evaluate its type.

-- On the other hand if we had a program that was not well-typed such as`(λx: Int. x) true`. What does the
-- progress lemma say? Nothing actually. Look at the beginning of the progress lemma
--
-- `if `e` is a well-typed expression.`
--
-- So the lemma doesn't apply to expressions like `true + 1` that are not well typed. The typechecker is stuck on nonsensical
-- expressions like these for good reason. When we talk of progress we are talking about progress on well-typed expressions.
-- It doesn't make sense to talk about progress on non well-typed expressions as a correct typechecker will inevitably hit
-- a point where it gets stuck, because there isn't a valid typing rule to apply such as for the case of `true + 1`.
--
-- Outline of steps of the proof for progress
--
--1. inversion lemma for typing relation
--
--    Lemmas: (double check these are typed up correctly from https://web.engr.oregonstate.edu/~huanlian/teaching/PL/lec-8-substitution-typability.pdf)
--    1.1. If  `Γ ⊢ true : R, then R = Bool.
--    1.2. If  `Γ ⊢ false : R, then R = Bool.
--    1.3. If  `Γ ⊢ if t1 then t2 else t3 : R, then `Γ ⊢ t1 : Bool and
--           `Γ ⊢ t2, t3 : R.
--    1.4. If  `Γ ⊢ x : R, then `x : R ∈ Γ
--    1.5. If  `Γ ⊢ x:T1.t2 : R, then R = T1 → R2 for some R2 with
--        , x:T1 `Γ ⊢ t2 : R2.
--    1.6. If  `Γ ⊢ t1 t2 : R, then there is some type T11 such that
--     `Γ ⊢ t1 : T11 → R and  `Γ ⊢ t2 : T11.
--
--2.  canonical forms lemma
--
--Lemmas:
--2.1. If v is a value of type Bool, then v is either true or false.
--2.2. If v is a value of type T1→ T2, then v has the form x:T1.t2
--
--3.  Progress theorem
--    Theorem: Suppose t is a closed, well-typed term (that is, `Γ ⊢ t : T
--    for some T). Then either t is a value or else there is some t' with
--    t → t'.
--
--
--
-- ---- Second main Lemma - Preservation: if · ⊢ e : τ and e ↦ e' then · ⊢ e': τ
--
-- Preservation says our typechecker when working through a well typed expression shouldn't
-- ever change the type of value after reducing it.
--
-- So preservation in the example reduction below means the type
-- of the expression in the same in each step.
--
--   (λx. λs. x) (λk. 1) 2
--  → (λs. λk. 1) 2
--  → λk. 1
--
--
--
-- Outline of steps of proof for preservation:
--1 Weakening
--
--Weakening tells us that we can add assumptions to the context
--without losing any true typing statements.
--
--Lemma: If  `Γ ⊢ t : T and x ∉ dom(Γ), then Γ, x:S ⊢ t : T.
--
--2. Permutation
--
--Permutation tells us that the order of assumptions in (the context) Γ
--does not matter.
--
--Lemma: If `Γ ⊢ t : T and Δ is a permutation of Γ, then  `Δ ⊢ t : T`
--
--3. Substitution preserves types - the "Substitution Lemma"
--
--Says types are preserved under substitition.
--
--Lemma: If `Γ, x : S ⊢ t : T and Γ ⊢ s : S, then Γ ⊢ [x ↦ s]t : T`
--
--Proof: By induction on the depth of a derivation of
--`Γ, x:S ⊢ t : T`. Proceed by cases on the final typing rule used in
--the derivation.
--
--See rest of outline of proof at `https://web.engr.oregonstate.edu/~huanlian/teaching/PL/lec-8-substitution-typability.pdf`
--
--4. Reduction preserves types (i.e., preservation)
--
-- Together these lemmas combined prove theorem 3, which says our typechecker is syntactically sound.
-- That is the typechecker nevers arrive at a stuck state with a bad type given a program is well-typed.
-- 3.  Progress & Preservation ⇒ Type Soundness (Aka Type-Safety)
