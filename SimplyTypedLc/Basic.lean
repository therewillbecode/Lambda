-- The lambda calculus plus a type system is called
-- the simply-typed lambda calculus. This is a tiny programmming language
-- based on the simply-typed lambda calculus.
--open Std (HashMap)
import Std.Data.HashMap.Basic
import Lean.Exception
--import Lean
--open Lean Widget
import ProofWidgets.Component.HtmlDisplay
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


-- STLC expressions are of the form:
-- e ::= x | λx : τ. e | e1 e2 | n | e1 + e2 | ()
inductive Expr : Type
  | unit : Expr -- ()
  | int : Int → Expr -- n
  | var : String → Expr -- a variable
  -- λx : τ. e -- called a "lambda abstraction". Its just a unary function.
  | lambda : Typ → String → Expr → Expr
  | app : Expr → Expr → Expr -- application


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

structure TypeCheckResult where
-- stack data structure allowing us to store and retrieve the type for a given vriable by name.
-- When we enter a functions we push the bound variable to the stack. When leaving a function body
-- we need to pop the bound variable from the stack.
  context : Array (String × Typ)
  typ : Typ

abbrev TypeErr := String


-- Array (String × )

-- This function is our typechecker. Note that the variable called `ctx` represents our
-- typing context which was denoted as the symbol capital gamma in the typing rules Γ.
-- ctx is just a stack that stores the name and type of a bound variable. We use a stack to sidestep
-- the need to worry about variable name shadowing.
def Expr.typeCheck (ctx: Array (String × Typ)) (e : Expr) : Except TypeErr Typ :=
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
      -- the arg variable to this lambda is only available in the scope of the lambda body.
      -- Since we have finished evaluating the type of the lambda body. The arg variable is
      -- no longer needed as it will never be used again, so lets pop it from the stack that
      -- represents our typing context.
     let updatedCtx := newCtx.drop 1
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
           | false => Except.error $ String.join ["lambda takes ", toString argType, "as an arg, but received ", toString e2Type]
           | true => Except.ok returnType
      | notALambda => Except.error $ String.join ["Can only apply lambdas but was given a ", toString notALambda]


#eval! do
  match Expr.typeCheck (HashMap.emptyWithCapacity 5) (`[Expr| λ "x" : Int . 1]) with
  | .ok a      => IO.println a.typ
  | .error _   => IO.println "error"

#eval! do
  match Expr.typeCheck (HashMap.emptyWithCapacity 5) (`[Expr| λ "x" : Int . λ "y" : Int. 2 ]) with
  | .ok a      => IO.println a.typ
  | .error _   => IO.println "error"

#eval! do
  match Expr.typeCheck (HashMap.emptyWithCapacity 5) (`[Expr| (λ "x" : Int . "x") 1]) with
  | .ok a      => IO.println a.typ
  | .error _   => IO.println "error"



-- TODO -  visualise typing tree for expressions in info view panel
def htmlLetters : Array ProofWidgets.Html := #[
    jsx%{<span style={json% {color: "red"}}>H</span>},
    jsx%{<span style={json% {color: "yellow"}}>T</span>},
    jsx%{<span style={json% {color: "green"}}>M</span>},
    jsx%{<span style={json% {color: "blue"}}>L</span>}
  ]
#html jsx%{What, $x^3$ HTML in Lean?}
def x := jsx%{<b>You can use {...htmlLetters} in Lean {.text s!"{1 + 3}"}!<hr/></b>}
#html x
#html jsx%{<div  style={json% { fontSize: "30px"}}><ProofWidgets.MarkdownDisplay contents=r"$$\frac{\frac{\mathtt{t \to t'}}{\mathtt{t_1 t_2 \to t_1' t_2} } \;\;\;\;\frac{\mathtt{t \to t'}}{\mathtt{t_1 t_2 \to t_1' t_2} }}{\mathtt{t_1 t_2 \to t_1' t_2}}$$" /></div>}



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
-- First look at the typing rule for function application called `T-app`, read it as the type of function/lambda application.
--
--          Γ ⊢ e1 : τ → τ'  <-- if this is true         Γ ⊢ e2 : τ <-- and this is true
-- T-APP ___________________________________________________________________________________
--                              Γ ⊢ e1 e2 : τ' <-- Then this is true
--
-- We read typing rules as logical statements above the bar need to all be true and then it follows
-- from this that the conclusion (the proposition below the bar) is true. So its just a logical argument.
-- The premises are all the propositions above the bar ___ and these all being true imply that the conclusion is true.
--        proposition_1   proposition_2 .... proposition_N
--       ___________________________________________________
--               final-proposition (conclusion)
-- The name of the rule `T-APP` refers to the "type of a function application".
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
--          x : τ ∈ Γ
-- T-VAR _______________
--         Γ ⊢ x : τ

--         odd : Int → Bool ∈ Γ
-- T-VAR ________________________
--           Γ ⊢ odd : Int → Bool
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
--
--

--#check `[Expr| "x" * "y"]  -- mul
-- Expr.mul (Expr.symbol "x") (Expr.symbol "y")

--#check `[Expr| "x" + "y"]  -- add
---- Expr.add (Expr.symbol "x") (Expr.symbol "y")
--
--#check `[Expr| "x" + 20]  -- symbol + int
---- Expr.add (Expr.symbol "x") (Expr.int 20)
--
--#check `[Expr| "x" + "y" * "z"]  -- precedence
---- Expr.add (Expr.symbol "x") (Expr.mul (Expr.symbol "y") (Expr.symbol "z"))
--
--#check `[Expr| "x" * "y" + "z"]  -- precedence
---- Expr.add (Expr.mul (Expr.symbol "x") (Expr.symbol "y")) (Expr.symbol "z")
--
--#check `[Expr| ("x" + "y") * "z"]  -- parentheses



-- There is only one operation in λ-calculus:  β-reduction
-- A β-reduction occurs when you have a λ abstraction applied to another λ term.
-- Here’s how to perform a β-reduction. Remove the initial λ and its parameter.
-- Then, in the body of that function, replace all occurrences of that variable with the argument. So, any variable that was bound the that lambda gets replaced.
--
-- We will use "normal order reduction" which says that the leftmost, outermost reduction is performed first.
--(λx.x((λy.y)x))((λa.a)(λb.b))
-- In this case, the λx is applied first.
def eval : int := sorry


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
-- 1. Lemma - Progress: · ⊢ e : τ, then val(e) ∨ ∃e'.e ↦ e'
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
-- So the lemma doesn't apply to expressions like `true + 1` that are not well typed. This means that
-- we simply are not reasoning in anyway here about how the typechecker runs on programs that are not
-- typed.
--
-- Typecheckers should always get stuck on programs that aren't well typed. However any behaviour is out of the scope
-- of type soundness according to the syntactic definition.
--
-- But if our typechecker got stuck on a well-typed program then the progress lemma would not
-- hold for our typechecker. Since this lemma says that for all well typed programs our typechecker
-- never gets stuck.

-- 2. Lemma - Preservation: if · ⊢ e : τ and e ↦ e' then · ⊢ e': τ
--
-- Preservation says our typechecker when working through a well typed expression shouldn't
-- ever change its type. For example a lambda value of type Int → Int, no matter what steps
-- the typechecker makes in the body of that lambda should never result in this lambda being
-- anything other than a lambda from Int → Int. If preservation is proven we have a guarantee
-- that its impossible to  make a type checkeing step in the body that results in the typechecker
-- saying "oh this lambda actually returns a Bool, not an Int like we originally thought so change
-- its type please".
--
-- Together these lemmas combined prove theorem 3, which says our typechecker is syntactically sound.
-- 3.  Progress & Preservation ⇒ Type Soundness (Aka Type-Safety)
