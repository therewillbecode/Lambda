-- The lambda calculus plus a type system is called
-- the simply-typed lambda calculus.


--
--inductive Val where
--  | nat (n : Nat)

inductive Typ where
  | nat
  | arrow : Typ → Typ → Typ

-- STLC expressions are of the form:
-- e ::= x | λx : τ. e | e1 e2 | n | e1 + e2 | ()
inductive Expr : Type
  | nat : Nat → Expr -- n
  | lambda : Typ → String → Expr → Expr -- λx : τ. e
--  | mul : Expr → Expr → Expr  -- e * f
--  | symbol : String → Expr  -- variable

--type exp =
--  | EUnit : exp
--  | EVar  : var -> exp
--  | ELam  : typ -> exp -> exp
--  | EApp  : exp -> exp -> exp

declare_syntax_cat expr


--syntax:61"λ" expr  ":" expr:62 "->" : expr -- Expr.lambda

syntax num : expr  -- int for Arith.int
syntax str : expr  -- strings for Arith.symbol


syntax:70 expr:70 "*" expr:71 : expr  -- Arith.mul
syntax "(" expr ")" : expr  -- parenthesized expressions


-- auxiliary notation for translating `expr` into `term`
syntax "`[Expr| " expr "]" : term


declare_syntax_cat typ
syntax "Nat" : typ
syntax str : typ  -- strings for Arith.symbol
syntax "`[Typ| " typ "]" : term
syntax "(" typ ")" : typ  -- parenthesized expressions

syntax:60  "λ" str ":" typ:61 "." expr : expr  -- Arith.add

syntax:61  typ "->" typ : typ

--syntax "`[Lamb| " lamb "*" lamb "]" : term

macro_rules
  | `(`[Typ| $argTyp:typ -> $retTyp:typ]) => `(Typ.arrow `[Typ| $argTyp]  `[Typ| $retTyp])
  | `(`[Typ| Nat]) => `(Typ.nat)
  | `(`[Typ| ($x)]) => `(`[Typ| $x])



macro_rules
  | `(`[Expr| $num:num]) => `(Expr.nat $num)
  -- `(`[Expr| $expr:expr]) => `(Expr.lamb $num)
 -- macro n:num "**" m:num : term
--  | `(`[Expr| $arg:expr * $typ:expr  & $ret:expr ]) => `(Expr.lambda $arg $typ $ret  )
  | `(`[Expr| λ $x:str : $typ:typ . $val:expr]) => `(Expr.lambda `[Typ| $typ]  $x `[Expr| $val])
  | `(`[Expr| ($x)]) => `(`[Expr| $x])

  --| `(`[Expr| $s:str]) => `(Expr.symbol $s)
  --| `(`[Expr| $num:num]) => `(Expr.int $num)
  --| `(`[Expr| $x + $y]) => `(Expr.add `[Expr| $x] `[Expr| $y])
  --| `(`[Expr| $x * $y]) => `(Expr.lambda `[Expr| $x] `[Expr| $y])
  --| `(`[Expr| ($x)]) => `(`[Expr| $x])
--
#check `[Expr| 1] -- Expr.nat 1 : Expr
#check `[Expr| λ "x" : Nat . 1] -- Expr.lambda Typ.nat "x" (Expr.nat 1) : Expr
#check `[Expr| λ "x" : (Nat -> Nat) . 1] -- Expr.lambda (Typ.nat.arrow Typ.nat) "x" (Expr.nat 1) : Expr
#check `[Expr| λ "x" : (Nat -> Nat -> Nat) . 1] -- Expr.lambda (Typ.nat.arrow (Typ.nat.arrow Typ.nat)) "x" (Expr.nat 1) : Expr
#check `[Expr| λ "x" : (Nat -> Nat -> Nat) . ( λ "y" : Nat . 2 )]
-- Expr.lambda (Typ.nat.arrow (Typ.nat.arrow Typ.nat)) "x" (Expr.lambda Typ.nat "y" (Expr.nat 2)) : Expr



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
