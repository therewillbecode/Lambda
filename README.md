# Lambda

Implements the Simply Typed Lambda calculus in Lean.

We can evaluate expressions in our langage at compile time through beta-reduction:

```lean
#eval! fullyBetaReduce (`[Expr| (λ "x" : Int -> Int . "x") (λ "y" : Int -> Int . "y") 1 ])
> 1
```

And we have a working typechecker that can give use the type of an expression.

```lean
#eval! do
  match Expr.typeCheck (Array.empty) (`[Expr| (λ "x" : Int -> Int . "x")  (λ "y" : Int . 3)]) with
  | .ok a      => IO.println a
  | .error b   => IO.println b

> (Int → Int)
```

Our typechecker will give errors for expressions that are not well-typed.

```lean
#eval! do
  match Expr.typeCheck (Array.empty) (`[Expr| 1 (λ "x" : Int -> Int . "x")]) with
  | .ok a      => IO.println a
  | .error b   => IO.println b

> Can only apply lambdas but was given a Int
```