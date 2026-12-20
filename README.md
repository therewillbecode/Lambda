# Lambda

This repo holds a collection of small programming languages I have implemented with Lean in order to learn about type theory and formal verification.


## STLC -

Learned how to implement a type checker from scratch.

To do this I implemented the Simply Typed Lambda calculus in Lean.

Here is an example of evaluating an expression in the STLC.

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

-- Output:
> (Int → Int)
```

As well as type errors when we give the type checker a program that is not well-typed.

```lean
#eval! do
  match Expr.typeCheck (Array.empty) (`[Expr| 1 (λ "x" : Int -> Int . "x")]) with
  | .ok a      => IO.println a
  | .error b   => IO.println b

-- Output:
> Can only apply lambdas but was given a Int
```

## Simple 

Learned how to formalise small-step operational semantics for a tiny programming language and prove some properties about how programs written in this language run.

