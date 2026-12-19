# Lambda



```lean
#eval! fullyBetaReduce (`[Expr| (λ "x" : Int -> Int . "x") (λ "y" : Int -> Int . "y") 1 ])
> 1
```

```lean
#eval! do
  match Expr.typeCheck (Array.empty) (`[Expr| (λ "x" : Int -> Int . "x")  (λ "y" : Int . 3)]) with
  | .ok a      => IO.println a
  | .error b   => IO.println b

> (Int → Int)
```