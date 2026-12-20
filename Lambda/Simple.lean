-- A toy language called "Simple" that serves
-- as a vehicle for learning about small-step operational semantics.

infix:65 "a"

-- The "Small-step" operational semantics for Simple are
--
--
-- -----------------------------   (plus)
-- p (c n₁) (c n₂) ⟶ c (n₁ + n₂)
--
--              t₁ ⟶ t₁'
--         ------------------      (plusLeft)
--         p t₁ t₂ ⟶ p t₁' t₂
--
--              t₂ ⟶ t₂'
--     --------------------------  (plusRight)
--     p (c n₁) t₂ ⟶ p (c n₁) t₂'
