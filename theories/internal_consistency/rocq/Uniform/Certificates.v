(** Table rows, doubling, and the canonical tower are first-order templates.
    Free registers 0 and 1 are the model height and proposed carrier size.
    The two finite graphs occupy registers (2,3) and (4,5). *)
From Uniform Require Import Language.
Definition index i v := Plus (Times (Plus i v) (Plus i v)) i.
Definition factor c i v := Next (Times (Next (index i v)) c).
Definition row c b i v := witness 10 b (Eq b (Times (V 10) (factor c i v))).
Definition power i v := row (V 2)(V 3) i v.
Definition rank i v := row (V 4)(V 5) i v.
Definition functional i a b (R:expr->expr->stmt) bound :=
 within i bound (within a bound (within b bound
  (Arr (Both (R(V i)(V a))(R(V i)(V b))) (Eq (V a)(V b))))).
Definition increment (R:expr->expr->stmt)(op:expr->expr->stmt) upto bound :=
 within 6 upto (Arr (Not(Eq(V 6)upto))
  (witness 7 bound (witness 8 bound
   (Both (R(V 6)(V 7)) (Both (R(Next(V 6))(V 8)) (op(V 7)(V 8))))))).
(** A model at height m has carrier [0,tower(S m)). Its power table is
    needed only through tower(m), including the final power tower(S m). *)
Definition rank_power a b :=
 Both (Le a (V 9)) (Both (Le b (V 9)) (power a b)).
Definition checked :=
 Both (functional 6 7 8 power (V 1)) (Both (functional 6 7 8 rank (V 1))
 (Both (power (N 0)(N 1)) (Both (rank (N 0)(N 0))
 (Both (rank (V 0)(V 9)) (Both (power (V 9)(V 1))
 (Both (increment power (fun a b=>Eq b (Plus a a)) (V 9)(V 1))
       (increment rank rank_power (V 0)(V 1)))))))).
Definition admitted_order := within 6 (V 1) (within 7 (V 1)
 (Either (Le(V 6)(V 7)) (Le(V 7)(V 6)))).
Definition capacity := Both (Le(V 0)(V 1))
 (Both (Le(N 1)(V 1)) (Both (Le(V 1)(V 1)) admitted_order)).
Definition tables := Ex 2 (Ex 3 (Ex 4 (Ex 5 (witness 9 (V 1) checked)))).
Definition level_template := Both capacity tables.
