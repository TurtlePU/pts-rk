(** Finite instruction set for the evaluator. A derivation copies the actual
    intermediate tree at composition and recursion. No acceptance oracle. *)
From Stdlib Require Import Lists.List.
From DirectWitness Require Import Machine.
Import ListNotations.

Inductive pat := lit (c : tree) | arg (i : nat) | node (l r : pat).
Definition zero := lit tip.
Definition instr i (body : pat) := node (lit (num i)) body.
Definition leaf i := instr i zero.
Definition binary i a b := instr i (node a b).
Definition goal e x y := node e (node x y).
Definition v := arg.
Inductive opcode := identity | constant | head0 | tail0 | head2 | tail2
 | both | compose | loop_nil | loop_zero | loop_succ.
Definition ops := [identity;constant;head0;tail0;head2;tail2;both;compose;loop_nil;loop_zero;loop_succ].
Record rule := Rule { arity : nat; earlier : list pat; conclusion : pat }.
Definition schema r : rule := match r with
 | identity => Rule 1 [] (goal (leaf 0) (v 0) (v 0))
 | constant => Rule 1 [] (goal (leaf 1) (v 0) zero)
 | head0 => Rule 0 [] (goal (leaf 2) zero zero)
 | tail0 => Rule 0 [] (goal (leaf 3) zero zero)
 | head2 => Rule 2 [] (goal (leaf 2) (node (v 0) (v 1)) (v 0))
 | tail2 => Rule 2 [] (goal (leaf 3) (node (v 0) (v 1)) (v 1))
 | both => Rule 5 [goal (v 0) (v 2) (v 3);goal (v 1) (v 2) (v 4)]
             (goal (binary 4 (v 0) (v 1)) (v 2) (node (v 3) (v 4)))
 | compose => Rule 5 [goal (v 0) (v 2) (v 3);goal (v 1) (v 3) (v 4)]
             (goal (binary 5 (v 0) (v 1)) (v 2) (v 4))
 | loop_nil => Rule 3 [goal (v 0) zero (v 2)]
            (goal (binary 6 (v 0) (v 1)) zero (v 2))
 | loop_zero => Rule 4 [goal (v 0) (v 2) (v 3)]
            (goal (binary 6 (v 0) (v 1)) (node zero (v 2)) (v 3))
 | loop_succ => Rule 7
    [goal (binary 6 (v 0) (v 1)) (node (v 2) (v 3)) (v 5);
     goal (v 1) (node (v 2) (node (v 5) (v 3))) (v 6)]
    (goal (binary 6 (v 0) (v 1)) (node (node (v 4) (v 2)) (v 3)) (v 6))
 end.
Fixpoint fill p (xs:list tree) := match p with
 | lit c => c | arg i => nth i xs tip | node a b => fork (fill a xs) (fill b xs) end.
Definition instruction i x := fork (num i) x.
Fixpoint code p := match p with
 | Id => instruction 0 tip | Nil => instruction 1 tip
 | Head => instruction 2 tip | Tail => instruction 3 tip
 | Both a b => instruction 4 (fork (code a) (code b))
 | Then a b => instruction 5 (fork (code a) (code b))
 | Loop a b => instruction 6 (fork (code a) (code b))
 end.
Definition claim p x y := fork (code p) (fork x y).
Fixpoint proofs (P:tree -> Type) xs ps : Type := match ps with
 | [] => unit | p :: qs => (P (fill p xs) * proofs P xs qs)%type end.
Section Evaluate.
Variable P : tree -> Type.
Variable put : forall r xs, length xs = arity (schema r) ->
  proofs P xs (earlier (schema r)) -> P (fill (conclusion (schema r)) xs).
Ltac previous := repeat split; assumption.
Fixpoint evaluate p : forall x, P (claim p x (run p x)).
Proof.
 destruct p as [ | | | |a b|a b|a b]; intro x.
 - apply (put identity [x] eq_refl); previous.
 - apply (put constant [x] eq_refl); previous.
 - destruct x as [|l r]; [apply (put head0 [] eq_refl)|apply (put head2 [l;r] eq_refl)]; previous.
 - destruct x as [|l r]; [apply (put tail0 [] eq_refl)|apply (put tail2 [l;r] eq_refl)]; previous.
 - apply (put both [code a;code b;x;run a x;run b x] eq_refl).
   pose proof (evaluate a x); pose proof (evaluate b x). previous.
 - apply (put compose [code a;code b;x;run a x;run b (run a x)] eq_refl).
   pose proof (evaluate a x); pose proof (evaluate b (run a x)). previous.
 - destruct x as [|fuel env].
   + apply (put loop_nil [code a;code b;run a tip] eq_refl).
     pose proof (evaluate a tip). previous.
   + induction fuel as [|k IHK rest IHR].
     * apply (put loop_zero [code a;code b;env;run a env] eq_refl).
       pose proof (evaluate a env). previous.
     * set (acc := run (Loop a b) (fork rest env)).
       apply (put loop_succ [code a;code b;rest;env;k;acc;run b (fork rest (fork acc env))] eq_refl).
       pose proof (evaluate b (fork rest (fork acc env))). previous.
Defined.
End Evaluate.
Print Assumptions evaluate.
